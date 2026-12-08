import Langlands.Shimura.Unitary.HarrisClozelUnitaryCentralizerTransport
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Volumes of unitary centralizers along conjugation

Let `p` and `p'` be principal points of the rational unitary group `G₀` of a division datum whose
coordinates are a regular twisted norm `a` and its conjugate `y⁻¹ a y` by a unit `y` of `A`. The
isomorphism `unitaryCentralizerConj` of their centralizers in the norm-one adelic points `N₀`
matches the principal points. So a measure on the centralizer of `p` and its image on the
centralizer of `p'` give the two quotients by the principal points the same volume, and the orbital
term of the simple trace formula at `p'` is the volume at `p` times an orbital integral at `p'`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Algebra Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Generic

variable {C C' : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [MeasurableSpace C] [BorelSpace C] [Group C'] [TopologicalSpace C'] [IsTopologicalGroup C']
  [MeasurableSpace C'] [BorelSpace C']

/-- The homeomorphism `Λ \ C ≃ Λ' \ C'` induced by an isomorphism of topological groups
`e : C ≃ C'` that maps the subgroup `Λ` onto `Λ'`. -/
def leftQuotientCongr (e : C ≃ₜ* C') (Λ : Subgroup C) (Λ' : Subgroup C')
    (h : ∀ x : C, e x ∈ Λ' ↔ x ∈ Λ) : LeftQuotient Λ ≃ₜ LeftQuotient Λ' :=
  Homeomorph.Quotient.congr e.toHomeomorph (by
    intro y z
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change z * y⁻¹ ∈ Λ ↔ e z * (e y)⁻¹ ∈ Λ'
    rw [← _root_.map_inv, ← _root_.map_mul]
    exact (h _).symm)

@[simp] theorem leftQuotientCongr_mk (e : C ≃ₜ* C') (Λ : Subgroup C) (Λ' : Subgroup C')
    (h : ∀ x : C, e x ∈ Λ' ↔ x ∈ Λ) (x : C) :
    leftQuotientCongr e Λ Λ' h (Quotient.mk _ x) = Quotient.mk _ (e x) := rfl

/-- **Volumes along an isomorphism.** Let `e : C ≃ C'` be an isomorphism of topological groups
mapping the subgroup `Λ` onto `Λ'`. If `ν` on `Λ \ C` is compatible with a right-invariant
measure `μ` on `C` and counting measure on `Λ`, then its image on `Λ' \ C'` is compatible with
`e_* μ` and counting measure on `Λ'`, and has the same total mass. -/
theorem exists_isCompatible_count_map (e : C ≃ₜ* C') (Λ : Subgroup C) (Λ' : Subgroup C')
    (h : ∀ x : C, e x ∈ Λ' ↔ x ∈ Λ)
    [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
    [MeasurableSpace (LeftQuotient Λ')] [BorelSpace (LeftQuotient Λ')]
    (μC : Measure C) (νq : Measure (LeftQuotient Λ)) (hν : IsCompatible Λ μC Measure.count νq) :
    ∃ ν' : Measure (LeftQuotient Λ'),
      IsCompatible Λ' (Measure.map e μC) Measure.count ν' ∧ ν' Set.univ = νq Set.univ := by
  let eΛ := subgroupContinuousMulEquiv e Λ Λ' h
  let eQ := leftQuotientCongr e Λ Λ' h
  have hmap := isCompatible_map_equiv e Λ Λ' eΛ (fun _ => rfl) eQ (fun _ => rfl) μC
    Measure.count νq hν
  have hcount : Measure.map eΛ (Measure.count : Measure Λ) = Measure.count :=
    map_count_measurableEquiv eΛ.toHomeomorph.toMeasurableEquiv
  refine ⟨Measure.map eQ νq, by simpa only [hcount] using hmap, ?_⟩
  rw [Measure.map_apply eQ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

end Generic

section Adelic

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)
  (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

/-- **Equal volumes.** Let `p, p' ∈ Γ₀` have coordinates `a = D.involution.twistedNorm δ` and
`y⁻¹ a y`. If `νΓ` on `(Γ₀ ∩ C(p)) \ C(p)` is compatible with a measure `μC` on the centralizer
`C(p)` of `p` in `N₀`, there is a measure on `(Γ₀ ∩ C(p')) \ C(p')` compatible with the image of
`μC` under `unitaryCentralizerConj`, with the same total mass. -/
theorem exists_isCompatible_unitaryCentralizerConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀)))
    (νΓ : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p))))
    (hνΓ : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)) μC
      Measure.count νΓ) :
    ∃ νΓ' : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p'))),
      IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p'))
        (Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC) Measure.count νΓ' ∧
      νΓ' Set.univ = νΓ Set.univ :=
  exists_isCompatible_count_map (unitaryCentralizerConj D hG₀ δ y hp hp') _ _
    (fun t => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact mem_rational_unitaryCentralizerConj_iff D hG₀ δ y hp hp' t)
    μC νΓ hνΓ

/-- **Orbital terms at a rational conjugate.** Let `p, p' ∈ Γ₀` have coordinates
`a = D.involution.twistedNorm δ` and `y⁻¹ a y`, let `μC` be a right-invariant measure on the
centralizer `C(p)` of `p` in `N₀`, finite on compacts and positive on open sets, and `νΓ` on
`(Γ₀ ∩ C(p)) \ C(p)` compatible with `μC` and counting measure. Let `μC'` be the image of `μC` on
`C(p')` under `unitaryCentralizerConj`, and `νC'` on `C(p') \ N₀` compatible with Haar measure and
`μC'`. Then for every admissible triple `(μ'', ν'', νΓ'')` at `p'` the volume `νΓ''` is finite
exactly when `νΓ` is, the orbit functions are integrable for `ν''` exactly when they are for `νC'`,
and the orbital term at `p'` is `vol_νΓ((Γ₀ ∩ C(p)) \ C(p)) · O_{p'}(φ)`, the orbital integral
taken with `νC'`. -/
theorem twistedOrbitalTerm_eq_of_unitaryCentralizerConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀)))
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (νΓ : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p))))
    (hνΓ : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)) μC
      Measure.count νΓ)
    (μC' : Measure (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))) [μC'.IsMulRightInvariant]
    (hμ : μC' = Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC)
    (νC' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))))
    (hνC' : IsCompatible (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))
      (Measure.haar : Measure N₀) μC' νC')
    (μ'' : Measure (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))) [μ''.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ''] [μ''.IsOpenPosMeasure]
    (ν'' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))))
    (νΓ'' : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p'))))
    (hν'' : IsCompatible (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))
      (Measure.haar : Measure N₀) μ'' ν'')
    (hνΓ'' : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')) μ''
      Measure.count νΓ'') :
    (νΓ'' Set.univ ≠ ⊤ ↔ νΓ Set.univ ≠ ⊤) ∧
      (∀ φ : N₀ → ℂ, Integrable (twistedOrbitFunction (MonoidHom.id N₀) (p' : N₀) φ) ν'' ↔
        Integrable (twistedOrbitFunction (MonoidHom.id N₀) (p' : N₀) φ) νC') ∧
      ∀ φ : N₀ → ℂ, twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) (p' : N₀) ν'' νΓ'' φ =
        ((νΓ Set.univ).toReal : ℂ) * twistedOrbitalIntegral (MonoidHom.id N₀) (p' : N₀) νC' φ := by
  subst hμ
  have : IsFiniteMeasureOnCompacts
      (Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC) :=
    IsFiniteMeasureOnCompacts.map μC (unitaryCentralizerConj D hG₀ δ y hp hp').toHomeomorph
  have : (Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC).IsOpenPosMeasure :=
    (unitaryCentralizerConj D hG₀ δ y hp hp').continuous.isOpenPosMeasure_map
      (unitaryCentralizerConj D hG₀ δ y hp hp').surjective
  obtain ⟨νΓ', hνΓ', hvol⟩ :=
    exists_isCompatible_unitaryCentralizerConj D hG₀ δ y hp hp' μC νΓ hνΓ
  obtain ⟨h1, h2, h3⟩ := twistedOrbitalTerm_eq_of_isCompatible Γ₀ (MonoidHom.id N₀)
    continuous_id (p' : N₀) Measure.haar μ''
    (Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC) hν'' hνC' hνΓ'' hνΓ'
  refine ⟨by rw [h1, hvol], h2, fun φ => ?_⟩
  rw [h3 φ]
  simp only [twistedOrbitalTerm, hvol]

end Adelic

end Langlands.Shimura.HarrisClozel
