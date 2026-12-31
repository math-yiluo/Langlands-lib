import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Unitary.AdmissibleFormUniqueness
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Topology.LocallyProfiniteProof

/-! # Irreducible generators for the tempered twisted trace span -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis BaseChange
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace Diagonal

section Forms

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

private theorem cofinal (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (H : OpenSubgroup G) : ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H :=
  ((Topology.LocallyProfiniteProof.vanDantzig G).mp
    Topology.isLocallyProfinite_of_mathlib).2 H H.mem_nhds_one

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
private theorem scaled (b : InvariantPositiveForm ρ) (c : ℂ) (v w : V) :
    b.inner (c • v) (c • w) = (conj c * c) * b.inner v w := by
  have h : b.inner v (c • w) = c * b.inner v w := by
    let := b.toInnerProductCore
    exact InnerProductSpace.Core.inner_smul_right v w
  rw [b.smul_left, h, mul_assoc]

private theorem normalize (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (b : InvariantPositiveForm ρ) (θ : G ≃* G) (χ : G →* ℂˣ)
    (hχ : ∀ g, ‖(χ g : ℂ)‖ = 1) (A : V ≃ₗ[ℂ] V)
    (hA : ∀ g v, ρ (θ g) (A v) = (χ g : ℂ) • A (ρ g v)) :
    ∃ c : ℂˣ, ∀ v w, b.inner ((c • A) v) ((c • A) w) = b.inner v w := by
  let d : InvariantPositiveForm ρ := {
    inner := fun v w => b.inner (A v) (A w)
    conj_inner_symm := fun v w => b.conj_inner_symm (A v) (A w)
    re_inner_nonneg := fun v => b.re_inner_nonneg (A v)
    add_left := by intros; rw [map_add, b.add_left]
    smul_left := by intros; rw [map_smul, b.smul_left]
    definite := fun v h => A.injective ((b.definite (A v) h).trans (map_zero A).symm)
    invariant := by
      intro g v w
      have e := b.invariant (θ g) (A v) (A w)
      rw [hA, hA, scaled, Complex.conj_mul', hχ, Complex.ofReal_one, one_pow, one_mul] at e
      exact e }
  obtain ⟨a, ha, hd⟩ := b.exists_pos_rescale_eq d (cofinal G) hρ hi
  let c : ℂˣ := Units.mk0 ((Real.sqrt a : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'))
  refine ⟨c, fun v w => ?_⟩
  have e : b.inner (A v) (A w) = (a : ℂ) * b.inner v w := by
    change d.inner v w = _
    rw [hd, InvariantPositiveForm.rescale_inner]
  have hc : conj (c : ℂ) * (c : ℂ) = (a : ℂ)⁻¹ := by
    change conj ((Real.sqrt a : ℂ)⁻¹) * (Real.sqrt a : ℂ)⁻¹ = _
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt ha.le]
  rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, scaled, hc, e,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

end Forms

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

private def span (X : SourceSpace F) := Submodule.span ℂ
  {x | ∃ σ : TemperedOmega.{u} X, σ.π.IsIrreducible ∧ x = σ.trace}

private theorem of_equiv (hX : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) (hB : IsAdmissible B.representation) (hi : B.IsIrreducible)
    (j : B.representation.IntertwiningMap τ.π.representation) (hj : Function.Injective j)
    (A : B ≃ₗ[ℂ] B) (hA : ∀ g v, B.representation (rationalPoints.mapEquiv X.α g) (A v) =
      (X.D.ω g : ℂ) • A (B.representation g v)) :
    twistedDistribution X.D.dg B.representation hB A.toLinearMap ∈ span.{u} X := by
  obtain ⟨b, _⟩ := τ.unitary
  obtain ⟨c, hc⟩ := normalize hB hi (b.comap j hj) (rationalPoints.mapEquiv X.α)
    X.D.ω hX.1 A hA
  let σ : TemperedOmega.{u} X := {
    π := B
    admissible := hB
    length := SmoothRep.hasFiniteLength_of_isIrreducible hi
    A := c • A
    intertwines := by
      intro g v
      rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, map_smul, hA, smul_comm]
    unitary := ⟨b.comap j hj, hc⟩
    tempered := by
      intro D E i p hinj hp hE
      exact τ.tempered D E (j.comp i) p (hj.comp hinj) hp hE }
  have hm : σ.trace ∈ span.{u} X := Submodule.subset_span ⟨σ, hi, rfl⟩
  change twistedDistribution X.D.dg B.representation hB ((c : ℂ) • A.toLinearMap) ∈ _ at hm
  erw [twistedDistribution_smul X.D.dg B.representation hB (c : ℂ) A.toLinearMap] at hm
  simpa only [inv_smul_smul₀ c.ne_zero] using (span.{u} X).smul_mem (c : ℂ)⁻¹ hm

private theorem block (hX : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) (hB : IsAdmissible B.representation) (hi : B.IsIrreducible)
    (j : B.representation.IntertwiningMap τ.π.representation) (hj : Function.Injective j)
    (q : τ.π.representation.IntertwiningMap B.representation) :
    twistedDistribution X.D.dg B.representation hB
      (q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap) ∈ span.{u} X := by
  let θ := rationalPoints.mapEquiv X.α
  let T : (twist X.D.ω B.representation).IntertwiningMap
      (B.representation.comp θ.toMonoidHom) :=
    ⟨q.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ j.toLinearMap, fun g => by
      apply LinearMap.ext
      intro v
      change q (τ.A (j ((X.D.ω g : ℂ) • B.representation g v))) =
        B.representation (θ g) (q (τ.A (j v)))
      rw [map_smul, j.isIntertwining, map_smul, ← τ.intertwines, q.isIntertwining]⟩
  let := (isIrreducible_twist_iff X.D.ω B.representation).mpr hi
  let := Induction.isIrreducible_comp_of_surjective B.representation θ.toMonoidHom θ.surjective hi
  change twistedDistribution X.D.dg B.representation hB T.toLinearMap ∈ _
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with h | h
  · refine of_equiv hX τ B hB hi j hj (T.ofBijective h).toLinearEquiv ?_
    intro g v
    have e := LinearMap.congr_fun (T.isIntertwining' g) v
    change T ((X.D.ω g : ℂ) • B.representation g v) = B.representation (θ g) (T v) at e
    rw [map_smul] at e
    exact e.symm
  · rw [h]
    have hz : twistedDistribution X.D.dg B.representation hB 0 = 0 := by
      simpa only [zero_smul] using twistedDistribution_smul X.D.dg B.representation hB 0 0
    exact hz.symm ▸ (span.{u} X).zero_mem

end Diagonal

/-- The trace of any finite-length tempered twisted pair is spanned by those with
irreducible underlying representation. -/
theorem irreducibleSpan : IrreducibleSpan.{u} := by
  intro F _ _ _ _ _ X hX τ
  obtain ⟨b, _⟩ := τ.unitary
  let : IsNoetherian (MonoidAlgebra ℂ (rationalPoints X.G)) τ.π.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp τ.length).1
  let : IsSemisimpleModule (MonoidAlgebra ℂ (rationalPoints X.G)) τ.π.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (admissibleUnitarySemisimplicity _ (Diagonal.cofinal _) _ _ τ.admissible ⟨b⟩)
  obtain ⟨n, S, q, hS, hsum⟩ := exists_irreducible_diagonal_resolution τ.π.representation
  let π (i : Fin n) := (S i).toRepresentation
  let j (i : Fin n) : (π i).IntertwiningMap τ.π.representation :=
    ⟨(S i).toSubmodule.subtype, fun _ => rfl⟩
  have hπ (i : Fin n) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective τ.admissible
  unfold TemperedOmega.trace
  rw [twistedDistribution_eq_sum_diagonal X.D.dg _ τ.admissible π hπ j q hsum]
  apply Submodule.sum_mem
  intro i _
  exact Diagonal.block hX τ (SmoothRep.of (π i) (hπ i).1) (hπ i)
    (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hS i))
    (j i) Subtype.val_injective (q i)

end Langlands.Stabilization.Local.WeightedPadic.Generation
