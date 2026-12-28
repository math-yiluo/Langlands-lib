import Langlands.Endoscopy.GenericIntertwining.UnitaryCellTest
import Langlands.Endoscopy.GenericIntertwining.LeviSpecialization
import Langlands.Endoscopy.SU21.CoefficientProof

/-! # The two grades on a multipliable root and continued Jacquet lines -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining
open HarmonicAnalysis SU21

universe u
variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H] [BorelSpace H]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup H} {D P : Parabolic H}
    {w : Lift D P} {I : Type*} [Fintype I] {L : D.M →* Multiplicative (I → ℤ)}
    {q : ℝ} {b : ℂ → I → ℂ} {π₀ : Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ D.M V} {z : ℂ}
    [MeasurableSpace w.domain] {ξ : Measure w.domain}
    {J : (D.ind (τ z)).IntertwiningMap (P.ind (w.act (τ z)))}

set_option maxHeartbeats 1800000

/-- Restrict the integral and both Jacquet functionals with the same
coordinate. The target has the reflected character at the negative parameter. -/
theorem UnitaryCell.coefficient {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    {ψ : UnitaryAdditiveCharacter E} {dx : AdditiveHaarMeasure E}
    {dy : AdditiveHaarMeasure (TraceZero F E)} [SFinite dx.measure] [SFinite dy.measure]
    {χ : Quasicharacter E} {δ : ContinuousMonoidHom (normOne F E) ℂˣ} {s : ℂ}
    (y : w.JacquetLine K τ) (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ)
    (ht' : P.toLevi.HasFlatExtensions K (fun u => w.act (τ u)))
    (hz : z ∈ y.S) (hj : w.Realizes (τ z) ξ J)
    (r : RankOneChart D.N P.N w.rep ξ (SU21.w F E) (fun v : E × TraceZero F E => n v.1 v.2)
      (dx.measure.prod dy.measure))
    (ℓ : SmoothDual (τ z)) (he : y.ω = ℓ.val) (he' : y.ωw = ℓ.val)
    (r₁ : UnitaryCell y.left y.ρ r.ι ψ dx dy) (r₂ : UnitaryCell y.right y.ρ r.ι ψ dx dy)
    (h₁ : UnitaryWeight D (τ z) ℓ.val r.ι χ δ s)
    (h₂ : UnitaryWeight P (w.act (τ z)) ℓ.val r.ι (reflected F χ) δ (-s))
    (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) (hδ : ∀ x, ‖(δ x : ℂ)‖ = 1)
    {t : E} (hu : ψ.complex t ≠ 1) (hs : 0 < s.re) {C : ℂ}
    (hc : ∀ f ∈ induced s χ δ, LocalCoefficientAt C (whittaker ψ dx dy f)
      (regularWhittaker ψ dx dy t (intertwine dx dy f))) (f : D.sections (τ z)) :
    C * (y.Ωw z).val (J f) = (y.Ω z).val f := by
  have hsrc := y.source
  have htgt := y.target
  rw [he] at hsrc
  rw [he'] at htgt
  have htau : (fun u => w.act (τ u)) = fun u =>
      unramifiedTwist (w.act π₀) (L.comp w.levi.symm.toMonoidHom) q (b u) := by
    rw [hτ]
    rfl
  have hi : r.read ℓ (P.eval (w.act (τ z)) (J f)) = intertwine dx dy (r.read ℓ (D.eval _ f)) := by
    funext g
    obtain ⟨hint, hval⟩ := r.weyl ℓ (hj f) g
    exact hval.symm.trans (integral_prod _ hint)
  have hη (x : Eˣ) : ‖(reflected F χ x : ℂ)‖ = 1 := by
    show ‖(((χ (barHom F x))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  have h := hc (r.read ℓ (D.eval _ f)) (h₁.section_of r₁.continuous f)
  unfold LocalCoefficientAt at h
  rw [← hi, r₁.source hsrc hτ hb ht hz h₁ hχ hδ f hu hs,
    r₂.regular htgt htau hb ht' hz h₂ hη hδ (J f) hu] at h
  exact h

namespace InversionField

open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.NonabelianSystem
open private SU21.line_topology' from Langlands.Endoscopy.SU21.JacquetProof

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

variable {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p) (A : Extension k)
    (e : ReciprocityFamily k) (ε : Assignment.{u,u} k) (hε : IsSystem k e ε)
    (ψ : AdditiveCharacter k A) (μ : SelfDualMeasure k A ψ)
    (ν : ∀ R : InversionField k A, SelfDualMeasure k R.val
      (traceCharacter k A R.val R.property ψ))
    (F E : InversionField k A) (h : F.val.field ≤ E.val.field)
    (a : ShahidiStep (InversionField k A)) (t : ℂ) (y : w.JacquetLine K τ)

private theorem characteristic (T : PadicField.{u} p) : CharZero T.Carrier :=
  Algebra.charZero_of_charZero (Padic p) T.Carrier

/-- A single multipliable root with both of its grades. The middle
character is unchanged on reflection. -/
def UnitaryModels (ξ : Measure w.domain) (z : ℂ) : Prop :=
  letI : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  letI : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  letI : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  letI := (fieldData k F.val).topology
  letI := (fieldData k F.val).valuativeRel
  letI := (fieldData k F.val).localField
  letI := (fieldData k E.val).topology
  letI := (fieldData k E.val).valuativeRel
  letI := (fieldData k E.val).localField
  letI : CharZero F.val.field := characteristic (F.val.asPadicField (p := p))
  letI : CharZero E.val.field := characteristic (E.val.asPadicField (p := p))
  letI : IsModuleTopology F.val.field E.val.field :=
    PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
  letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  letI := LocalFieldTopology.totallyDisconnectedSpace E.val.field
  letI := borel F.val.field
  letI := borel E.val.field
  letI : BorelSpace F.val.field := ⟨rfl⟩
  letI : BorelSpace E.val.field := ⟨rfl⟩
  a.line.roots = [.su F E] ∧
  ∃ quad : Algebra.IsQuadraticExtension F.val.field E.val.field,
    letI := quad
    ∃ dy : AdditiveHaarMeasure (TraceZero F.val.field E.val.field),
      let ψF := traceCharacter k A F.val F.property ψ
      let ψE := traceCharacter k F.val E.val h ψF
      let dx := (ν E).val
      LineSelfDual ψF dy ∧
      ∃ (χ : FieldCharacter k E.val) (δ : ContinuousMonoidHom (normOne F.val.field E.val.field) ℂˣ)
        (η : FieldCharacter k F.val), (∀ x, ‖(χ x : ℂ)‖ = 1) ∧ (∀ x, ‖(δ x : ℂ)‖ = 1) ∧
        IsNormSign E.val.field η ∧
        let s : ℂ := a.multiple.val * t
        a.grades = unitaryGrades k A e ε (oppositeCharacter k A ψ) (oppositeMeasure k A ψ μ)
          F E (inducingChar χ δ) (restrictChar F.val.field χ * η) ∧ 0 < s.re ∧ s.re < 1 / 2 ∧
        ∃ (ℓ : SmoothDual (τ z)) (r : RankOneChart D.N P.N w.rep ξ (SU21.w F.val.field E.val.field)
          (fun v : E.val.field × TraceZero F.val.field E.val.field => n v.1 v.2)
          (dx.measure.prod dy.measure)),
          y.ω = ℓ.val ∧ y.ωw = ℓ.val ∧
          Nonempty (UnitaryCell y.left y.ρ r.ι ψE dx dy) ∧
          Nonempty (UnitaryCell y.right y.ρ r.ι ψE dx dy) ∧
          UnitaryWeight D (τ z) ℓ.val r.ι χ δ s ∧
          UnitaryWeight P (w.act (τ z)) ℓ.val r.ι (reflected F.val.field χ) δ (-s)

include hε in
theorem unitary_models_coefficient
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ)
    (ht' : P.toLevi.HasFlatExtensions K (fun u => w.act (τ u)))
    (hz : z ∈ y.S) (hj : w.Realizes (τ z) ξ J)
    (hr : UnitaryModels k A e ε ψ μ ν F E h a t y ξ z) (f : D.sections (τ z)) :
    a.coefficient (conjugate k A e ε hε ψ μ ν) t * (y.Ωw z).val (J f) = (y.Ω z).val f := by
  let : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  let : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  let : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (fieldData k F.val).topology
  let := (fieldData k F.val).valuativeRel
  let := (fieldData k F.val).localField
  let := (fieldData k E.val).topology
  let := (fieldData k E.val).valuativeRel
  let := (fieldData k E.val).localField
  let : CharZero F.val.field := characteristic (F.val.asPadicField (p := p))
  let : CharZero E.val.field := characteristic (E.val.asPadicField (p := p))
  let : IsModuleTopology F.val.field E.val.field :=
    PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := LocalFieldTopology.totallyDisconnectedSpace E.val.field
  let := borel F.val.field
  let := borel E.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  have : BorelSpace E.val.field := ⟨rfl⟩
  obtain ⟨hroot, quad, dy, hdy, χ, δ, η, hχ, hδ, hη, hg, hs, hs', ℓ, r, he, he',
    ⟨r₁⟩, ⟨r₂⟩, h₁, h₂⟩ := hr
  let ψF := traceCharacter k A F.val F.property ψ
  let ψE := traceCharacter k F.val E.val h ψF
  obtain ⟨u, hu⟩ := SL2.exists_shift ψE
  have htop := SU21.line_topology' (F := F.val.field) (E := E.val.field)
  have : LocallyCompactSpace (TraceZero F.val.field E.val.field) := htop.1
  have : SecondCountableTopology (TraceZero F.val.field E.val.field) := htop.2
  have hc := (((unitary_coefficient k A e ε hε ψ μ ν F E h a.line hroot dy hdy
    χ δ η hχ hδ hη).2.1 _ hs hs').2 u hu _).mpr rfl
  rw [ShahidiStep.coefficient, hg]
  exact UnitaryCell.coefficient y hτ hb ht ht' hz hj r ℓ he he' r₁ r₂ h₁ h₂ hχ hδ hu hs hc f

end InversionField
end Langlands.Endoscopy.GenericIntertwining
