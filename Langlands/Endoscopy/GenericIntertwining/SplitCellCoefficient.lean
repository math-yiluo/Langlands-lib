import Langlands.Endoscopy.GenericIntertwining.SplitCellTest
import Langlands.Endoscopy.GenericIntertwining.LeviSpecialization
import Langlands.Endoscopy.SL2ShahidiProof

/-! # A split local coefficient on continued Jacquet lines -/

noncomputable section
open MeasureTheory Filter
namespace Langlands.Endoscopy.GenericIntertwining

open GroupScheme.SplitExistence HarmonicAnalysis SL2

universe u
variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H] [BorelSpace H]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {U K : Subgroup H} {D P : Parabolic H}
    {χ : U →* ℂˣ} {c : JacquetCell U} {w : Lift D P}
    {I : Type*} [Fintype I] {L : D.M →* Multiplicative (I → ℤ)}
    {q : ℝ} {b : ℂ → I → ℂ} {π₀ : Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ D.M V} {Ω : ∀ z, Whittaker.functionals U χ (D.ind (τ z))}
    {S B : Set ℂ} {z : ℂ}
    [MeasurableSpace w.domain] {ξ : Measure w.domain}
    {J : (D.ind (τ z)).IntertwiningMap (P.ind (w.act (τ z)))}

section Source

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {ψ : UnitaryAdditiveCharacter F} {dx : AdditiveHaarMeasure F}
    {η : Quasicharacter F} {s : ℂ}
    {a : RankOneChart D.N P.N w.rep ξ (shahidiWeyl F) sl2Upper dx.measure}
    {ℓ : SmoothDual (τ z)}

omit [MeasurableSpace H] [BorelSpace H] in
/-- Convergence of the weak Weyl integral already implies convergence
of the source rank-one Jacquet integral. The two lifts differ by `m(-1)`. -/
theorem RankOneChart.source_integrable
    (a : RankOneChart D.N P.N w.rep ξ (shahidiWeyl F) sl2Upper dx.measure)
    (hj : w.Realizes (τ z) ξ J) (f : D.sections (τ z))
    (hf : IsSection η s (a.read ℓ (D.eval _ f))) (ψ : UnitaryAdditiveCharacter F) :
    Integrable (fun x => a.read ℓ (D.eval _ f) (chart x) * ψ.complex (-x)) dx.measure := by
  have hi := ((a.weyl ℓ (hj f) 1).1).const_mul (η (-1) : ℂ)
  have hx : Integrable (fun x => a.read ℓ (D.eval _ f) (chart x)) dx.measure := by
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_one, shahidi_chart, hf.neg_one_mul, ← mul_assoc,
      quasicharacter_neg_one_mul_self, one_mul]
  exact hx.mul_bdd (c := 1) (ψ.continuous_complex.comp continuous_neg).aestronglyMeasurable
    (Eventually.of_forall fun x => (ψ.norm_complex (-x)).le)

/-- Both the character difference and the undifferenced integral
give the continued source value. -/
theorem SplitCell.sourceValue (r : SplitCell c χ a.ι ψ dx)
    (h : c.Continues χ D K τ ℓ.val Ω S B)
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ) (hz : z ∈ S)
    (hw : SplitWeight D (τ z) ℓ.val a.ι η s)
    (hj : w.Realizes (τ z) ξ J) (f : D.sections (τ z)) :
    a.JacquetValue ℓ sl2Weyl (fun x => ψ.complex (-x)) (D.eval (τ z) f) ((Ω z).val f) := by
  have hf : IsSection η s (a.read ℓ (D.eval (τ z) f)) := hw.section_of r.continuous f
  have hi := a.source_integrable hj f hf ψ
  let t := (exists_shift ψ).choose
  have he := (r.targetValue h hτ hb ht hz hw f t).2
  rw [a.difference] at he
  have Hd : omega ψ dx (difference t (a.read ℓ (D.eval _ f))) =
      -((ψ.complex t - 1) * (Ω z).val f) := by
    rw [← he, ← integral_neg]
    unfold omega
    apply integral_congr_ae
    filter_upwards with x
    simp only [difference, chart, ← neg_mul, neg_sub]
  rw [omega_difference ψ dx hi, ← neg_mul, neg_sub] at Hd
  exact ⟨hi, mul_left_cancel₀ (one_sub_shift_ne_zero ψ) Hd⟩

end Source

namespace InversionField

open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.NonabelianSystem

variable {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p) (A : Extension k)
    (e : ReciprocityFamily k) (ε : Assignment.{u,u} k) (hε : IsSystem k e ε)
    (ψ : AdditiveCharacter k A) (μ : SelfDualMeasure k A ψ)
    (ν : ∀ E : InversionField k A, SelfDualMeasure k E.val
      (traceCharacter k A E.val E.property ψ))
    (F : InversionField k A) (a : ShahidiStep (InversionField k A)) (t : ℂ)
    (y : w.JacquetLine K τ)

/-- A split root acting on both Jacquet models, with a single smooth
Levi functional and one prescribed grade. -/
def SplitModels (ξ : Measure w.domain) (z : ℂ) : Prop :=
  letI := (fieldData k F.val).topology
  letI := (fieldData k F.val).valuativeRel
  letI := (fieldData k F.val).localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  letI := borel F.val.field
  letI : BorelSpace F.val.field := ⟨rfl⟩
  a.line.roots = [.sl F] ∧
  ∃ η : FieldCharacter k F.val, (∀ x, ‖(η x : ℂ)‖ = 1) ∧
    let φ := traceCharacter k A F.val F.property ψ
    let dx := (ν F).val
    let s : ℂ := a.multiple.val * t
    a.grades = [monomial k A e ε (oppositeCharacter k A ψ) (oppositeMeasure k A ψ μ)
      F η 1 one_pos] ∧ 0 < s.re ∧ s.re < 1 ∧
    ∃ (ℓ : SmoothDual (τ z))
      (r : RankOneChart D.N P.N w.rep ξ (shahidiWeyl F.val.field) sl2Upper dx.measure),
      y.ω = ℓ.val ∧ y.ωw = ℓ.val ∧
      Nonempty (SplitCell y.left y.ρ r.ι φ dx) ∧ Nonempty (SplitCell y.right y.ρ r.ι φ dx) ∧
      SplitWeight D (τ z) ℓ.val r.ι η s ∧
      SplitWeight P (w.act (τ z)) ℓ.val r.ι η⁻¹ (-s)

include hε in
theorem split_models_coefficient
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ)
    (ht' : P.toLevi.HasFlatExtensions K (fun u => w.act (τ u)))
    (hz : z ∈ y.S) (hj : w.Realizes (τ z) ξ J)
    (hr : SplitModels k A e ε ψ μ ν F a t y ξ z) (f : D.sections (τ z)) :
    a.coefficient (conjugate k A e ε hε ψ μ ν) t * (y.Ωw z).val (J f) = (y.Ω z).val f := by
  let := (fieldData k F.val).topology
  let := (fieldData k F.val).valuativeRel
  let := (fieldData k F.val).localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := borel F.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  obtain ⟨hroot, η, hη, hg, hs, hs', ℓ, r, he, he', ⟨r₁⟩, ⟨r₂⟩, h₁, h₂⟩ := hr
  have hsrc := y.source
  have htgt := y.target
  rw [he] at hsrc
  rw [he'] at htgt
  have htau : (fun u => w.act (τ u)) = fun u =>
      unramifiedTwist (w.act π₀) (L.comp w.levi.symm.toMonoidHom) q (b u) := by
    rw [hτ]
    rfl
  apply split_restriction k A e ε hε ψ μ ν F a t ℓ _ _ (hj f)
  exact ⟨hroot, η, hη, hg, hs, hs', r, h₁.section_of r₁.continuous f,
    r₁.sourceValue hsrc hτ hb ht hz h₁ hj f, r₂.targetValue htgt htau hb ht' hz h₂ (J f) _⟩

end InversionField
end Langlands.Endoscopy.GenericIntertwining
