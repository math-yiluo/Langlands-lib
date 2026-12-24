import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularApproach
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylContinuation

/-! # Regular approach at a prescribed wall coordinate -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily

open Langlands.RealReductive Langlands.Archimedean Filter Set
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {H : P.splitPart} {x : P.ComplexDual} {ν : ℂ → P.ComplexDual} {t : ℕ → ℂ}
  {U : Subgroup G} {χ : U →* ℂˣ}

open Langlands.Analysis.Meromorphic

/-- An affine approach on which the change of the wall coordinate is the
line parameter. The base point can have nonzero wall coordinate. -/
structure OffsetApproach (A : w.MeromorphicFamily σ x) (H : P.splitPart)
    (ν : ℂ → P.ComplexDual) (t : ℕ → ℂ) : Prop where
  affine : ParameterLine ν
  base : ν 0 = x
  coord : ∀ z, ν z H = z + x H
  positive : ∀ n, 0 < (t n).re
  limit : Tendsto t atTop (𝓝[≠] 0)
  regular : ∀ n, ν (t n) ∈ A.regular

/-- Apply the origin construction to the translate of both regular domains. -/
theorem exists_offset (A : w.MeromorphicFamily σ x) (hH : H ≠ 0)
    {D : Set P.ComplexDual} (hoD : IsOpen D) (hdD : Dense D) :
    ∃ ν t, A.OffsetApproach H ν t ∧ ∀ n, ν (t n) ∈ D := by
  let Z : w.MeromorphicFamily σ 0 := {
    regular := univ
    op := fun _ => 0
    mero := by
      intro F _ L
      have he : pictureCoefficient 0 (w.parameter 0) (fun u => (0 : w.Operator σ u)) F L =
          fun _ => 0 := by
        funext u
        rw [pictureCoefficient, inPicture_apply]
        change L (Q.normalizedInductionEmbed _ _ (flatTransport _ _ _ 0)) = 0
        rw [map_zero, map_zero, map_zero]
      rw [he]
      exact isMeromorphicOn_const _ }
  let e := Homeomorph.addLeft x
  obtain ⟨p, t, hp, ht⟩ := Z.exists_approach hH rfl
    ((A.isOpen.inter hoD).preimage e.continuous)
    ((A.dense.inter_of_isOpen_right hdD hoD).preimage e.isOpenMap)
  refine ⟨fun z => x + p z, t, ⟨?_, ?_, ?_, hp.positive, hp.limit, fun n => (ht n).1⟩,
    fun n => (ht n).2⟩
  · obtain ⟨y, d, h⟩ := hp.affine
    exact ⟨x + y, d, by simp only [h, add_assoc]⟩
  · rw [hp.base, add_zero]
  · intro z
    change x H + p z H = z + x H
    rw [hp.coord, add_comm]

/-- A constant scalar multiplies the assigned value as well as its regular tests. -/
theorem RegularAt.scale_const {A : w.MeromorphicFamily σ x} {y : P.ComplexDual}
    (h : A.RegularAt y) (a : ℂ) : (A.scale (isMeromorphicOn_const a)).RegularAt y := by
  refine ⟨SmoothContinuous.smul h.continuous a, ?_⟩
  exact h.test.smul (fun _ hf => continuousWithinAt_const.mul (hf.mono inter_subset_right))

/-- For one factor the limiting correction can be any nonzero scalar. Retain
it on the operator so the factors can cancel in a product. -/
theorem whittaker_at_ratio {A : w.MeromorphicFamily σ (ν 0)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    {Ω' : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}
    (hA : A.RegularAt (ν 0)) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (ho : LineForms σ ν Ω) (hw : LineForms (w.act σ) (fun z => w.parameter (ν z)) Ω')
    (hp : ContinuousAt ν 0) (ht : Tendsto t atTop (𝓝 0)) (hr : ∀ n, ν (t n) ∈ A.regular)
    {c : ℂ → ℂ} {a : ℂˣ} (hc : Tendsto (fun n => c (t n)) atTop (𝓝 (a : ℂ)))
    (he : ∀ᶠ n in atTop, ∀ F ∈ kFiniteVectors (Ind P σ (ν 0)) R.maximalCompact,
      let f := flatTransport σ (ν 0) (ν (t n)) F
      c (t n) * (Ω' (t n)).val (A.op (ν (t n)) f) = (Ω (t n)).val f) :
    w.WhittakerEquation σ (ν 0) ((a : ℂ) • A.op (ν 0)) (Ω 0) (Ω' 0) := by
  refine whittaker_of_limit (hA.scale_const a) hσ ha ho hw hp ht
    (fun n => ⟨mem_univ _, hr n⟩) (c := fun z => c z / a) ?_ ?_
  · simpa only [div_self (Units.ne_zero a)] using hc.div_const (a : ℂ)
  · filter_upwards [he] with n h F hF
    dsimp only [scale]
    rw [Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc,
      div_mul_cancel₀ _ (Units.ne_zero a)]
    exact h F hF

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily
