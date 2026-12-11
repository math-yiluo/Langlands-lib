import Langlands.Representation.RealReductive.ParabolicLeviCartanDensity

/-! # Connectedness of the Cartan centralizer of the complex Levi -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup Langlands.ComplexUnitZariskiClosure MvPolynomial NormedSpace Set

open private instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive

section PolynomialFunctions

variable {B ι : Type*} [Ring B] [Algebra ℂ B] [Fintype ι]
  (b : Module.Basis ι ℂ B)

private theorem complexPolynomial_parts (p : MvPolynomial ι ℂ) :
    (fun x : B => (aeval (b.equivFun x) p).re) ∈ polynomialFunctions B ∧
      (fun x : B => (aeval (b.equivFun x) p).im) ∈ polynomialFunctions B := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [aeval_C, Algebra.algebraMap_self_apply] using
      And.intro (const_mem_polynomialFunctions (𝔸 := B) c.re)
        (const_mem_polynomialFunctions (𝔸 := B) c.im)
  | add p q hp hq =>
    exact ⟨by simpa only [map_add, Complex.add_re, Pi.add_def] using
        (polynomialFunctions B).add_mem hp.1 hq.1,
      by simpa only [map_add, Complex.add_im, Pi.add_def] using
        (polynomialFunctions B).add_mem hp.2 hq.2⟩
  | mul_X p i hp =>
    have hr : (fun x : B => (b.equivFun x i).re) ∈ polynomialFunctions B :=
      dual_mem_polynomialFunctions (Complex.reLm.comp ((b.coord i).restrictScalars ℝ))
    have hi : (fun x : B => (b.equivFun x i).im) ∈ polynomialFunctions B :=
      dual_mem_polynomialFunctions (Complex.imLm.comp ((b.coord i).restrictScalars ℝ))
    refine ⟨?_, ?_⟩
    · simpa only [map_mul, aeval_X, Complex.mul_re, Pi.sub_def, Pi.mul_def] using
        (polynomialFunctions B).sub_mem ((polynomialFunctions B).mul_mem hp.1 hr)
          ((polynomialFunctions B).mul_mem hp.2 hi)
    · simpa only [map_mul, aeval_X, Complex.mul_im, Pi.add_def, Pi.mul_def] using
        (polynomialFunctions B).add_mem ((polynomialFunctions B).mul_mem hp.1 hi)
          ((polynomialFunctions B).mul_mem hp.2 hr)

end PolynomialFunctions

section Connectedness

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [finC : FiniteDimensional ℂ B] [Fintype ι] (b : Module.Basis ι ℂ B)

include finC

private theorem vanishing_isPrime_connectedComponent
    (H : Subgroup Bˣ) (hH : IsClosed (H : Set Bˣ)) :
    (vanishing b ((Subgroup.connectedComponentOfOne H).map H.subtype : Set Bˣ)).IsPrime := by
  classical
  let E := @isExpLieAlgebra_of_isClosed B _ NormedAlgebra.complexToReal _
    (FiniteDimensional.complexToReal B) H hH
  let K := (Subgroup.connectedComponentOfOne H).map H.subtype
  have hK : K = Subgroup.closure (H.subtype '' range E.expG) := by
    rw [← MonoidHom.map_closure, E.closure_range_expG]
  have hpath (u : Bˣ) (hu : u ∈ K) : ∃ f : ℂ → B,
      f 0 = 1 ∧ f 1 = (u : B) ∧ AnalyticOnNhd ℂ f univ ∧
        ∀ t : ℝ, f (t : ℂ) ∈ (Units.val : Bˣ → B) '' K := by
    rw [hK] at hu
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hu
      refine ⟨fun z => exp (z • (X : B)), by simp, ?_, ?_, ?_⟩
      · simp only [one_smul, Subgroup.coe_subtype, E.coe_expG]
      · intro z _
        exact (exp_analytic (𝕂 := ℂ) (z • (X : B))).comp
          (f := fun w : ℂ => w • (X : B)) (analyticAt_id.smul analyticAt_const)
      · intro t
        refine ⟨H.subtype (E.expG (t • X)), ?_, ?_⟩
        · rw [hK]
          exact Subgroup.subset_closure ⟨_, ⟨_, rfl⟩, rfl⟩
        · rw [Subgroup.coe_subtype, E.coe_expG]
          rfl
    | one =>
      exact ⟨fun _ => 1, rfl, rfl, analyticOnNhd_const, fun _ => ⟨1, K.one_mem, rfl⟩⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨f, hf0, hf1, hf, hfr⟩ := ihu
      obtain ⟨g, hg0, hg1, hg, hgr⟩ := ihv
      refine ⟨fun z => f z * g z, by simp only [hf0, hg0, mul_one],
        by simp only [hf1, hg1, Units.val_mul], hf.mul hg, ?_⟩
      intro t
      obtain ⟨s, hs, hsf⟩ := hfr t
      obtain ⟨w, hw, hwg⟩ := hgr t
      exact ⟨s * w, K.mul_mem hs hw, congrArg₂ (· * ·) hsf hwg⟩
    | inv u hu ih =>
      obtain ⟨f, hf0, hf1, hf, hfr⟩ := ih
      refine ⟨fun z => (↑u⁻¹ : B) * f (1 - z), by simp [hf1], by simp [hf0], ?_, ?_⟩
      · intro z _
        exact analyticAt_const.mul ((hf (1 - z) (mem_univ _)).comp
          (analyticAt_const.sub analyticAt_id))
      · intro t
        obtain ⟨s, hs, hsf⟩ := hfr (1 - t)
        exact ⟨u⁻¹ * s, K.mul_mem (K.inv_mem (hK.symm ▸ hu)) hs, by
          rw [Units.val_mul, hsf, Complex.ofReal_sub, Complex.ofReal_one]⟩
  apply vanishing_isPrime b ⟨1, K.one_mem⟩
  intro u hu v hv
  obtain ⟨f, hf0, hf1, hf, hfr⟩ := hpath (u⁻¹ * v) (K.mul_mem (K.inv_mem hu) hv)
  refine ⟨fun z => (u : B) * f z, by simp [hf0], by simp [hf1, ← Units.val_mul],
    analyticOnNhd_const.mul hf, ?_⟩
  intro t
  obtain ⟨s, hs, hsf⟩ := hfr t
  exact ⟨u * s, K.mul_mem hu hs, congrArg ((u : B) * ·) hsf⟩

private theorem connectedSpace_of_identityComponent_dense (H : Subgroup Bˣ)
    (hH : IsClosed (H : Set Bˣ)) (hlocus : locus b (H : Set Bˣ) = H)
    (hdense : ∀ p ∈ polynomialFunctions B,
      (∀ u ∈ connectedComponent (1 : H), p (u : Bˣ) = 0) →
        ∀ u ∈ H, p (u : B) = 0) : ConnectedSpace H := by
  let K := (Subgroup.connectedComponentOfOne H).map H.subtype
  have hv : vanishing b (K : Set Bˣ) = vanishing b (H : Set Bˣ) := by
    ext p
    rw [mem_vanishing, mem_vanishing]
    refine ⟨fun hp u hu => ?_, fun hp u hu => ?_⟩
    · obtain ⟨hr, hi⟩ := complexPolynomial_parts b p
      apply Complex.ext
      · exact hdense _ hr (fun v hv => congrArg Complex.re (hp v.val ⟨v, hv, rfl⟩)) u hu
      · exact hdense _ hi (fun v hv => congrArg Complex.im (hp v.val ⟨v, hv, rfl⟩)) u hu
    · obtain ⟨v, _, rfl⟩ := hu
      exact hp v.val v.property
  have he : subgroup b K = H := by
    ext u
    change (∀ p ∈ vanishing b (K : Set Bˣ), aeval (b.equivFun (u : B)) p = 0) ↔ _
    rw [hv]
    change u ∈ locus b (H : Set Bˣ) ↔ _
    rw [hlocus]; rfl
  rw [← he]
  exact connectedSpace_subgroup b K (vanishing_isPrime_connectedComponent b H hH)

end Connectedness

namespace ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "b" => Module.Basis.baseChange ℂ (Module.finBasis ℝ A)
local notation "M₀" => P.zeroLevi.identityComponent

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands

private local instance : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

private theorem locus_complexLeviCartanCentralizer (T : LieSubalgebra ℝ (M₀).lieAlgebra) :
    locus b (P.complexLeviCartanCentralizer T : Set Bˣ) = P.complexLeviCartanCentralizer T := by
  refine le_antisymm ?_ (subset_locus b _)
  intro z hz
  refine ⟨?_, fun X => ?_⟩
  · intro p hp
    apply hz p
    exact (mem_vanishing b).2 fun v hv => hv.1 p hp
  · let x := P.complexLeviCartanInclusion T X
    let d := LinearMap.mulRight ℂ x - LinearMap.mulLeft ℂ x
    have hd (v : B) : d v = v * x - x * v := rfl
    have hz0 : d (z : B) = 0 := by
      apply (b).equivFun.injective
      funext i
      let p := linearPolynomial b ((b).coord i ∘ₗ d)
      have hp : p ∈ vanishing b (P.complexLeviCartanCentralizer T : Set Bˣ) := by
        apply (mem_vanishing b).2
        intro v hv
        rw [eval_linearPolynomial]
        change (b).coord i (d (v : B)) = 0
        have hcomm : Commute (v : B) x := hv.2 X
        rw [hd, hcomm.eq, sub_self, map_zero]
      have he := hz p hp
      rw [eval_linearPolynomial] at he
      simpa only [Module.Basis.coord_apply, Module.Basis.equivFun_apply, map_zero,
        Pi.zero_apply, LinearMap.comp_apply] using he
    exact sub_eq_zero.mp (hd (z : B) ▸ hz0)

/-- The centralizer of a compact Cartan in the complex full Levi is connected. -/
theorem connectedSpace_complexLeviCartanCentralizer
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} (hT : (M₀).IsCompactCartan T) :
    ConnectedSpace (P.complexLeviCartanCentralizer T) :=
  connectedSpace_of_identityComponent_dense b _ (P.isClosed_complexLeviCartanCentralizer T)
    (P.locus_complexLeviCartanCentralizer T) (P.complexLeviCartanCentralizer_identityComponent_dense hT)

end ParabolicPair

end Langlands.RealReductive
