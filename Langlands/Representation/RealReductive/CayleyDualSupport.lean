import Langlands.Representation.RealReductive.CayleyComponentComparison

/-! # Counting transformed inductions by dual coroot evaluations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped Matrix TensorProduct
namespace Langlands.RealReductive
universe u v w i k l

/-- The evaluations distinguish the chosen points and every coroot is
negative at some chosen point. -/
def SupportsCorootFamily {I J D : Type*} [Fintype J]
    (S : Matrix J J ℤ) (a : I → J → ℤ) (p : D → fixedDualTorus S) : Prop :=
  Injective (fixedDualTorusCorootEvaluation S a ∘ p) ∧
    ∀ j, ∃ x, fixedDualTorusCorootEvaluation S a (p x) j = -1

namespace ParabolicPair
open private rootReflection_sq_of_normalizedNoncompactPlane
  from Langlands.Representation.RealReductive.ParabolicLeviReflectionProductCount
open private pairwise_commute_noncompactRootRotation_of_lie_eq_zero
  from Langlands.Representation.RealReductive.ParabolicLeviReflectionProductCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.connectedComponentNormal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
local notation "M₀" => P.zeroLevi.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne P.zeroLeviSubgroup
variable {I : Type k} [Fintype I] {D : Type l}
  {t : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra}
  {α : I → t →ₗ[ℝ] ℂ} {T : I → t} {U V : I → P.zeroLevi.identityComponent.lieAlgebra}
  {r : ℕ} {C : (Fin r → ℂˣ) →* (ℂ ⊗[ℝ] A)ˣ} {L : Matrix (Fin r) (Fin r) ℤ}
  {a : I → Fin r → ℤ} {p : D → fixedDualTorus L}
local notation "W₀" => (fun j => P.zeroLevi.identityComponent.rootReflection t (α j))
local notation "Eval₀" => fixedDualTorusCorootEvaluation L a

set_option maxHeartbeats 1200000 in
/-- In any common monomial chart the real classes are the fibres of the
subset sum of coroot classes. Supported coroots give nontrivial singletons. -/
theorem reflection_classes_of_dual_support (hR : R.IsConnectedRealPoints)
    (hc : (M₀).IsCompactCartan t)
    (hUV : ∀ j, (M₀).IsNoncompactCartanRootPlane (α j) (U j) (V j))
    (hT : ∀ j, (α j (T j)).im = 1)
    (hbr : ∀ j, ⁅U j, V j⁆ = (T j : (M₀).lieAlgebra))
    (hcomm : Pairwise fun j k => ⁅U j, U k⁆ = 0)
    (hchart : P.IsComplexLeviCartanMonomialChart t C L) (ha : ∀ j, L *ᵥ a j = -a j)
    (hcoroot : ∀ j (x : ℂˣ), (M₀).noncompactCorootCocharacter hc.1 (hUV j) (hT j) (hbr j) x =
      C (fun k => x ^ a j k)) (hp : SupportsCorootFamily L a p) :
    let hw := P.pairwise_commute_rootReflection_of_lie_eq_zero hUV hT hbr hcomm
    let E := Setoid.ker (torusCorootSubsetClass L a)
    P.IsReflectionProductRealizationSetoid W₀ hw E ∧
      Nat.card (Quotient E) = Nat.card (Eval₀).range ∧ ∀ j, ¬ E.r {j} ∅ := by
  classical
  intro hw E
  have hdes (s : Finset I) : P.IsRealizedZeroLeviCartanAction
      (s.noncommProd W₀ (hw.set_pairwise ↑s)) ↔ (∑ j ∈ s, a j) ∈ torusDifferenceLattice L := by
    obtain ⟨hC,hcent,hL,hconj⟩ := hchart
    let n (j : I) := (M₀).noncompactRootRotation (U j) Real.pi
    refine P.isRealizedZeroLeviCartanAction_prod_iff_mem_torusDifferenceLattice hR n W₀
      (fun j => ⟨(P.noncompactRootRotationInComplexLeviHull (U j) Real.pi).property,
        (M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection (hUV j) (hT j) (hbr j)⟩)
      (pairwise_commute_noncompactRootRotation_of_lie_eq_zero P Real.pi hcomm) hw ?_ C hC hcent
      L hL hconj a ha (fun j => ((M₀).normalizedNoncompactCartanRootPlane_cocycle_eq_coroot_neg_one
        hc.1 (hUV j) (hT j) (hbr j)).trans (hcoroot j (-1))) s
    intro j
    dsimp only [n, RealReductiveGroup.noncompactRootRotation]
    rw [(M₀).complexExp_conj_tmul, ← (M₀).complexExp_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, TensorProduct.neg_tmul]
  obtain ⟨he,hn⟩ := P.reflectionProduct_realizationClasses_card W₀ hw
    (fun j => rootReflection_sq_of_normalizedNoncompactPlane P (hUV j) (hT j) (hbr j)) L a ha hdes
  refine ⟨he,hn,fun j hj => ?_⟩
  obtain ⟨x,hx⟩ := hp.2 j
  have hreal := (he {j} ∅).mp hj
  simp only [Finset.noncommProd_empty, mul_one] at hreal
  apply (exists_fixed_dual_point_eval_eq_neg_one_iff L (a j) (ha j)).mp
    ⟨(p x).val,(mem_fixedDualTorus_iff L _).mp (p x).property,hx⟩
  simpa only [Finset.sum_singleton] using (hdes {j}).mp hreal

variable (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
  {ι : Type i} [Fintype ι]
  {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup)}
local notation "Q" => P.zeroLeviParabolic S hle
local notation "τ" => P.zeroLeviParabolicCoefficient S hle σ
local notation "ξ" => P.zeroLeviParabolicInnerParameter S hle ν

set_option maxHeartbeats 2000000 in
/-- Suppose the chosen dual points bound the ambient commutant and separate
all coroots from the identity. If the inner component sum reaches the dual
count, the chosen evaluations exhaust the image and give the exact length. -/
theorem hasFineInductionSum_of_dual_support (hR : R.IsConnectedRealPoints)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ β ∈ S.positiveRoots, 0 ≤ β (Submodule.inclusion hle P.regularElement))
    (hc : (M₀).IsCompactCartan t)
    (hUV : ∀ j, (M₀).IsNoncompactCartanRootPlane (α j) (U j) (V j))
    (hT : ∀ j, (α j (T j)).im = 1)
    (hbr : ∀ j, ⁅U j, V j⁆ = (T j : (M₀).lieAlgebra))
    (hcomm : Pairwise fun j k => ⁅U j, U k⁆ = 0)
    (hchart : P.IsComplexLeviCartanMonomialChart t C L) (ha : ∀ j, L *ᵥ a j = -a j)
    (hcoroot : ∀ j (x : ℂˣ), (M₀).noncompactCorootCocharacter hc.1 (hUV j) (hT j) (hbr j) x =
      C (fun k => x ^ a j k)) (hp : SupportsCorootFamily L a p)
    (hr : (((Q).normalizedInduction τ ξ).restrict H).IsOrthogonalSumOf δ)
    (hf : P.IsReflectionLimitFamily t W₀ δ)
    (hsize : (Nat.card (Eval₀).range - 1) * (H).index < Fintype.card ι ∨
      ∃ f : Finset I → ι, ∀ s r g, (δ (f s)).IsEquivalent ((δ (f r)).conjNormal g) →
        let hw := P.pairwise_commute_rootReflection_of_lie_eq_zero hUV hT hbr hcomm
        P.IsRealizedZeroLeviCartanAction
          (s.noncommProd W₀ (hw.set_pairwise ↑s) * r.noncommProd W₀ (hw.set_pairwise ↑r)))
    (hcount : Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ Nat.card D) :
    (∀ y : fixedDualTorus L, ∃ x, Eval₀ (p x) = Eval₀ y) ∧
    Module.finrank ℂ (S.normalizedInduction σ ν).commutant = Nat.card D ∧
    S.HasFineInductionSum σ ν (Nat.card D) := by
  classical
  let E := Setoid.ker (torusCorootSubsetClass L a)
  obtain ⟨he,hn,hgen⟩ := P.reflection_classes_of_dual_support hR hc hUV hT hbr hcomm hchart ha hcoroot hp
  have : Nonempty (Quotient E) := ⟨Quotient.mk E ∅⟩
  have : Finite (Eval₀).range := Nat.finite_of_card_ne_zero (hn.symm.trans_ne Nat.card_pos.ne')
  let e : D → (Eval₀).range := fun x => ⟨Eval₀ (p x), p x, rfl⟩
  have hinj : Injective e := fun _ _ h => hp.1 (congrArg Subtype.val h)
  have hle' := Nat.card_le_card_of_injective e hinj
  have hI := connectedRealPointsInnerType _ _ R hR
  have hsum := P.hasFineInductionSum_of_reflection_classes S hle σ ν hI hi hu hν hclosed
    he hgen hr hf (by
      rcases hsize with h | ⟨f,hs⟩
      · left
        rwa [hn]
      · exact Or.inr ⟨f,fun s r g hg => (he s r).mpr (hs s r g hg)⟩)
    (hcount.trans (hle'.trans hn.ge))
  have heq := le_antisymm hle' ((hsum.1.trans hn).ge.trans hcount)
  have hb := (Nat.bijective_iff_injective_and_card e).mpr ⟨hinj,heq⟩
  refine ⟨fun y => ?_,?_⟩
  · obtain ⟨x,hx⟩ := hb.2 ⟨Eval₀ y,y,rfl⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · rw [heq, ← hn]
    exact hsum

end ParabolicPair
end Langlands.RealReductive
