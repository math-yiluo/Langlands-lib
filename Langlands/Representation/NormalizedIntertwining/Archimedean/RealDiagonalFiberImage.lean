import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalFactorImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCenterFiber

/-! # Testing the diagonal image at Levi parameters -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

open private separated_range from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalFactorImage

variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p q : Fin B.length) (u : TranslationFrame N) (d m : ℕ)
  (E : ModuleRep.{0,0,0} (glReal (B.size p)).harishChandraPair)
  (H : ModuleRep.{0,0,0} (glReal (B.size q)).harishChandraPair)
  (l : List ℂ)
local notation "F" => u.pair d m
local notation "G" => realDiagonalTensorAction π s F p q
local instance fiberGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] (F).Space) :=
  tensorGroup π F p q

local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))

/-- Test the full tensor and the separated tensor locally at each Levi parameter. -/
def RealDiagonalFiberImageStatement : Prop :=
  p ≠ q → (∀ a, a = p ∨ a = q) →
  ∀ (lam : Fin N → ℂ),
    l.Perm (List.ofFn lam) →
    ∀ (i : (J p).KFinite →ₗ[ℂ] (↥(π p).KFinite ⊗[ℂ] E.Space)) (j : (J q).KFinite →ₗ[ℂ] (↥(π q).KFinite ⊗[ℂ] H.Space))
      (k : E.Space ⊗[ℂ] H.Space →ₗ[ℂ] (F).Space),
      Function.Injective i → Function.Injective j → Function.Injective k →
      (∀ y, (F).lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) →
      (∀ (a : unitaryCompact ℝ (B.size p)) v, i ((J p).gkRep (unitaryCompactMatrix ℝ _ a) v) =
        TensorProduct.map ((π p).gkRep (unitaryCompactMatrix ℝ _ a)) (E.groupAction (realCompactMap _ a)) (i v)) →
      (∀ (a : unitaryCompact ℝ (B.size q)) v, j ((J q).gkRep (unitaryCompactMatrix ℝ _ a) v) =
        TensorProduct.map ((π q).gkRep (unitaryCompactMatrix ℝ _ a)) (H.groupAction (realCompactMap _ a)) (j v)) →
      (∀ (a : leviCompact ℝ B) y, k (TensorProduct.map
        (E.groupAction (realCompactMap _ (realCompactBlock a p)))
        (H.groupAction (realCompactMap _ (realCompactBlock a q))) y) =
          (F).groupAction (realCompactLeviMap B a) (k y)) →
      let c := realDiagonalAttach k (π p).KFinite (π q).KFinite
      (∀ μ : ∀ a, Fin (M a) → ℂ, (∑ a, realDiagonalBlockSupport B μ a) = (l : Multiset ℂ) →
        ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧
          ∀ x, lift ℂ G y.val x ∈ LinearMap.range c) →
      (∀ μ : ∀ a, Fin (M a) → ℂ, (∑ a, realDiagonalBlockSupport B μ a) = (l : Multiset ℂ) →
        ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧
          ∀ x, lift ℂ G y.val (c x) ∈ LinearMap.range (c.comp (TensorProduct.map i j))) →
      RealExteriorDiagonalImage π J s d m l

theorem realDiagonalFiberImage : RealDiagonalFiberImageStatement π J s p q u d m E H l := by
  rintro hne hall lam hl i j k hi hj hk hd hiK hjK hkK c h₁ h₂
  let σ := Equiv.refl (Fin N)
  have hσ : Function.Involutive σ := fun _ => rfl
  let χ := realPairedNormalizedCharacter σ hσ lam
  let A := (lift ℂ G).comp (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))).val
  let T := LinearMap.range (c.comp (TensorProduct.map i j))
  have hz' : ∃ z, χ z = 1 ∧ ∀ x ∈ (⊤ : Submodule ℂ _), A (realInducedCenterProjection B z) x ∈ T := by
    apply realDiagonalCenterSeparation_image B χ A ⊤ T (fun _ _ _ => Submodule.mem_top)
    intro μ hμ
    have h : (∑ a, realDiagonalBlockSupport B μ a) = (l : Multiset ℂ) :=
      ((realDiagonalCenterFiber B σ hσ μ lam).mp hμ).trans (Multiset.coe_eq_coe.mpr hl.symm)
    obtain ⟨y,hy,hy'⟩ := h₁ μ h
    obtain ⟨w,hw,hw'⟩ := h₂ μ h
    refine ⟨w*y,by rw [map_mul]; exact mul_ne_zero hw hy,?_⟩
    intro x _
    obtain ⟨v,hv⟩ := hy' x
    rw [map_mul,Module.End.mul_apply]
    change lift ℂ G w.val (lift ℂ G y.val x) ∈ T
    rw [← hv]
    exact hw' v
  obtain ⟨z,hz,hzT⟩ := hz'
  let e := realLeviPairEquiv π hne hall
  let e' := realLeviPairEquiv J hne hall
  let f := realLeviTensorInjection e e' i j k
  let g := realDiagonalTensorEquiv π F p q hne hall
  refine ⟨u,σ,hσ,lam,hl,_,tensorGroup π F p q,_,G,g.toLinearMap,f,g.injective,
    realDiagonalTensorAction_spec π s F p q hne hall,
    realLeviTensorInjection_injective e e' i j k hi hj hk,
    realLeviTensorInjection_degree e e' i j k _ hd,?_,z,hz,?_⟩
  · intro a y
    exact realLeviTensorInjection_compact e e' i j k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hne hall).1 a) ((realLeviPairEquiv_actions J hne hall).1 a)
      (hiK (realCompactBlock a p)) (hjK (realCompactBlock a q)) (hkK a) y
  · intro y
    apply (separated_range e e' i j k _).mpr
    exact hzT (g y) Submodule.mem_top

#check RealDiagonalFiberImageStatement
end Langlands.NormalizedIntertwining.Archimedean
