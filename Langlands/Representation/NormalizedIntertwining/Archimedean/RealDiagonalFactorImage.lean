import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalTensorAction

/-! # Factoring the diagonal center image through the two block tensors -/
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

section Linear
variable {V W E H V' W' X X' F : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup F] [Module ℂ F]
  (e : X ≃ₗ[ℂ] V ⊗[ℂ] W) (e' : X' ≃ₗ[ℂ] V' ⊗[ℂ] W')
  (i : V' →ₗ[ℂ] V ⊗[ℂ] E) (j : W' →ₗ[ℂ] W ⊗[ℂ] H) (k : E ⊗[ℂ] H →ₗ[ℂ] F)

/-- Collect the two block coefficients in the ambient module. -/
def realDiagonalAttach (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    (V ⊗[ℂ] E) ⊗[ℂ] (W ⊗[ℂ] H) →ₗ[ℂ] (V ⊗[ℂ] W) ⊗[ℂ] F :=
  (TensorProduct.map LinearMap.id k).comp
    (TensorProduct.tensorTensorTensorComm ℂ V E W H).toLinearMap

private theorem separated_range (y : (V ⊗[ℂ] W) ⊗[ℂ] F) :
    y ∈ (LinearMap.range (realLeviTensorInjection e e' i j k)).map
        (TensorProduct.congr e (LinearEquiv.refl ℂ F)).toLinearMap ↔
    y ∈ LinearMap.range ((realDiagonalAttach k V W).comp (TensorProduct.map i j)) := by
  rw [← LinearMap.range_comp]
  have he : (TensorProduct.congr e (LinearEquiv.refl ℂ F)).toLinearMap.comp
      (TensorProduct.map e.symm.toLinearMap k) = TensorProduct.map LinearMap.id k := by
    apply TensorProduct.ext'
    intro x u
    simp
  have hf : (TensorProduct.congr e (LinearEquiv.refl ℂ F)).toLinearMap.comp
      (realLeviTensorInjection e e' i j k) =
        ((realDiagonalAttach k V W).comp (TensorProduct.map i j)).comp e'.toLinearMap := by
    ext x
    exact DFunLike.congr_fun he ((TensorProduct.tensorTensorTensorComm ℂ V E W H)
      (TensorProduct.map i j (e' x)))
  rw [hf,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e'.surjective)]

private theorem attach_range (r : V ⊗[ℂ] E →ₗ[ℂ] V') (t : W ⊗[ℂ] H →ₗ[ℂ] W')
    (Z : Module.End ℂ ((V ⊗[ℂ] W) ⊗[ℂ] F))
    (hz : ∀ a b, Z (realDiagonalAttach k V W (a ⊗ₜ[ℂ] b)) =
      realDiagonalAttach k V W (i (r a) ⊗ₜ[ℂ] j (t b))) (y : (V ⊗[ℂ] W) ⊗[ℂ] F)
    (hy : y ∈ LinearMap.range (realDiagonalAttach k V W)) :
    Z y ∈ LinearMap.range ((realDiagonalAttach k V W).comp (TensorProduct.map i j)) := by
  obtain ⟨x,rfl⟩ := hy
  refine ⟨TensorProduct.map r t x,?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.map_tmul,LinearMap.comp_apply,TensorProduct.map_tmul,hz]
  | add a b ha hb => simp only [map_add,ha,hb]
end Linear

variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p q : Fin B.length) (u : TranslationFrame N) (d m : ℕ)
  (E : ModuleRep.{0,0,0} (glReal (B.size p)).harishChandraPair)
  (H : ModuleRep.{0,0,0} (glReal (B.size q)).harishChandraPair)
  (l : List ℂ)
local notation "F" => u.pair d m
local notation "G" => realDiagonalTensorAction π s F p q
local instance diagGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] (F).Space) :=
  tensorGroup π F p q

/-- Two projected central actions suffice. First separate the finite coefficients,
then apply block projections on the separated tensor. -/
def RealDiagonalFactorImageStatement : Prop :=
  p ≠ q → (∀ a, a = p ∨ a = q) →
  ∀ (σ : Equiv.Perm (Fin N)) (hσ : Function.Involutive σ) (lam : Fin N → ℂ),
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
      let χ := realPairedNormalizedCharacter σ hσ lam
      (∃ z : (glReal N).envelopingCenter, χ z = 1 ∧ ∀ x, lift ℂ G (realInducedCenterProjection B z).val x ∈ LinearMap.range c) →
      (∃ (z : (glReal N).envelopingCenter) (r : ↥(π p).KFinite ⊗[ℂ] E.Space →ₗ[ℂ] (J p).KFinite) (t : ↥(π q).KFinite ⊗[ℂ] H.Space →ₗ[ℂ] (J q).KFinite),
        χ z = 1 ∧ ∀ a b, lift ℂ G (realInducedCenterProjection B z).val (c (a ⊗ₜ[ℂ] b)) =
          c (i (r a) ⊗ₜ[ℂ] j (t b))) → RealExteriorDiagonalImage π J s d m l

theorem realDiagonalFactorImage : RealDiagonalFactorImageStatement π J s p q u d m E H l := by
  rintro hne hall σ hσ lam hl i j k hi hj hk hd hiK hjK hkK c χ ⟨z,hz,h₁⟩ ⟨w,r,t,hw,h₂⟩
  let e := realLeviPairEquiv π hne hall
  let e' := realLeviPairEquiv J hne hall
  let f := realLeviTensorInjection e e' i j k
  let g := realDiagonalTensorEquiv π F p q hne hall
  refine ⟨u,σ,hσ,lam,hl,_,tensorGroup π F p q,_,G,g.toLinearMap,f,g.injective,
    realDiagonalTensorAction_spec π s F p q hne hall,
    realLeviTensorInjection_injective e e' i j k hi hj hk,
    realLeviTensorInjection_degree e e' i j k _ hd,?_,w*z,?_,?_⟩
  · intro a y
    exact realLeviTensorInjection_compact e e' i j k _ _ _ _ _ _ _ _ _
      ((realLeviPairEquiv_actions π hne hall).1 a) ((realLeviPairEquiv_actions J hne hall).1 a)
      (hiK (realCompactBlock a p)) (hjK (realCompactBlock a q)) (hkK a) y
  · change χ (w*z) = 1
    rw [map_mul,hw,hz,one_mul]
  · intro y
    apply (separated_range e e' i j k _).mpr
    rw [map_mul, Subalgebra.coe_mul, map_mul, Module.End.mul_apply]
    exact attach_range i j k r t _ h₂ _ (h₁ _)

#check RealDiagonalFactorImageStatement
end Langlands.NormalizedIntertwining.Archimedean
