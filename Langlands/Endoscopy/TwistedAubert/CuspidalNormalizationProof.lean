import Langlands.Endoscopy.TwistedAubert.CuspidalNormalization
import Langlands.Endoscopy.TwistedAubert.ProductWhittaker
import Langlands.Representation.Tensor.ProductFunctionals
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof

/-! # Reversing matched supercuspidal factors with their Whittaker functionals -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear HarmonicAnalysis Whittaker RankinSelberg FiniteTensor
universe u v w

namespace CuspidalWord

attribute [local instance] GenericIntertwining.BlockModels.fieldTopology
  GenericIntertwining.BlockModels.fieldValuativeRel GenericIntertwining.BlockModels.fieldLocal
  GenericIntertwining.BlockModels.fieldTopologicalRing

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K]
  [Algebra K E.Carrier] (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1)
  (ψ : UnitaryAdditiveCharacter E.Carrier) (hψ : ∀ x, ψ (σ x) = ψ x)

private theorem choose_functional {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {N : Subgroup G} {χ : N →* ℂˣ}
    (line : Nonempty (functionals N χ π ≃ₗ[ℂ] ℂ)) :
    ∃ ℓ : Module.Dual ℂ V, ℓ ≠ 0 ∧ ℓ ∈ functionals N χ π ∧
      ∀ f ∈ functionals N χ π, ∃ c : ℂ, f = c • ℓ := by
  obtain ⟨e⟩ := line
  let L := e.symm 1
  have hL : e L = 1 := e.apply_symm_apply 1
  refine ⟨L.val, ?_, L.property, fun f hf => ?_⟩
  · intro h
    have hz : L = 0 := Subtype.ext h
    rw [hz, map_zero] at hL
    exact zero_ne_one hL
  · let a : functionals N χ π := ⟨f,hf⟩
    have he : a = e a • L := by
      apply e.injective
      rw [map_smul, hL, smul_eq_mul, mul_one]
    exact ⟨e a, congrArg Subtype.val he⟩

private theorem factor_functional {r : ℕ} (hr : 0 < r)
    (U : SupercuspidalRep.{u,v} (F := E.Carrier) (n := r)) :
    let L := functionals (upperUnipotent r E.Carrier) (entrywiseCharacter ψ.complex r)
      U.obj.representation
    ∃ ℓ : Module.Dual ℂ U.obj, ℓ ≠ 0 ∧ ℓ ∈ L ∧ ∀ f ∈ L, ∃ c : ℂ, f = c • ℓ := by
  apply choose_functional
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [entrywiseCharacter_eq_standardCharacter ψ t]
  exact (isOfWhittakerType_of_supercuspidalKirillov (ψ := ψ) supercuspidalKirillov
    U.property.2 U.property.1).2.2

include hψ in
private theorem normalized_factor {a b : ℕ}
    (U : SupercuspidalRep.{u,v} (F := E.Carrier) (n := a))
    (V : SupercuspidalRep.{u,v} (F := E.Carrier) (n := b)) (h : a = b)
    (he : let Y : SupercuspidalRep.{u,v} (F := E.Carrier) (n := b) := h ▸ U
      Nonempty (Y.obj.representation.Equiv
        (V.obj.representation.comp (glTwist σ b hσ).toMonoidHom)))
    (L : Module.Dual ℂ U.obj) (M : Module.Dual ℂ V.obj) (hm : M ≠ 0)
    (hM : M ∈ functionals (upperUnipotent b E.Carrier) (entrywiseCharacter ψ.complex b)
      V.obj.representation)
    (hL : ∀ f ∈ functionals (upperUnipotent a E.Carrier) (entrywiseCharacter ψ.complex a)
      U.obj.representation, ∃ c : ℂ, f = c • L) :
    ∃ e : U.obj ≃ₗ[ℂ] V.obj, (∀ x, M (e x) = L x) ∧
      ∀ (g : GeneralLinear a E.Carrier) (g' : GeneralLinear b E.Carrier),
        HEq (glTwist σ a hσ g) g' → ∀ x, e (U.obj.representation g x) =
          V.obj.representation g' (e x) := by
  subst b
  obtain ⟨e⟩ := he
  have hi (g : GeneralLinear a E.Carrier) (x : U.obj) :
      e (U.obj.representation g x) = V.obj.representation (glTwist σ a hσ g) (e x) :=
    LinearMap.congr_fun (e.isIntertwining' g) x
  have hp : M.comp e.toLinearMap ∈ functionals (upperUnipotent a E.Carrier)
      (entrywiseCharacter ψ.complex a) U.obj.representation := by
    intro g x
    change M (e (U.obj.representation g.val x)) = _
    rw [hi]
    have h := hM (upperTwist σ hσ a g) (e x)
    rw [entrywiseCharacter_upperTwist σ hσ ψ.complex (fun y => congrArg Subtype.val (hψ y))] at h
    exact h
  obtain ⟨c,hc⟩ := hL _ hp
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    apply hm
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.toLinearEquiv.surjective x
    exact LinearMap.congr_fun hc y
  refine ⟨e.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _ c⁻¹ (inv_ne_zero hn)), ?_, ?_⟩
  · intro x
    have hx : M (e x) = c • L x := LinearMap.congr_fun hc x
    change M (c⁻¹ • e x) = _
    rw [map_smul, hx, inv_smul_smul₀ hn]
  · intro g g' hg x
    obtain rfl := eq_of_heq hg
    change c⁻¹ • e (U.obj.representation g x) = V.obj.representation _ (c⁻¹ • e x)
    rw [hi, map_smul]

variable {n k : ℕ} (W : CuspidalWord.{u,v} E.canonicalTopologicalData n k)

private theorem component {B C : BlockShape n} (h : B = C)
    (m : B.Levi E.Carrier) (m' : C.Levi E.Carrier)
    (he : B.leviEmbedding E.Carrier m = C.leviEmbedding E.Carrier m')
    (i : Fin B.length) (j : Fin C.length) (hij : i.val = j.val) : HEq (m i) (m' j) := by
  subst C
  obtain rfl := B.leviEmbedding_injective E.Carrier he
  obtain rfl := Fin.ext hij
  rfl

private theorem reverse_shape (hr : ∀ i j, (W.label i).rank = (W.label j).rank) :
    W.shape.reverse = W.shape :=
  BlockShape.ext_of_size (B₁ := W.shape.reverse) (B₂ := W.shape) rfl (fun i => hr i.rev i)

private theorem twist_component (hr : ∀ i j, (W.label i).rank = (W.label j).rank)
    (m m' : W.shape.Levi E.Carrier)
    (he : glTwist σ n hσ (W.shape.leviEmbedding E.Carrier m) = W.shape.leviEmbedding E.Carrier m')
    (i : Fin k) : HEq (glTwist σ (W.label i.rev).rank hσ (m i.rev)) (m' i) := by
  rw [TwistedGL.glTwist_leviEmbedding_field] at he
  exact component (W.reverse_shape hr) _ _ he i i rfl

private theorem tensor_action (m : W.shape.Levi E.Carrier) (x : ∀ i, W.blocks i) :
    W.tensor.representation m (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun i => (W.blocks i).representation (m i) (x i)) :=
  external_tprod (fun i => (W.blocks i).representation) m x

private theorem tensor_reversal (x : ∀ i, W.blocks i) :
    W.reverseTensor (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun i : Fin k => x i.rev) :=
  reindexEquiv_tprod Fin.revPerm (fun i => (W.blocks i).representation) x

private theorem tensor_ext {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {f g : W.tensor →ₗ[ℂ] Z}
    (h : ∀ x : ∀ i, W.blocks i, f (PiTensorProduct.tprod ℂ x) = g (PiTensorProduct.tprod ℂ x)) :
    f = g := by
  apply PiTensorProduct.ext
  exact MultilinearMap.ext h

variable (L : ∀ i, Module.Dual ℂ (W.blocks i))

private theorem product_ne (hL : ∀ i, L i ≠ 0) : productFunctional L ≠ 0 := by
  have hx (i) : ∃ x, L i x ≠ 0 := by
    by_contra! h
    exact hL i (LinearMap.ext h)
  choose x hx using hx
  intro he
  have hz := LinearMap.congr_fun he (PiTensorProduct.tprod ℂ x)
  rw [productFunctional_tprod] at hz
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hx i) hz

private theorem product_mem
    (hL : ∀ i, L i ∈ functionals (upperUnipotent (W.shape.size i) E.Carrier)
      (entrywiseCharacter ψ.complex (W.shape.size i)) (W.blocks i).representation) :
    productFunctional L ∈ functionals (leviUpperUnipotent W.shape)
      (leviWhittakerCharacter W.shape ψ.complex) W.tensor.representation := by
  intro g z
  have he : (productFunctional L).comp (W.tensor.representation g) =
      (leviWhittakerCharacter W.shape ψ.complex g : ℂ) • productFunctional L := by
    apply W.tensor_ext
    intro x
    change productFunctional L (W.tensor.representation g.val (PiTensorProduct.tprod ℂ x)) =
      (leviWhittakerCharacter W.shape ψ.complex g : ℂ) * productFunctional L (PiTensorProduct.tprod ℂ x)
    refine (congrArg (productFunctional L) (W.tensor_action g.val x)).trans ?_
    rw [productFunctional_tprod, productFunctional_tprod, leviWhittakerCharacter_apply,
      Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hL i (leviUpperUnipotentCoordinate W.shape i g) (x i)
  exact LinearMap.congr_fun he z

private theorem product_rev (z : W.tensor) :
    productFunctional (fun i : Fin k => L i.rev) (W.reverseTensor z) = productFunctional L z := by
  have he : (productFunctional (fun i : Fin k => L i.rev)).comp W.reverseTensor.toLinearMap =
      productFunctional L := by
    apply W.tensor_ext
    intro x
    erw [LinearMap.comp_apply, LinearEquiv.coe_coe, W.tensor_reversal,
      productFunctional_tprod, productFunctional_tprod]
    exact Equiv.prod_comp Fin.revPerm (fun i => L i (x i))
  exact LinearMap.congr_fun he z

set_option maxHeartbeats 1200000 in
private theorem build_tensor (hr : ∀ i j, (W.label i).rank = (W.label j).rank)
    (e : ∀ i : Fin k, W.blocks i.rev ≃ₗ[ℂ] W.blocks i)
    (he : ∀ i x, L i (e i x) = L i.rev x)
    (hi : ∀ i (g : GeneralLinear (W.label i.rev).rank E.Carrier)
      (g' : GeneralLinear (W.label i).rank E.Carrier),
      HEq (glTwist σ (W.label i.rev).rank hσ g) g' → ∀ x,
      e i ((W.blocks i.rev).representation g x) = (W.blocks i).representation g' (e i x)) :
    ∃ A : W.tensor ≃ₗ[ℂ] W.tensor,
      (∀ m m' : W.shape.Levi E.Carrier,
        glTwist σ n hσ (W.shape.leviEmbedding E.Carrier m) = W.shape.leviEmbedding E.Carrier m' →
        ∀ v, A (W.tensor.representation m v) = W.tensor.representation m' (A v)) ∧
      ∀ z, productFunctional L (A z) = productFunctional L z := by
  let A : W.tensor ≃ₗ[ℂ] W.tensor := W.reverseTensor.trans (PiTensorProduct.congr e)
  have ha (x : ∀ i, W.blocks i) : A (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun i => e i (x i.rev)) := by
    refine (congrArg (PiTensorProduct.congr e) (W.tensor_reversal x)).trans ?_
    exact PiTensorProduct.congr_tprod _ _
  refine ⟨A, fun m m' hm z => ?_, fun z => ?_⟩
  · have h : A.toLinearMap.comp (W.tensor.representation m) =
        (W.tensor.representation m').comp A.toLinearMap := by
      apply W.tensor_ext
      intro x
      let u := fun i => (W.blocks i).representation (m i) (x i)
      let v := fun i : Fin k => e i (x i.rev)
      refine ((congrArg A (W.tensor_action m x)).trans (ha u)).trans ?_
      refine Eq.trans ?_ (((congrArg (W.tensor.representation m') (ha x)).trans
        (W.tensor_action m' v)).symm)
      exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i =>
        hi i _ _ (W.twist_component σ hσ hr m m' hm i) (x i.rev))
    exact LinearMap.congr_fun h z
  · have h : (productFunctional L).comp A.toLinearMap = productFunctional L := by
      apply W.tensor_ext
      intro x
      refine (congrArg (productFunctional L) (ha x)).trans ?_
      refine (productFunctional_tprod L (fun i => e i (x i.rev))).trans ?_
      refine Eq.trans ?_ (productFunctional_tprod L x).symm
      refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm (fun i => L i (x i)))
      exact Finset.prod_congr rfl fun i _ => he i (x i.rev)
    exact LinearMap.congr_fun h z

set_option maxHeartbeats 1200000 in
include hψ in
private theorem fixes_product (hn : 0 < n)
    (hr : ∀ i j, (W.label i).rank = (W.label j).rank) (hne : ∀ i, L i ≠ 0)
    (hm : ∀ i, L i ∈ functionals (upperUnipotent (W.shape.size i) E.Carrier)
      (entrywiseCharacter ψ.complex (W.shape.size i)) (W.blocks i).representation)
    (S : W.induced ≃ₗ[ℂ] W.induced)
    (hs : ∀ g x, S (W.induced.representation g x) = W.induced.representation (glTwist σ n hσ g) (S x))
    (he : ∀ f, productFunctional L (W.ev (S f)) = productFunctional L (W.ev f)) :
    ∀ ℓ : functionals (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n)
      W.induced.representation, ∀ v, ℓ.val (S v) = ℓ.val v := by
  exact ProductWhittaker.fixes E W.shape W.blocks ψ σ hσ (W.reverse_shape hr) hψ
    (productFunctional L) (W.product_mem ψ L hm) (W.product_ne L hne)
    (ProductWhittaker.supercuspidal_line E W.shape ψ hn (fun i => (W.label i).representative))
    S.toLinearMap hs he

end CuspidalWord

open CuspidalWord

set_option maxHeartbeats 1600000 in
/-- The same normalized tensor acts on the inducing spaces in both orders. -/
theorem cuspidalNormalization : CuspidalNormalizationStatement.{u,v,w} := by
  intro p _ E K _ _ σ hσ n k hn W hr hp ψ hψ
  choose L hne hm hspan using fun i : Fin k =>
    factor_functional ψ (W.label i).rank_pos (W.label i).representative
  choose d hd using hp
  choose e he hi using fun i : Fin k => normalized_factor σ hσ ψ hψ
    (W.label i.rev).representative (W.label i).representative (d i) (hd i)
    (L i.rev) (L i) (hne i) (hm i) (hspan i.rev)
  obtain ⟨A,hA,hω⟩ := W.build_tensor σ hσ L hr e he hi
  refine ⟨A,hA,fun S hs heval => ?_,fun T ht heval => ?_⟩
  · apply W.fixes_product σ hσ ψ hψ L hn hr hne hm S hs
    intro f
    exact (congrArg (productFunctional L) (heval f)).trans (hω (W.ev f))
  · let M := fun i : Fin k => L i.rev
    apply W.reverse.fixes_product σ hσ ψ hψ M hn (fun i j => hr i.rev j.rev)
      (fun i => hne i.rev) (fun i => hm i.rev) T ht
    intro f
    let z := W.reverse.ev f
    let y := W.reverseTensor.symm z
    refine (congrArg (productFunctional M) (heval f)).trans ?_
    refine (W.product_rev L (A y)).trans ((hω y).trans ?_)
    exact (W.product_rev L y).symm.trans
      (congrArg (productFunctional M) (W.reverseTensor.apply_symm_apply z))

end Langlands.Endoscopy.TwistedAubert
