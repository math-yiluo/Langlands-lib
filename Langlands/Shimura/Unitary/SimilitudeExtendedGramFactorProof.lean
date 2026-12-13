import Langlands.Shimura.Unitary.SimilitudeExtendedGramFactor
import Langlands.Algebra.CentralSimple.UnitaryRegularNonsplit
import Langlands.Global.SimilitudeAdelicNormMultiplierHasse

/-! # Gram descent after extension of the ground field -/

noncomputable section

open Langlands.Global Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.GroupScheme.SU3Root
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B : Type} [Field k] [Field L] [Algebra k L] [Ring B] [Algebra k B]
    (s : AlgebraInvolution k B)

section Tower

variable {S T : Type} [CommRing S] [Algebra k S] [Algebra L S] [IsScalarTower k L S]
  [CommRing T] [Algebra L T] [Algebra k T] [IsScalarTower k L T] (f : S →ₐ[L] T)

local notation "ExtB" => L ⊗[k] B
local notation "j" => (IsScalarTower.toAlgHom k L S)

private def gramTower : S ⊗[k] B →ₐ[k] T ⊗[L] (ExtB) := by
  exact Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : T →ₐ[L] T ⊗[L] (ExtB)).restrictScalars k).comp (f.restrictScalars k))
    (((Algebra.TensorProduct.includeRight : (ExtB) →ₐ[L] T ⊗[L] (ExtB)).restrictScalars k).comp Algebra.TensorProduct.includeRight)
    (fun a b => by
      change Commute (f a ⊗ₜ[L] (1 : ExtB)) ((1 : T) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] b))
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul])

private theorem gramTower_tmul (a : S) (b : B) :
    gramTower f (a ⊗ₜ[k] b) = f a ⊗ₜ[L] ((1 : L) ⊗ₜ[k] b) := by
  simp [gramTower, Algebra.TensorProduct.tmul_mul_tmul]

private theorem gramTower_involution (x : S ⊗[k] B) :
    gramTower f (s.baseChange S x) = (s.baseChange L).baseChange T (gramTower f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp only [baseChange_tmul, gramTower_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem gramTower_extend (x : ExtB) :
    gramTower f (changeCoefficients j x) = (1 : T) ⊗ₜ[L] x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [changeCoefficients_tmul, gramTower_tmul, IsScalarTower.coe_toAlgHom', f.commutes]
    rw [show algebraMap L T a = a • (1 : T) by rw [Algebra.smul_def, mul_one]]
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]

private theorem gramTower_factor (f : S →ₐ[L] T) (y : (ExtB)ˣ) (w : (S ⊗[k] B)ˣ) (c : Sˣ)
    (he : Units.map (changeCoefficients (A := B) j).toMonoidHom y =
      (s.baseChange S).leftGram w * scalarUnits c) :
    ∃ (x : (T ⊗[L] (ExtB))ˣ) (a : Tˣ),
      Units.map (Algebra.TensorProduct.includeRight : (ExtB) →ₐ[L] T ⊗[L] (ExtB)).toMonoidHom y =
        ((s.baseChange L).baseChange T).leftGram x * scalarUnits a := by
  refine ⟨Units.map (gramTower (k := k) (B := B) f).toMonoidHom w, Units.map f.toMonoidHom c, ?_⟩
  apply Units.ext
  have h := congrArg Units.val he
  change changeCoefficients j y.val =
    w.val * s.baseChange S w.val * algebraMap S (S ⊗[k] B) c.val at h
  change (1 : T) ⊗ₜ[L] y.val = gramTower f w.val *
    (s.baseChange L).baseChange T (gramTower f w.val) * algebraMap T (T ⊗[L] (ExtB)) (f c.val)
  rw [← gramTower_extend f y.val, h, _root_.map_mul, _root_.map_mul, gramTower_involution]
  change _ * gramTower f (c.val ⊗ₜ[k] (1 : B)) = _
  rw [gramTower_tmul]
  rfl

end Tower

variable [NumberField k] [NumberField L]

local notation "ExtB" => L ⊗[k] B
local notation "S" => L ⊗[k] Adeles k
local notation "j" => (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Adeles k)

set_option maxHeartbeats 600000 in
private theorem factor_over_center (E : Type) [Field E] [Algebra L E]
    [Algebra.IsQuadraticExtension L E] [Algebra E (L ⊗[k] B)] [IsScalarTower L E (L ⊗[k] B)]
    [FiniteDimensional E (L ⊗[k] B)] [Algebra.IsCentral E (L ⊗[k] B)] [IsSimpleRing (L ⊗[k] B)]
    (hs : ∀ a : E, s.baseChange L (algebraMap E (ExtB) a) =
      algebraMap E (ExtB) (conjugation L E a))
    (y : (ExtB)ˣ) (hy : s.baseChange L (y : ExtB) = y)
    (w : ((S) ⊗[k] B)ˣ) (c : (S)ˣ)
    (he : Units.map (changeCoefficients (A := B) j).toMonoidHom y =
      (s.baseChange (S)).leftGram w * scalarUnits c) :
    ∃ (x : (ExtB)ˣ) (a : Lˣ), y = (s.baseChange L).leftGram x * scalarUnits a := by
  apply SchemeModel.exists_similitudeGramFactor (s.baseChange L) hs y hy
  intro v
  let : Algebra k (placeCompletion L v) :=
    ((algebraMap L (placeCompletion L v)).comp (algebraMap k L)).toAlgebra
  let : IsScalarTower k L (placeCompletion L v) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact gramTower_factor s (numberFieldAdeleTensorAtPlace k L v) y w c he

variable [Field M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Algebra M B] [IsScalarTower k M B] [FiniteDimensional M B]
  [Algebra.IsCentral M B] [IsSimpleRing B]

local notation "E" => M ⊗[k] L

private abbrev extendedCenter : Algebra (E) (ExtB) :=
  ((centerMap k M B L).toRingHom.comp (Algebra.TensorProduct.comm k M L).toRingHom).toAlgebra'
    (fun a b => centerMap_commute k M B L (Algebra.TensorProduct.comm k M L a) b)

set_option maxHeartbeats 600000 in
omit [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B] in
private theorem conjugate_center (hs : ∀ a : M, s (algebraMap M B a) =
      algebraMap M B (conjugation k M a)) (hf : IsField (E)) :
    let : Field (E) := hf.toField
    let : Algebra L (E) := Algebra.TensorProduct.rightAlgebra
    let : Algebra (E) (ExtB) := extendedCenter
    let : Algebra.IsQuadraticExtension L (E) :=
      ⟨by rw [← (Algebra.TensorProduct.commRight k L M).toLinearEquiv.finrank_eq,
        Module.finrank_baseChange, Algebra.IsQuadraticExtension.finrank_eq_two k M]⟩
    ∀ a : E, s.baseChange L (algebraMap (E) (ExtB) a) =
      algebraMap (E) (ExtB) (conjugation L (E) a) := by
  intro _ _ _ _
  let σ : (E) ≃ₐ[L] (E) := (Algebra.TensorProduct.commRight k L M).symm.trans
    ((tensorConjugation k M L).trans (Algebra.TensorProduct.commRight k L M))
  have hσ (m : M) (l : L) : σ (m ⊗ₜ[k] l) = conjugation k M m ⊗ₜ[k] l := rfl
  have hne : σ ≠ 1 := by
    intro H
    apply conjugation_ne_one k M
    apply AlgEquiv.ext
    intro m
    apply (Algebra.TensorProduct.includeLeft : M →ₐ[k] (E)).toRingHom.injective
    exact (hσ m 1).symm.trans (by rw [H]; rfl)
  intro a
  rw [← conjugation_unique L (E) σ hne]
  induction a using TensorProduct.inductionOn with
  | tmul m l =>
    rw [hσ]
    change s.baseChange L (l ⊗ₜ[k] algebraMap M B m) = l ⊗ₜ[k] algebraMap M B (conjugation k M m)
    rw [baseChange_tmul, hs]
  | add a b ha hb => rw [_root_.map_add, map_add, ha, hb, _root_.map_add, _root_.map_add]

set_option maxHeartbeats 1200000 in
theorem extendedGramFactor : ExtendedGramFactor := by
  intro k M L B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s hs hf y hy
  rintro ⟨w, a, he⟩
  have hf' : IsField (M ⊗[k] L) :=
    MulEquiv.isField hf (Algebra.TensorProduct.comm k M L).toMulEquiv
  let : Field (M ⊗[k] L) := hf'.toField
  let : Algebra L (M ⊗[k] L) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (M ⊗[k] L) (L ⊗[k] B) := extendedCenter
  have : Algebra.IsQuadraticExtension L (M ⊗[k] L) :=
    ⟨by rw [← (Algebra.TensorProduct.commRight k L M).toLinearEquiv.finrank_eq,
      Module.finrank_baseChange, Algebra.IsQuadraticExtension.finrank_eq_two k M]⟩
  have : IsScalarTower L (M ⊗[k] L) (L ⊗[k] B) :=
    IsScalarTower.of_algebraMap_eq fun l => by
      change l ⊗ₜ[k] (1 : B) = l ⊗ₜ[k] algebraMap M B 1
      rw [_root_.map_one]
  let e : (L ⊗[k] B) ≃ₐ[M ⊗[k] L] (M ⊗[k] L) ⊗[M] B :=
    { (tensorEquiv k M B L).toRingEquiv with
      commutes' := fun a => (algebraMap_eq_tensorEquiv_centerMap (B := B) L a).symm }
  have : IsSimpleRing (L ⊗[k] B) :=
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv (isSimpleRing_baseChange M B (M ⊗[k] L))
  have : Algebra.IsCentral (M ⊗[k] L) ((M ⊗[k] L) ⊗[M] B) := isCentral_baseChange M B _
  have : Algebra.IsCentral (M ⊗[k] L) (L ⊗[k] B) := Algebra.IsCentral.of_algEquiv _ _ _ e.symm
  have : FiniteDimensional (M ⊗[k] L) (L ⊗[k] B) := Module.Finite.equiv e.symm.toLinearEquiv
  exact factor_over_center s (M ⊗[k] L) (conjugate_center s hs hf') y hy w a he

end Langlands.Shimura.AlgebraInvolution
