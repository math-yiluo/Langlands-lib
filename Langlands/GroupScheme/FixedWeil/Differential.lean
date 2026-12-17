import Langlands.GroupScheme.FixedWeil.CoverMap
import Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Differentiation of fixed Weil points by evaluation on characters -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.FixedWeil

open Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
open GeneralLinear.DualNumber

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  {W : Type v} [Group W] (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- Equivariant additive functions from characters to the cover algebra. -/
def tangent : Submodule R (X →+ B) where
  carrier := {y | ∀ w x, y (τ w x) = ρ w (y x)}
  zero_mem' w x := (map_zero (ρ w)).symm
  add_mem' {y z} hy hz w x := by simp only [AddMonoidHom.add_apply, hy w x, hz w x, map_add]
  smul_mem' r y hy w x := by simp only [AddMonoidHom.smul_apply, hy w x, map_smul]

abbrev dualTest (R : Type u) [CommRing R] := CommAlgCat.of (CommRingCat.of R) (DualNumber R)

def reduceTest (R : Type u) [CommRing R] :
    dualTest R ⟶ CommAlgCat.of (CommRingCat.of R) R :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom R R R)

variable {ρ τ}

/-- Value of a character of a dual point, after commuting tensor product
with the dual number construction. -/
def dualValue (p : points ρ τ (dualTest R)) (x : X) : DualNumber B :=
  tensorTo R B (p.val (.ofAdd x) : B ⊗[R] DualNumber R)

theorem dualValue_equivariant (p : points ρ τ (dualTest R)) (w : W) (x : X) :
    dualValue p (τ w x) = coefficientMap (ρ w).toRingHom (dualValue p x) := by
  unfold dualValue
  rw [p.property w x]
  exact (DFunLike.congr_fun (tensorTo_natural R (ρ w)) _).symm

theorem dualValue_ext {p q : points ρ τ (dualTest R)}
    (h : ∀ x, dualValue p x = dualValue q x) : p = q := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  exact Units.ext ((tensorEquiv R B).injective (h x.toAdd))

theorem dualValue_mul (p q : points ρ τ (dualTest R)) (x : X) :
    dualValue (p * q) x = dualValue p x * dualValue q x :=
  map_mul (tensorTo R B) _ _

theorem dualValue_add (p : points ρ τ (dualTest R)) (x y : X) :
    dualValue p (x + y) = dualValue p x * dualValue p y := by
  unfold dualValue
  rw [ofAdd_add, map_mul, Units.val_mul, map_mul]

theorem dualValue_scale (p : points ρ τ (dualTest R)) (r : R) (x : X) :
    (dualValue (map ρ τ (CommAlgCat.ofHom (epsilonScale r)) p) x).snd =
      r • (dualValue p x).snd := by
  have h : dualValue (map ρ τ (CommAlgCat.ofHom (epsilonScale r)) p) x =
      epsilonScale (algebraMap R B r) (dualValue p x) :=
    DFunLike.congr_fun (tensorTo_scale R B r) (p.val (.ofAdd x) : B ⊗[R] DualNumber R)
  rw [h, epsilonScale_snd, Algebra.smul_def]

private theorem reduce_value (p : points ρ τ (dualTest R)) (x : X) :
    Algebra.TensorProduct.rid R B B
      ((map ρ τ (reduceTest R) p).val (.ofAdd x) : B ⊗[R] R) = (dualValue p x).fst := by
  let g := ((AffineWeil.tensorFunctor R B).map (reduceTest R)).hom
  have he : (Algebra.TensorProduct.rid R B B).toAlgHom.comp g = tensorAugmentation R B := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro b
      change Algebra.TensorProduct.rid R B B (b ⊗ₜ[R] (TrivSqZeroExt.fstHom R R R) (1 : DualNumber R)) =
        tensorAugmentation R B (b ⊗ₜ[R] (1 : DualNumber R))
      simp [tensorAugmentation]
    · apply AlgHom.ext
      intro z
      change Algebra.TensorProduct.rid R B B ((1 : B) ⊗ₜ[R] (TrivSqZeroExt.fstHom R R R) z) =
        tensorAugmentation R B ((1 : B) ⊗ₜ[R] z)
      simp [tensorAugmentation, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  exact DFunLike.congr_fun (he.trans (augmentation_comp_tensorTo R B).symm)
    (p.val (.ofAdd x) : B ⊗[R] DualNumber R)

theorem reduce_eq_one_iff (p : points ρ τ (dualTest R)) :
    map ρ τ (reduceTest R) p = 1 ↔ ∀ x, (dualValue p x).fst = 1 := by
  constructor
  · intro h x
    rw [← reduce_value, h]
    exact map_one (Algebra.TensorProduct.rid R B B)
  · intro h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    apply (Algebra.TensorProduct.rid R B B).injective
    exact (reduce_value p x.toAdd).trans ((h x.toAdd).trans (map_one _).symm)

private def dualUnit (b : B) : (DualNumber B)ˣ where
  val := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr b
  inv := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-b)
  val_inv := TrivSqZeroExt.ext (by simp) (by simp)
  inv_val := TrivSqZeroExt.ext (by simp) (by simp)

private def fromAdditive (y : X →+ B) : Multiplicative X →* (DualNumber B)ˣ where
  toFun x := dualUnit (y x.toAdd)
  map_one' := by
    apply Units.ext
    exact TrivSqZeroExt.ext (by simp [dualUnit]) (by simp [dualUnit])
  map_mul' x z := by
    apply Units.ext
    exact TrivSqZeroExt.ext (by simp [dualUnit]) (by simp [dualUnit, add_comm])

/-- The infinitesimal character with values `1 + ε y(x)`. -/
def infinitesimal (y : tangent ρ τ) : points ρ τ (dualTest R) := by
  let f := (Units.map (tensorEquiv R B).symm.toMonoidHom).comp (fromAdditive y.val)
  have he (x : X) :
      tensorTo R B (f (.ofAdd x) : B ⊗[R] DualNumber R) = (dualUnit (y.val x) : DualNumber B) :=
    (tensorEquiv R B).apply_symm_apply _
  refine ⟨f, ?_⟩
  intro w x
  apply Units.ext
  apply (tensorEquiv R B).injective
  change tensorTo R B (f (.ofAdd (τ w x)) : B ⊗[R] DualNumber R) =
    tensorTo R B (act ρ (dualTest R) w (f (.ofAdd x) : B ⊗[R] DualNumber R))
  have hn : tensorTo R B (act ρ (dualTest R) w (f (.ofAdd x) : B ⊗[R] DualNumber R)) =
      coefficientMap (ρ w).toRingHom (tensorTo R B (f (.ofAdd x) : B ⊗[R] DualNumber R)) :=
    (DFunLike.congr_fun (tensorTo_natural R (ρ w)) _).symm
  rw [he, hn, he, y.property w x]
  exact TrivSqZeroExt.ext (by simp [dualUnit]) (by simp [dualUnit])

theorem dualValue_infinitesimal (y : tangent ρ τ) (x : X) :
    dualValue (infinitesimal y) x = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y.val x) :=
  (tensorEquiv R B).apply_symm_apply _

variable {G : GroupScheme (Spec (CommRingCat.of R))}
  (j : G.affinePointFunctor ⟶ pointFunctor ρ τ)

/-- Pointwise injectivity and lifting of infinitesimal points at the identity. -/
def TangentComparison : Prop :=
  (∀ A, Function.Injective (j.app A)) ∧
    ∀ p : points ρ τ (dualTest R), map ρ τ (reduceTest R) p = 1 →
      p ∈ Set.range (j.app (dualTest R))

theorem tangentComparison_of_iso (d : G.affinePointFunctor ≅ pointFunctor ρ τ) :
    TangentComparison d.hom := by
  refine ⟨fun A => ?_, fun p _ => ⟨d.inv.app _ p, ?_⟩⟩
  · intro x y h
    simpa using congrArg (d.inv.app A) h
  · exact ConcreteCategory.congr_hom (d.inv_hom_id_app (dualTest R)) p

private theorem first_one (p : lieKernel G R) (x : X) :
    (dualValue (ρ := ρ) (τ := τ) (j.app (dualTest R) p.val) x).fst = 1 := by
  apply (reduce_eq_one_iff _).mp
  have hn := ConcreteCategory.congr_hom (j.naturality (reduceTest R)) p.val
  change j.app _ (Lie.reduction G p.val) = map ρ τ (reduceTest R) (j.app _ p.val) at hn
  rw [← hn, show Lie.reduction G p.val = 1 from p.property]
  exact map_one (j.app (CommAlgCat.of (CommRingCat.of R) R)).hom

private theorem snd_product {a b : DualNumber B} (ha : a.fst = 1) (hb : b.fst = 1) :
    (a * b).snd = a.snd + b.snd := by
  change a.fst * b.snd + a.snd * b.fst = _
  rw [ha, hb, one_mul, mul_one, add_comm]

private def evaluate (p : lieKernel G R) : X →+ B where
  toFun x := (dualValue (ρ := ρ) (τ := τ) (j.app (dualTest R) p.val) x).snd
  map_zero' := by simp [dualValue]
  map_add' x y := by
    erw [dualValue_add]
    exact snd_product (first_one j p x) (first_one j p y)

variable [IsAffineHom G.X.hom]

local instance kernelComm : CommGroup (lieKernel G R) := lieKernelCommGroup _
local instance kernelModule : Module R (Additive (lieKernel G R)) := lieKernelModule _

/-- The coefficient of ε in each character value, as an equivariant additive map. -/
def differential : Additive (lieKernel G R) →ₗ[R] tangent ρ τ where
  toFun p := ⟨evaluate j p.toMul, by
    intro w x
    change (dualValue (ρ := ρ) (τ := τ) (j.app (dualTest R) p.toMul.val) (τ w x)).snd = _
    erw [dualValue_equivariant]
    rfl⟩
  map_add' p q := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (dualValue (ρ := ρ) (τ := τ)
      (j.app (dualTest R) (p.toMul.val * q.toMul.val)) x).snd =
        evaluate j p.toMul x + evaluate j q.toMul x
    erw [map_mul (j.app (dualTest R)).hom, dualValue_mul]
    exact snd_product (first_one j p.toMul x) (first_one j q.toMul x)
  map_smul' r p := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    have hn := ConcreteCategory.congr_hom
      (j.naturality (CommAlgCat.ofHom (epsilonScale r))) p.toMul.val
    change j.app _ (lieKernelScale G r p.toMul).val =
      map ρ τ (CommAlgCat.ofHom (epsilonScale r)) (j.app _ p.toMul.val) at hn
    change (dualValue (ρ := ρ) (τ := τ)
      (j.app (dualTest R) (lieKernelScale G r p.toMul).val) x).snd = r • evaluate j p.toMul x
    rw [hn]
    exact dualValue_scale _ _ _

theorem differential_apply (p : Additive (lieKernel G R)) (x : X) :
    (differential j p).val x =
      (dualValue (ρ := ρ) (τ := τ) (j.app (dualTest R) p.toMul.val) x).snd := rfl

theorem differential_bijective (hj : TangentComparison j) :
    Function.Bijective (differential j) := by
  constructor
  · intro p q h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply hj.1 (dualTest R)
    apply dualValue_ext
    intro x
    exact TrivSqZeroExt.ext ((first_one j p.toMul x).trans (first_one j q.toMul x).symm)
      (congrArg (fun y : tangent ρ τ => y.val x) h)
  · intro y
    have h : map ρ τ (reduceTest R) (infinitesimal y) = 1 := by
      apply (reduce_eq_one_iff _).mpr
      intro x
      rw [dualValue_infinitesimal]
      simp
    obtain ⟨q, hq⟩ := hj.2 _ h
    have hred : Lie.reduction G q = 1 := by
      apply hj.1 (CommAlgCat.of (CommRingCat.of R) R)
      have hn := ConcreteCategory.congr_hom (j.naturality (reduceTest R)) q
      change j.app _ (Lie.reduction G q) = map ρ τ (reduceTest R) (j.app _ q) at hn
      rw [hn, hq, h]
      exact (map_one (j.app (CommAlgCat.of (CommRingCat.of R) R)).hom).symm
    refine ⟨Additive.ofMul ⟨q, hred⟩, ?_⟩
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (dualValue (ρ := ρ) (τ := τ) (j.app (dualTest R) q) x).snd = y.val x
    erw [hq, dualValue_infinitesimal]
    simp

/-- Identification of the Lie module with equivariant functions on characters. -/
def differentialEquiv (hj : TangentComparison j) :
    Additive (lieKernel G R) ≃ₗ[R] tangent ρ τ :=
  LinearEquiv.ofBijective (differential j) (differential_bijective j hj)

variable {C : Type u} [CommRing C] [Algebra R C] {σ : W →* (C →ₐ[R] C)}
  {H : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom H.X.hom]

theorem differential_naturality (i : H.affinePointFunctor ⟶ pointFunctor σ τ)
    (f : G ⟶ H) (g : B →ₐ[R] C) (hg : ∀ w b, σ w (g b) = g (ρ w b))
    (hf : ∀ p : Lie.AffinePoints G (DualNumber R),
      i.app (dualTest R) (p ≫ f.hom.hom) =
        coverMapHom ρ σ τ g hg (dualTest R) (j.app (dualTest R) p))
    (p : Additive (lieKernel G R)) (x : X) :
    (differential i (Lie.targetMapLinear f R p)).val x = g ((differential j p).val x) := by
  rw [differential_apply, differential_apply]
  change (dualValue (ρ := σ) (τ := τ) (i.app (dualTest R) (p.toMul.val ≫ f.hom.hom)) x).snd = _
  rw [hf]
  let a : points ρ τ (dualTest R) := j.app (dualTest R) p.toMul.val
  have h : dualValue (coverMapHom ρ σ τ g hg (dualTest R) a) x =
      coefficientMap g.toRingHom (dualValue a x) :=
    (DFunLike.congr_fun (tensorTo_natural R g) (a.val (.ofAdd x) : B ⊗[R] DualNumber R)).symm
  exact congrArg TrivSqZeroExt.snd h

end Langlands.GroupScheme.FixedWeil
