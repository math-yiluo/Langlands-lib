import Langlands.Algebra.FullWittCovectorOperators
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-! # The primitive Witt covectors of a coordinate bialgebra -/

noncomputable section

open scoped TensorProduct

namespace Langlands.DieudonneCovectors

universe u v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "CW" => WittCovector.Full p

omit [Fact p.Prime] [PerfectRing k p] in
/-- A bialgebra over a field has the base field's characteristic. -/
theorem bialgebraCharP (A : Type v) [CommRing A] [Bialgebra k A] :
    CharP A p :=
  let _ := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k A).injective p

private local instance bialgebraTensorCharP (A : Type v) [CommRing A] [Bialgebra k A] :
    CharP (A ⊗[k] A) p :=
  bialgebraCharP p k (A ⊗[k] A)

variable (A : Type v) [CommRing A] [Bialgebra k A] [CharP A p]

local notation "Δ" => Bialgebra.comulAlgHom k A
local notation "ι₁" => (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
local notation "ι₂" => (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)

private def primitiveDifference : CW A →ₗ[W k] CW (A ⊗[k] A) :=
  WittCovector.Full.map Δ - (WittCovector.Full.map ι₁ + WittCovector.Full.map ι₂)

/-- The Witt submodule of covectors with additive coproduct. -/
def primitives : Submodule (W k) (CW A) :=
  (primitiveDifference p k A).ker

theorem mem_primitives_iff {x : CW A} :
    x ∈ primitives p k A ↔ WittCovector.Full.map Δ x =
      WittCovector.Full.map ι₁ x + WittCovector.Full.map ι₂ x := by
  change WittCovector.Full.map Δ x -
    (WittCovector.Full.map ι₁ x + WittCovector.Full.map ι₂ x) = 0 ↔ _
  exact sub_eq_zero

/-- Frobenius preserves the primitive Witt covectors. -/
def frobenius : primitives p k A →ₛₗ[(σ).toRingHom] primitives p k A :=
  ((WittCovector.Full.frobenius (k := k)).comp (primitives p k A).subtype).codRestrict _ (fun x => by
    apply (mem_primitives_iff p k A).mpr
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, WittCovector.Full.map_frobenius,
      (mem_primitives_iff p k A).mp x.property, map_add])

/-- Verschiebung preserves the primitive Witt covectors. -/
def verschiebung : primitives p k A →ₛₗ[(σ).symm.toRingHom] primitives p k A :=
  ((WittCovector.Full.verschiebung (k := k)).comp (primitives p k A).subtype).codRestrict _ (fun x => by
    apply (mem_primitives_iff p k A).mpr
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, WittCovector.Full.map_verschiebung,
      (mem_primitives_iff p k A).mp x.property, map_add])

@[simp]
theorem frobenius_val (x : primitives p k A) :
    (frobenius p k A x).val = WittCovector.Full.frobenius (k := k) x.val := rfl

@[simp]
theorem verschiebung_val (x : primitives p k A) :
    (verschiebung p k A x).val = WittCovector.Full.verschiebung (k := k) x.val := rfl

theorem frobenius_verschiebung (x : primitives p k A) :
    frobenius p k A (verschiebung p k A x) = p • x :=
  Subtype.ext (WittCovector.Full.frobenius_verschiebung (k := k) x.val)

theorem verschiebung_frobenius (x : primitives p k A) :
    verschiebung p k A (frobenius p k A x) = p • x :=
  Subtype.ext (WittCovector.Full.verschiebung_frobenius (k := k) x.val)

private theorem covectorMap_comp_apply {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [CharP A p] [CharP B p] [CharP C p]
    (f : A →ₐ[k] B) (g : B →ₐ[k] C)
    (x : CW A) :
    WittCovector.Full.map (g.comp f) x = WittCovector.Full.map g (WittCovector.Full.map f x) :=
  LinearMap.congr_fun (WittCovector.Full.map_comp f g) x

variable {A} {B : Type v} [CommRing B] [Bialgebra k B] [CharP B p]

/-- A bialgebra map induces a linear map on the primitive covectors.
For coordinate algebras this is contravariant in the group. -/
def map (f : A →ₐc[k] B) : primitives p k A →ₗ[W k] primitives p k B :=
  ((WittCovector.Full.map f.toAlgHom).comp (primitives p k A).subtype).codRestrict _ (fun x => by
    apply (mem_primitives_iff p k B).mpr
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, ← covectorMap_comp_apply]
    rw [← BialgHom.map_comp_comulAlgHom f, covectorMap_comp_apply,
      (mem_primitives_iff p k A).mp x.property, map_add]
    simp only [← covectorMap_comp_apply, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight])

@[simp]
theorem map_val (f : A →ₐc[k] B) (x : primitives p k A) :
    (map p k f x).val = WittCovector.Full.map f.toAlgHom x.val := rfl

@[simp]
theorem map_frobenius (f : A →ₐc[k] B) (x : primitives p k A) :
    map p k f (frobenius p k A x) = frobenius p k B (map p k f x) :=
  Subtype.ext (WittCovector.Full.map_frobenius f.toAlgHom x.val)

@[simp]
theorem map_verschiebung (f : A →ₐc[k] B) (x : primitives p k A) :
    map p k f (verschiebung p k A x) = verschiebung p k B (map p k f x) :=
  Subtype.ext (WittCovector.Full.map_verschiebung f.toAlgHom x.val)

@[simp]
theorem map_id : map p k (BialgHom.id k A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change WittCovector.Full.map (AlgHom.id k A) x.val = x.val
  rw [WittCovector.Full.map_id, LinearMap.id_apply]

theorem map_comp {C : Type v} [CommRing C] [Bialgebra k C] [CharP C p]
    (f : A →ₐc[k] B) (g : B →ₐc[k] C) :
    map p k (g.comp f) = (map p k g).comp (map p k f) := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (covectorMap_comp_apply p k f.toAlgHom g.toAlgHom x.val)

theorem map_injective (f : A →ₐc[k] B) (hf : Function.Injective f) :
    Function.Injective (map p k f) := by
  intro x y he
  exact Subtype.ext (WittCovector.Full.map_injective f.toAlgHom hf (congrArg Subtype.val he))

/-- Convolution of two coefficient maps acts on primitive covectors as
addition of their two actions. -/
theorem map_convolution (f g : A →ₐ[k] B) (x : primitives p k A) :
    WittCovector.Full.map ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp Δ)
      x.val = WittCovector.Full.map f x.val + WittCovector.Full.map g x.val := by
  rw [covectorMap_comp_apply, (mem_primitives_iff p k A).mp x.property, map_add]
  simp only [← covectorMap_comp_apply, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight']

/-- Convolution multiplication on maps of coordinate algebras corresponds
to addition of the pulled-back primitive covectors. -/
theorem map_conv_mul (f g : WithConv (A →ₐ[k] B)) (x : primitives p k A) :
    WittCovector.Full.map (f * g).ofConv x.val =
      WittCovector.Full.map f.ofConv x.val + WittCovector.Full.map g.ofConv x.val := by
  have he : (f * g).ofConv =
      (Algebra.TensorProduct.lift f.ofConv g.ofConv (fun _ _ => Commute.all _ _)).comp Δ :=
    AlgHom.ext (AlgHom.convMul_apply f g)
  rw [he, map_convolution]

theorem map_conv_one (x : primitives p k A) :
    WittCovector.Full.map (1 : WithConv (A →ₐ[k] B)).ofConv x.val = 0 := by
  have h := map_conv_mul p k 1 (1 : WithConv (A →ₐ[k] B)) x
  rw [one_mul] at h
  exact add_eq_left.mp h.symm

/-- Every entry of a primitive covector belongs to the augmentation ideal. -/
theorem counit_coeff_eq_zero (x : primitives p k A) (i : ℕ) :
    Bialgebra.counitAlgHom k A (x.val.coeff i) = 0 := by
  let e := (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k A)
  have h : WittCovector.Full.map e x.val = 0 := map_conv_one p k x
  have he := congrArg (fun z : CW A => z.coeff i) h
  rw [WittCovector.Full.map_coeff, WittCovector.Full.coeff_zero] at he
  change algebraMap k A (Bialgebra.counitAlgHom k A (x.val.coeff i)) = 0 at he
  let _ := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  exact (map_eq_zero_iff (algebraMap k A) (algebraMap k A).injective).mp he

/-- An `n`-fold convolution power acts as `n` times the covector action
of the original map. -/
theorem map_conv_pow (f : WithConv (A →ₐ[k] B)) (x : primitives p k A) (n : ℕ) :
    WittCovector.Full.map (f ^ n).ofConv x.val = n • WittCovector.Full.map f.ofConv x.val := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; exact map_conv_one p k x
  | succ n ih => rw [pow_succ, map_conv_mul, ih, succ_nsmul]

end Langlands.DieudonneCovectors
