import Langlands.BaseChange.Unitary.FrobeniusCompletionEmbedding
import Langlands.BaseChange.Unitary.LangHermitianTwist
import Langlands.BaseChange.Unitary.LangProduct
import Langlands.Group.GL.Maps
import Mathlib.Topology.Algebra.Group.Matrix

/-! General linear groups over the completed unramified field and integers. -/

noncomputable section

set_option autoImplicit false

open Matrix Topology ValuativeRel
open Langlands.GroupTheory (LangSurjective)
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

variable {n : ℕ}

theorem generalLinear_map_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (GeneralLinearGroup.map (n := Fin n) f) :=
  Units.map_injective fun _ _ h => Matrix.ext fun i j => hf (congr_fun (congr_fun h i) j)

/-- An invertible matrix comes from an embedded coefficient ring exactly when
its entries and those of its inverse come from that ring. -/
theorem generalLinear_mem_range_map {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (g : GL (Fin n) S) :
    g ∈ (GeneralLinearGroup.map f).range ↔
      (∀ i j, g.val i j ∈ Set.range f) ∧ (∀ i j, (g⁻¹).val i j ∈ Set.range f) := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨a.val i j, rfl⟩, fun i j => ⟨(a⁻¹).val i j, rfl⟩⟩
  · rintro ⟨ha, hb⟩
    choose a ha using ha
    choose b hb using hb
    let m := RingHom.mapMatrix (m := Fin n) f
    have hm : Function.Injective m := fun _ _ h =>
      Matrix.ext fun i j => hf (congr_fun (congr_fun h i) j)
    have ha' : m (Matrix.of a) = g.val := Matrix.ext ha
    have hb' : m (Matrix.of b) = (g⁻¹).val := Matrix.ext hb
    have h₁ : Matrix.of a * Matrix.of b = 1 := hm (by
      rw [map_mul, map_one, ha', hb']
      exact g.val_inv)
    have h₂ : Matrix.of b * Matrix.of a = 1 := hm (by
      rw [map_mul, map_one, ha', hb']
      exact g.inv_val)
    exact ⟨⟨Matrix.of a, Matrix.of b, h₁, h₂⟩, Units.ext ha'⟩

private def generalLinearCoeffAutMonoidHom (R : Type*) [CommRing R] :
    RingAut R →* MulAut (GL (Fin n) R) where
  toFun := generalLinearCoeffAut
  map_one' := by ext g i j; rfl
  map_mul' f g := by ext a i j; rfl

theorem generalLinearCoeffAut_pow {R : Type*} [CommRing R] (f : RingAut R) (m : ℕ)
    (g : GL (Fin n) R) :
    (generalLinearCoeffAut f ^ m : MulAut (GL (Fin n) R)) g =
      GeneralLinearGroup.map (f ^ m).toRingHom g := by
  change ((generalLinearCoeffAutMonoidHom R) f ^ m) g = _
  rw [← map_pow]
  rfl

theorem generalLinearCoeffAut_fixed_iff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f)
    (φ : RingAut S) (hφ : {x | φ x = x} = Set.range f) (g : GL (Fin n) S) :
    generalLinearCoeffAut φ g = g ↔ g ∈ (GeneralLinearGroup.map f).range := by
  rw [generalLinear_mem_range_map hf]
  have hpt (a : R) : φ (f a) = f a := by
    have h : f a ∈ Set.range f := ⟨a, rfl⟩
    rwa [← hφ] at h
  constructor
  · intro h
    have hinv := congrArg Inv.inv h
    rw [← map_inv] at hinv
    rw [← hφ]
    exact ⟨fun i j => congrArg (fun a : GL (Fin n) S => a.val i j) h,
      fun i j => congrArg (fun a : GL (Fin n) S => a.val i j) hinv⟩
  · rintro ⟨h, -⟩
    apply Units.ext
    ext i j
    obtain ⟨a, ha⟩ := h i j
    change φ (g.val i j) = g.val i j
    rw [← ha, hpt]

section Completion

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The general linear group over the fraction field of the completed unramified integers. -/
abbrev CompletedGL (n : ℕ) := GL (Fin n) (FractionRing (Integers F))

/-- The integral matrices as a subgroup of the completed general linear group. -/
def completedGLIntegralMap (n : ℕ) : GL (Fin n) (Integers F) →* CompletedGL F n :=
  GeneralLinearGroup.map (algebraMap (Integers F) _)

/-- Arithmetic Frobenius on the completed general linear group. -/
def completedGLFrobenius (n : ℕ) : MulAut (CompletedGL F n) :=
  generalLinearCoeffAut (fractionArithmeticFrobenius F)

theorem completedGLFrobenius_integralMap (g : GL (Fin n) (Integers F)) :
    completedGLFrobenius F n (completedGLIntegralMap F n g) =
      completedGLIntegralMap F n (generalLinearArithmeticFrobenius F n g) := by
  apply Units.ext
  ext i j
  exact fractionArithmeticFrobenius_algebraMap F (g.val i j)

theorem completedGLIntegralMap_injective [IsDomain (Integers F)] :
    Function.Injective (completedGLIntegralMap F n) :=
  generalLinear_map_injective (IsFractionRing.injective _ _)

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

theorem continuous_completedGLFrobenius : Continuous (completedGLFrobenius F n) :=
  (continuous_fractionArithmeticFrobenius F).generalLinearGroup_map

theorem completedGL_isTopologicalGroup : IsTopologicalGroup (CompletedGL F n) :=
  inferInstance

theorem completedGL_t2Space : T2Space (CompletedGL F n) :=
  inferInstance

end Completion

namespace FrobeniusFieldEmbedding

variable {F B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B] [TopologicalSpace B]
    {m : ℕ} {c : B ≃+* B} (e : FrobeniusFieldEmbedding F B m c)

theorem completedGLFrobenius_fieldMap (g : GL (Fin n) B) :
    completedGLFrobenius F n (GeneralLinearGroup.map e.fieldMap g) =
      GeneralLinearGroup.map e.fieldMap (generalLinearCoeffAut c g) := by
  apply Units.ext
  ext i j
  exact e.map_frobenius (g.val i j)

theorem completedGLFixed (g : CompletedGL F n) :
    (completedGLFrobenius F n ^ m) g = g ↔
      g ∈ (GeneralLinearGroup.map e.fieldMap).range := by
  rw [completedGLFrobenius, generalLinearCoeffAut_pow]
  exact generalLinearCoeffAut_fixed_iff e.fieldMap e.fieldMap.injective _ e.fixedField g

theorem completedGLIntegralMap_integerMap (g : GL (Fin n) (𝒪[B])) :
    completedGLIntegralMap F n (GeneralLinearGroup.map e.integerMap g) =
      GeneralLinearGroup.map e.fieldMap (GeneralLinearGroup.map (𝒪[B]).subtype g) := by
  apply Units.ext
  ext i j
  exact (e.map_integer (g.val i j)).symm

theorem completedGLIntegral_iff (g : GL (Fin n) B) :
    GeneralLinearGroup.map e.fieldMap g ∈ (completedGLIntegralMap F n).range ↔
      g ∈ (GeneralLinearGroup.map (𝒪[B]).subtype).range := by
  let := e.isDomain
  rw [completedGLIntegralMap,
    generalLinear_mem_range_map (IsFractionRing.injective (Integers F) (FractionRing (Integers F))),
    generalLinear_mem_range_map (show Function.Injective (𝒪[B]).subtype from Subtype.val_injective)]
  have hrange : Set.range ((𝒪[B]).subtype : 𝒪[B] → B) = (𝒪[B] : Set B) := by
    ext x
    exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  simp only [← map_inv, GeneralLinearGroup.map_apply, e.mem_integers_iff, hrange]
  rfl

end FrobeniusFieldEmbedding

end Langlands.BaseChange.Unitary
