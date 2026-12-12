import Langlands.Algebra.FullWittCovectorOperators
import Langlands.AlgebraicGeometry.AffineAdditiveCocycle
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Faithfully flat descent of full Witt covectors -/

noncomputable section

open TensorProduct

namespace Langlands.WittCovector.Full

universe u v

section Range

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [CharP A p] [CharP B p]

/-- Along an injective coefficient map, lifting the entries separately
suffices to lift the full covector. The nilpotent ideal pulls back. -/
theorem mem_range_map_iff (f : A →ₐ[k] B) (hf : Function.Injective f) (x : Full p B) :
    x ∈ LinearMap.range (map f) ↔ ∀ i, x.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y.coeff i, (map_coeff f y i).symm⟩
  · intro hx
    choose y hy using hx
    obtain ⟨S, hS⟩ := x.exists_tailBound
    have hnil : (S.ideal.comap f) ^ (S.exponent + 1) = ⊥ := by
      apply le_antisymm _ bot_le
      apply le_trans (Ideal.le_comap_pow f _)
      rw [S.nilpotent]
      intro a ha
      rw [Ideal.mem_bot]
      exact hf ((RingHom.mem_ker.mp ha).trans f.map_zero.symm)
    let T : TailBound A := ⟨S.ideal.comap f, S.start, S.exponent, hnil⟩
    let z : Full p A := ⟨y, ⟨T, fun i hi => by
      change f (y i) ∈ S.ideal
      rw [hy i]
      exact hS i hi⟩⟩
    refine ⟨z, Full.ext fun i => ?_⟩
    rw [map_coeff]
    exact hy i

/-- Lift the entries of a full covector through an embedding of coefficient algebras. -/
def descendAlongEmbedding (f : A →ₐ[k] B) (hf : Function.Injective f) (x : Full p B)
    (hx : ∀ i, x.coeff i ∈ Set.range f) : Full p A :=
  ((mem_range_map_iff f hf x).mpr hx).choose

@[simp]
theorem map_descendAlongEmbedding (f : A →ₐ[k] B) (hf : Function.Injective f) (x : Full p B)
    (hx : ∀ i, x.coeff i ∈ Set.range f) :
    map f (descendAlongEmbedding f hf x hx) = x :=
  ((mem_range_map_iff f hf x).mpr hx).choose_spec

end Range

section RingEqualizer

open Langlands.AlgebraicGeometry.AffineAdditiveCocycle
open Langlands.AlgebraicGeometry.AmitsurDegreeOne (contraction contraction_tmul)

variable (A B : Type v) [CommRing A] [CommRing B] [Algebra A B]

private theorem baseChange_degreeZero_exact :
    Function.Exact ((Algebra.linearMap A B).lTensor B) ((e0 A B).lTensor B) := by
  intro z
  constructor
  · intro hz
    let c := contraction A B (B ⊗[A] B)
    have h : c ((e0 A B).lTensor B z) =
        z - ((LinearMap.mul' A B z) ⊗ₜ[A] (1 : B)) := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul b d =>
        simp only [c, LinearMap.lTensor_tmul, e0_apply, TensorProduct.tmul_sub, map_sub,
          contraction_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.mul'_apply]
      | add x y hx hy =>
        simp only [map_add, hx, hy, TensorProduct.add_tmul]
        abel
    rw [hz, map_zero] at h
    refine ⟨LinearMap.mul' A B z ⊗ₜ[A] (1 : A), ?_⟩
    simpa only [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one] using
      (sub_eq_zero.mp h.symm).symm
  · rintro ⟨y, rfl⟩
    have h : (e0 A B).comp (Algebra.linearMap A B) = 0 := by
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, e0_apply, LinearMap.zero_apply,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        sub_self]
    rw [← LinearMap.lTensor_comp_apply, h]
    simp

/-- The two ring maps to the double overlap agree exactly on the image of
the base of a faithfully flat extension. -/
theorem tmul_one_eq_one_tmul_iff [Module.FaithfullyFlat A B] (b : B) :
    b ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] b ↔ b ∈ Set.range (algebraMap A B) := by
  have h := Module.FaithfullyFlat.lTensor_reflects_exact A B _ _
    (baseChange_degreeZero_exact A B) b
  rw [e0_apply, sub_eq_zero] at h
  exact ⟨fun hb => h.mp hb.symm, fun hb => (h.mpr hb).symm⟩

end RingEqualizer

section FaithfullyFlat

variable {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Module.FaithfullyFlat A B]
  [CharP A p] [CharP B p] [CharP (B ⊗[A] B) p]

/-- A full covector descends through a faithfully flat extension exactly
when its two restrictions to the overlap agree. -/
theorem mem_range_map_iff_overlap (x : Full p B) :
    x ∈ LinearMap.range (map (IsScalarTower.toAlgHom k A B)) ↔
      map ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) x =
      map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) x := by
  have hf : Function.Injective (IsScalarTower.toAlgHom k A B) :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat A B)).injective
  rw [mem_range_map_iff _ hf]
  constructor
  · intro h
    apply Full.ext
    intro i
    simp only [map_coeff, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    exact (tmul_one_eq_one_tmul_iff A B (x.coeff i)).mpr (h i)
  · intro h i
    have he := congrArg (fun z : Full p (B ⊗[A] B) => z.coeff i) h
    simp only [map_coeff, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at he
    exact (tmul_one_eq_one_tmul_iff A B (x.coeff i)).mp he

end FaithfullyFlat

end Langlands.WittCovector.Full
