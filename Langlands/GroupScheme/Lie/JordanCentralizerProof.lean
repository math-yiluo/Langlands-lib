import Langlands.GroupScheme.Lie.JordanCentralizer
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.TangentSemisimplicity
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality

/-! # Jordan decomposition and the Lie-element centralizer -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

private theorem semisimple_mem_adjoin (S N : Matrix (Fin n) (Fin n) k)
    (hS : IsGeometricallySemisimpleMatrix S) (hN : IsNilpotent N) (hc : Commute S N) :
    S ∈ Algebra.adjoin k {S + N} := by
  let e := Matrix.toLinAlgEquiv' (R := k) (n := Fin n)
  have he : jordanSemisimplePart (e (S + N)) = e S :=
    jordanSemisimplePart_eq_of_decomposition _ (e N) (e S) (hN.map e)
      hS.isSemisimple (hc.symm.map e) (by rw [map_add, add_comm])
  have hm := (jordanSemisimplePart_properties (e (S + N))).1
  rw [he] at hm
  change e S ∈ Algebra.adjoin k {e.toAlgHom (S + N)} at hm
  rw [← AlgHom.map_adjoin_singleton] at hm
  obtain ⟨a, ha, h⟩ := hm
  exact e.injective h ▸ ha

omit [IsAlgClosed k] in
private theorem commute_sum_iff {A : Type u} [CommRing A] [Algebra k A]
    (S N : Matrix (Fin n) (Fin n) k) (g : Matrix (Fin n) (Fin n) A)
    (hs : S ∈ Algebra.adjoin k {S + N}) :
    Commute g ((S + N).map (Algebra.ofId k A)) ↔
      Commute g (S.map (Algebra.ofId k A)) ∧ Commute g (N.map (Algebra.ofId k A)) := by
  let f : Matrix (Fin n) (Fin n) k →ₐ[k] Matrix (Fin n) (Fin n) A :=
    (Algebra.ofId k A).mapMatrix
  change Commute g (f (S + N)) ↔ Commute g (f S) ∧ Commute g (f N)
  constructor
  · intro h
    have hm : f S ∈ Algebra.adjoin k {f (S + N)} := by
      rw [← AlgHom.map_adjoin_singleton]
      exact ⟨_, hs, rfl⟩
    have hS := Algebra.commute_of_mem_adjoin_singleton_of_commute hm h
    refine ⟨hS, ?_⟩
    rw [map_add] at h
    simpa only [add_sub_cancel_left] using h.sub_right hS
  · rintro ⟨hS, hN⟩
    rw [map_add]
    exact hS.add_right hN

variable {G : GroupScheme (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
private theorem commute_iff_tangentMatrix (ρ : MatrixRepresentation G (Fin n)) (hρ : Mono ρ.hom.hom)
    {A : Type u} [CommRing A] [Algebra k A] (g : AffinePoints G A) (X : lieKernel G k) :
    Commute (constant G g) (lieKernelMap G (Algebra.ofId k A) X).val ↔
      Commute (ρ.affineMatrix (CommAlgCat.of k A) g : Matrix (Fin n) (Fin n) A)
        ((ρ.tangentMatrix k X).map (Algebra.ofId k A)) := by
  rw [commute_constant_iff, ← (ρ.tangentMatrix_injective hρ A).eq_iff,
    ρ.tangentMatrix_conjugation, ρ.tangentMatrix_naturality]
  exact Units.commute_iff_mul_inv_cancel.symm

/-- The centralizer of a given Jordan sum is the intersection of the two
centralizers as subgroup functors on all test schemes. -/
theorem jordanCentralizer : JordanCentralizerStatement.{u} := by
  intro k _ _ G _ _ S N hS hN hc
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := G)
  have hc' : Commute (ρ.tangentMatrix k S.toMul) (ρ.tangentMatrix k N.toMul) := by
    have h := ρ.kernelDifferential_commutator k S N
    rw [hc, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hm := semisimple_mem_adjoin _ _ (hS n ρ) (hN n ρ) hc'
  have htest (A : Type u) [CommRing A] [Algebra k A] (g : AffinePoints G A) :
      Commute (constant G g) (lieKernelMap G (Algebra.ofId k A) (S + N).toMul).val ↔
        Commute (constant G g) (lieKernelMap G (Algebra.ofId k A) S.toMul).val ∧
        Commute (constant G g) (lieKernelMap G (Algebra.ofId k A) N.toMul).val := by
    rw [commute_iff_tangentMatrix ρ hρ, commute_iff_tangentMatrix ρ hρ,
      commute_iff_tangentMatrix ρ hρ,
      show (S + N).toMul = S.toMul * N.toMul from rfl, ρ.tangentMatrix_mul]
    exact commute_sum_iff (A := A) _ _ _ hm
  ext T g
  rw [SubgroupFunctor.inf_carrier, Subgroup.mem_inf, mem_elementCentralizer,
    mem_elementCentralizer, mem_elementCentralizer]
  constructor
  · intro h
    exact ⟨fun A _ _ a => ((htest A _).mp (h A a)).1,
      fun A _ _ a => ((htest A _).mp (h A a)).2⟩
  · rintro ⟨hs, hn⟩ A _ _ a
    exact (htest A _).mpr ⟨hs A a, hn A a⟩

end Langlands.GroupScheme.Lie
