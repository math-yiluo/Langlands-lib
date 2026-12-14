import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBrauer
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Congr
import Langlands.Algebra.NumberFieldBrauerSplitting
import Langlands.Global.InfiniteAdeleMatrixChart
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of central simplicity and global splitting -/

set_option autoImplicit false
open NumberField IsDedekindDomain Langlands.Brauer Langlands.CentralSimple
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

private def functionalSlice {M C W : Type} [Field M] [Field W] [Algebra M W] [Ring C] [Algebra M C]
    (φ : W →ₗ[M] M) : W ⊗[M] C →ₗ[M] C :=
  TensorProduct.lift ((LinearMap.lsmul M C).compl₁₂ φ LinearMap.id)

@[simp] private theorem slice_tmul {M C W : Type} [Field M] [Field W] [Algebra M W] [Ring C]
    [Algebra M C] (φ : W →ₗ[M] M) (a : W) (x : C) :
    functionalSlice φ (a ⊗ₜ[M] x) = φ a • x := rfl

private theorem scalarCenter {M C W : Type} [Field M] [Ring C] [Algebra M C]
    [Field W] [Algebra M W] {n : ℕ} (e : W ⊗[M] C ≃ₐ[W] Matrix (Fin n) (Fin n) W) :
    Algebra.IsCentral M C := by
  have : Algebra.IsCentral W (W ⊗[M] C) := Algebra.IsCentral.of_algEquiv W _ _ e.symm
  constructor
  intro x hx
  have hc : (1 : W) ⊗ₜ[M] x ∈ Subalgebra.center W (W ⊗[M] C) := by
    rw [Subalgebra.mem_center_iff] at hx ⊢
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [hx b]
    | add z t hz ht => rw [add_mul, mul_add, hz, ht]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff W).mp hc
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one M (one_ne_zero : (1 : W) ≠ 0)
  change (1 : W) ⊗ₜ[M] x = a ⊗ₜ[M] (1 : C) at ha
  have eq := congrArg (functionalSlice φ) ha
  rw [Algebra.mem_bot]
  exact ⟨φ a, by simpa [hφ, Algebra.smul_def] using eq.symm⟩

private theorem simpleOfChart {M C W : Type} [Field M] [Ring C] [Nontrivial C]
    [Algebra M C] [Field W] [Algebra M W] {n : ℕ}
    (e : W ⊗[M] C ≃ₐ[W] Matrix (Fin n) (Fin n) W) : IsSimpleRing C := by
  have : Nonempty (Fin n) := by
    by_contra! h
    exact one_ne_zero (e.injective (Subsingleton.elim _ _))
  have : IsSimpleRing (W ⊗[M] C) := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, ?_⟩
  intro I hI
  by_cases top : I = ⊤
  · exact Or.inr top
  have : Nontrivial (C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr top
  let q : W ⊗[M] C →ₐ[W] W ⊗[M] (C ⧸ I) :=
    Algebra.TensorProduct.map (AlgHom.id W W) (Ideal.Quotient.mkₐ M I)
  left
  apply eq_bot_iff.mpr
  intro x hx
  have z : (1 : W) ⊗ₜ[M] x = 0 := by
    apply q.toRingHom.injective
    change (1 : W) ⊗ₜ[M] (Ideal.Quotient.mk I x) = q 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero, map_zero]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one M (one_ne_zero : (1 : W) ≠ 0)
  change x = 0
  simpa [hφ] using congrArg (functionalSlice φ) z

theorem virtualBrauer (M C : Type) [Field M] [NumberField M] [IsTotallyComplex M]
    [Ring C] [Nontrivial C] [Algebra M C] : VirtualBrauerStatement M C := by
  intro split
  have charts (v : HeightOneSpectrum (𝓞 M)) : ∃ n : ℕ, 0 < n ∧
      Nonempty (v.adicCompletion M ⊗[M] C ≃ₐ[v.adicCompletion M]
        Matrix (Fin n) (Fin n) (v.adicCompletion M)) := by
    let := padicAlgebra v
    obtain ⟨n, ⟨e⟩⟩ := split (residuePrime v) (v.adicCompletion M)
    refine ⟨n, Nat.pos_of_ne_zero ?_, ⟨e⟩⟩
    rintro rfl
    exact one_ne_zero (e.injective (Subsingleton.elim _ _))
  let v := (placeAbove (K := ℚ) M (Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩)).1
  obtain ⟨n, hn, ⟨e⟩⟩ := charts v
  have : FiniteDimensional M C := Module.finite_of_finrank_pos (by
    rw [finrank_eq_matrix_size M C _ n e]; exact Nat.mul_pos hn hn)
  have := scalarCenter e
  have := simpleOfChart e
  let A : CSA M := { toAlgCat := AlgCat.of M C }
  apply numberFieldBrauerSplitting M A charts
  intro w
  have := Langlands.Global.InfiniteAdeleMatrixChart.isAlgClosed_completion M w
  obtain ⟨m, hm, em⟩ := exists_matrix_chart M C w.Completion
  exact ⟨m, Nat.pos_of_ne_zero hm.out, em⟩

end Langlands.Shimura.PEL.KottwitzPointCount
