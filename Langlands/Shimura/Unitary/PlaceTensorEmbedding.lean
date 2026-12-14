import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.LinearAlgebra.MonogenicEmbeddingConjugacy
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Restriction of embeddings to a completed factor -/

noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial Module
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.PlaceTensor
open Langlands.Global.AdelicFunctoriality

variable {F K S A : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [CommRing S] [Algebra F S] [Algebra K S] [IsScalarTower F K S]
  [Ring A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
  {𝔭 : HeightOneSpectrum (𝓞 F)}

local notation "L" => 𝔭.adicCompletion F
local notation "Kw[" w "]" => adicCompletion K (Subtype.val w)

/-- An algebra map on the completed tensors taking the two copies of the centre to one another. -/
structure CenterMap (𝔭 : HeightOneSpectrum (𝓞 F)) (K S A : Type)
    [Field K] [NumberField K] [Algebra F K]
    [CommRing S] [Algebra F S] [Algebra K S] [IsScalarTower F K S]
    [Ring A] [Algebra F A] [Algebra K A] [IsScalarTower F K A] where
  hom : (𝔭.adicCompletion F ⊗[F] S) →ₐ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] A)
  center : ∀ k : K, hom (1 ⊗ₜ[F] algebraMap K S k) = 1 ⊗ₜ[F] algebraMap K A k

namespace CenterMap
variable (f : CenterMap 𝔭 K S A) (w : FinitePlacesAbove K 𝔭)

/-- The induced map of the original source algebra into a completed factor. -/
def component : S →ₐ[K] (Kw[w] ⊗[K] A) where
  toRingHom := (Pi.evalRingHom _ w).comp ((placeTensorEquiv (K := K) 𝔭 A).toRingHom.comp
    (f.hom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom))
  commutes' k := by
    change placeTensorEquiv 𝔭 A (f.hom (1 ⊗ₜ[F] algebraMap K S k)) w = _
    rw [f.center,placeTensorEquiv_tmul,map_one]
    exact Algebra.TensorProduct.includeRight.commutes k

/-- Scalar extension of the component to the local field. -/
def localMap : Kw[w] ⊗[K] S →ₐ[Kw[w]] Kw[w] ⊗[K] A :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (f.component w)
    (fun x y => Algebra.commutes x (f.component w y))

theorem localMap_one_tmul (s : S) : f.localMap w (1 ⊗ₜ[K] s) =
    placeTensorEquiv 𝔭 A (f.hom (1 ⊗ₜ[F] s)) w := by
  erw [localMap,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

theorem localMap_apply (z : L ⊗[F] S) :
    f.localMap w (placeTensorEquiv 𝔭 S z w) = placeTensorEquiv 𝔭 A (f.hom z) w := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply,hx,hy]
  | tmul x s =>
    have he : x ⊗ₜ[F] s = algebraMap L (L ⊗[F] S) x * (1 ⊗ₜ[F] s) := by
      rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul]
      simp
    rw [he,map_mul,map_mul,AlgHom.commutes,map_mul,Pi.mul_apply,Pi.mul_apply,map_mul,
      placeTensorEquiv_tmul,map_one,localMap_one_tmul,Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply,
      placeTensorEquiv_tmul,placeTensorEquiv_tmul]
    congr 1
    exact (f.localMap w).commutes (FiniteExtension.completionMap 𝔭 w.1 x)

theorem localMap_injective (hf : Function.Injective f.hom) : Function.Injective (f.localMap w) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let e := placeTensorEquiv (K := K) 𝔭 S
  let y := e.symm (Pi.single w x)
  have he : placeTensorEquiv (K := K) 𝔭 S y = Pi.single w x := e.apply_symm_apply _
  have hy : y = 0 := by
    apply hf
    rw [map_zero]
    apply (placeTensorEquiv (K := K) 𝔭 A).injective
    funext v
    rw [← localMap_apply,he,map_zero,Pi.zero_apply]
    by_cases h : v = w
    · subst v; simpa using hx
    · rw [Pi.single_eq_of_ne h,map_zero]
  simpa [hy] using (congrFun he w).symm

end CenterMap

section Polynomial

private theorem matrix_minpoly_eq {R : Type} [Field R] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) R) (hs : M.charpoly.Separable) :
    minpoly R M = M.charpoly := by
  let Ω := AlgebraicClosure R
  let φ : R →+* Ω := algebraMap R Ω
  let N := M.map φ
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) M)
  have hann : aeval N ((minpoly R M).map φ) = 0 := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId R Ω)) M (minpoly R M)).trans
      (by rw [minpoly.aeval,map_zero])
  have hle : (M.charpoly.map φ).roots ≤ ((minpoly R M).map φ).roots := by
    apply (Multiset.le_iff_subset (nodup_roots hs.map)).2
    intro x hx
    have hr : N.charpoly.IsRoot x := by
      rw [show N = M.map φ from rfl,Matrix.charpoly_map]
      exact (mem_roots (M.charpoly_monic.map φ).ne_zero).mp hx
    have hmem := spectrum.subset_polynomial_aeval N ((minpoly R M).map φ)
      ⟨x,Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr,rfl⟩
    rw [hann,spectrum.zero_eq] at hmem
    exact (mem_roots (hm.map φ).ne_zero).mpr hmem
  apply Polynomial.eq_of_monic_of_associated hm M.charpoly_monic
  refine associated_of_dvd_dvd (Matrix.minpoly_dvd_charpoly M) ((Polynomial.map_dvd_map' φ).mp ?_)
  rw [(IsAlgClosed.splits (M.charpoly.map φ)).eq_prod_roots_of_monic (M.charpoly_monic.map φ)]
  exact (Multiset.prod_X_sub_C_dvd_iff_le_roots (hm.map φ).ne_zero _).mpr hle

variable [FiniteDimensional K S] {n : ℕ} [NeZero n]

/-- The matrix of a generator in one completed factor. -/
def CenterMap.matrix (f : CenterMap 𝔭 K S A) {m : ℕ}
    (w : FinitePlacesAbove K 𝔭) (c : (Kw[w] ⊗[K] A) ≃ₐ[Kw[w]] Matrix (Fin m) (Fin m) Kw[w])
    (s : S) : Matrix (Fin m) (Fin m) Kw[w] :=
  c (placeTensorEquiv 𝔭 A (f.hom (1 ⊗ₜ[F] s)) w)

theorem CenterMap.regular_degree (f : CenterMap 𝔭 K S A) (hf : Function.Injective f.hom)
    (w : FinitePlacesAbove K 𝔭) (c : (Kw[w] ⊗[K] A) ≃ₐ[Kw[w]] Matrix (Fin n) (Fin n) Kw[w])
    (s : S) (hs : Algebra.adjoin K {s} = ⊤) (hr : (f.matrix w c s).charpoly.Separable) :
    finrank K S = n := by
  let g := c.toAlgHom.comp (f.localMap w)
  have hg : Function.Injective g := c.injective.comp (f.localMap_injective w hf)
  have he : g (1 ⊗ₜ[K] s) = f.matrix w c s := by
    rw [show g = c.toAlgHom.comp (f.localMap w) from rfl,AlgHom.comp_apply,f.localMap_one_tmul]
    rfl
  have hd := natDegree_minpoly_of_adjoin_eq_top (adjoin_tmul_eq_top («L» := Kw[w]) hs)
  rw [← minpoly.algHom_eq g hg,he,matrix_minpoly_eq _ hr,Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin,Module.finrank_baseChange] at hd
  exact hd.symm

omit [NeZero n] in
theorem CenterMap.charpoly_eq (f : CenterMap 𝔭 K S A) (hf : Function.Injective f.hom)
    (w : FinitePlacesAbove K 𝔭) (c : (Kw[w] ⊗[K] A) ≃ₐ[Kw[w]] Matrix (Fin n) (Fin n) Kw[w])
    (s : S) (hs : Algebra.adjoin K {s} = ⊤) (hd : finrank K S = n) :
    (f.matrix w c s).charpoly = (minpoly K s).map (algebraMap K Kw[w]) := by
  rw [matrix,← f.localMap_one_tmul]
  exact charpoly_tmul_eq_map_minpoly hs hd (c.toAlgHom.comp (f.localMap w))
    (c.injective.comp (f.localMap_injective w hf))

end Polynomial
end Langlands.Shimura.PlaceTensor
