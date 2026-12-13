import Langlands.Algebra.ScalarExtensionFactors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The matrix commutant in scalar coordinates -/

noncomputable section

namespace Langlands.LinearAlgebra

open Polynomial Matrix Module Langlands.Algebra

variable {K : Type*} [Field K] {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] {d : ι → ℕ} {r : ℕ}

set_option quotPrecheck false in
local notation "W" => (∀ i, Fin (d i) → L i)
local notation "Mat" => Matrix (Fin r) (Fin r) K

private theorem factor_linear (f : End K W) (x : ∀ i, L i)
    (hx : Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)))
    (hf : ∀ v, f (fun i => x i • v i) = (fun i => x i • f v i)) :
    ∃ B : MatrixProduct L d, ∀ v i, f v i = B i *ᵥ v i := by
  classical
  have h (a : ∀ i, L i) (v : W) : f (fun i => a i • v i) = (fun i => a i • f v i) := by
    obtain ⟨p, rfl⟩ := hx a
    induction p using Polynomial.induction_on with
    | C c =>
      simp only [aeval_pi_apply₂, aeval_C, algebraMap_smul]
      exact map_smul f c v
    | add p q hp hq =>
      simp only [map_add, Pi.add_apply, add_smul]
      exact (map_add f (fun i => aeval x p i • v i) (fun i => aeval x q i • v i)).trans
        (congrArg₂ (· + ·) hp hq)
    | monomial n c ih =>
      rw [mul_comm, pow_succ', mul_assoc, mul_comm (X ^ n) (C c), map_mul, aeval_X]
      simp only [Pi.mul_apply, mul_smul]
      rw [hf, ih]
  have hs (i : ι) (c : L i) (v : W) : f (Pi.single i (c • v i)) i = c • f v i := by
    have he := congrFun (h (Pi.single i c) v) i
    rw [Pi.single_eq_same] at he
    rw [← he]
    apply congrArg (fun w : W => f w i)
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  let g (i : ι) : End (L i) (Fin (d i) → L i) :=
    { toFun := fun v => f (Pi.single i v) i
      map_add' := fun v w => by rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c v => by simpa using hs i c (Pi.single i v) }
  refine ⟨fun i => LinearMap.toMatrix' (g i), fun v i => ?_⟩
  change f v i = Matrix.toLin' (LinearMap.toMatrix' (g i)) (v i)
  rw [Matrix.toLin'_toMatrix']
  change f v i = f (Pi.single i (v i)) i
  simpa only [one_smul] using (hs i 1 v).symm

private def productAction (K : Type*) [Field K] [∀ i, Algebra K (L i)] :
    MatrixProduct L d →ₐ[K] End K W where
  toFun B := LinearMap.piMap fun i => (B i).toLin'.restrictScalars K
  map_zero' := by
    apply LinearMap.ext
    intro v
    funext i
    exact Matrix.zero_mulVec (v i)
  map_add' B C := by
    apply LinearMap.ext
    intro v
    funext i
    exact Matrix.add_mulVec (B i) (C i) (v i)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    exact Matrix.one_mulVec (v i)
  map_mul' B C := by
    apply LinearMap.ext
    intro v
    funext i
    exact (Matrix.mulVec_mulVec (v i) (B i) (C i)).symm
  commutes' c := by
    apply LinearMap.ext
    intro v
    funext i
    change (algebraMap K (MatrixProduct L d) c) i *ᵥ v i = c • v i
    rw [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec]

/-- The commutant of multiplication by a generating tuple, in the given ambient coordinates. -/
def ScalarCoordinateCentralizer (K : Type*) [Field K] (ι : Type*) (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] (d : ι → ℕ) (r : ℕ) : Prop :=
  ∀ (T : Matrix (Fin r) (Fin r) K) (x : ∀ i, L i)
    (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i),
    Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)) →
    (∀ v i, e (T *ᵥ v) i = x i • e v i) →
    ∃ g : Subalgebra.centralizer K {T} ≃ₐ[K] MatrixProduct L d,
      ∀ (B : Subalgebra.centralizer K {T}) v i, e ((B : Matrix (Fin r) (Fin r) K) *ᵥ v) i = g B i *ᵥ e v i

theorem scalarCoordinateCentralizer : ScalarCoordinateCentralizer K ι L d r := by
  classical
  intro T x e hx he
  let ψ := Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv K)
  let φ : MatrixProduct L d →ₐ[K] Mat := ψ.symm.toAlgHom.comp (productAction (L := L) (d := d) K)
  have hφ (B : MatrixProduct L d) (v : Fin r → K) (i : ι) :
      e (φ B *ᵥ v) i = B i *ᵥ e v i := by
    have h : ψ (φ B) = productAction K B := ψ.apply_symm_apply _
    have h' := congrArg (fun z : End K W => z (e v) i) h
    change e (φ B *ᵥ e.symm (e v)) i = B i *ᵥ e v i at h'
    rwa [e.symm_apply_apply] at h'
  have hc (B : MatrixProduct L d) : φ B ∈ Subalgebra.centralizer K {T} := by
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply e.injective
    funext i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, hφ, hφ, he, Matrix.mulVec_smul]
  let g := φ.codRestrict (Subalgebra.centralizer K {T}) hc
  have hi : Function.Injective g := by
    intro B C h
    have heq : φ B = φ C := congrArg Subtype.val h
    funext i
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    obtain ⟨v, hv⟩ := e.surjective (Pi.single i w)
    have hv' : e v i = w := by rw [hv, Pi.single_eq_same]
    rw [← hv', ← hφ, ← hφ, heq]
  have hs : Function.Surjective g := by
    intro A
    have hA := A.property
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hA
    have hf (w : W) : ψ A.val (fun i => x i • w i) = (fun i => x i • ψ A.val w i) := by
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [← show e (T *ᵥ v) = _ from funext (he v)]
      change e (A.val *ᵥ e.symm (e (T *ᵥ v))) = (fun i => x i • e (A.val *ᵥ e.symm (e v)) i)
      rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.mulVec_mulVec, ← hA,
        ← Matrix.mulVec_mulVec]
      exact funext (he _)
    obtain ⟨B, hB⟩ := factor_linear (ψ A.val) x hx hf
    refine ⟨B, Subtype.ext ?_⟩
    change φ B = A.val
    apply ψ.injective
    rw [show ψ (φ B) = productAction K B from ψ.apply_symm_apply _]
    exact LinearMap.ext fun v => funext fun i => (hB v i).symm
  let a := AlgEquiv.ofBijective g ⟨hi, hs⟩
  refine ⟨a.symm, fun B v i => ?_⟩
  have heq : φ (a.symm B) = B.val := congrArg Subtype.val (a.apply_symm_apply B)
  rw [← heq, hφ]

end Langlands.LinearAlgebra
