import Langlands.Endoscopy.CoTempered.StarBlockAssembly
import Langlands.Endoscopy.Parameter.BlockConjugacy
import Langlands.Endoscopy.Parameter.Diagonal
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Proof of assembly with a common sign -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Matrix Parameter.LocalKind
universe u

namespace StarBlockAssembly
variable {r N : ℕ} {n : Fin r → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N)

private def glue (A : ∀ i, ComplexGL (n i)) : ComplexGL N :=
  Units.map (reindexAlgEquiv ℂ ℂ e).toAlgHom.toMonoidHom (blockDiagonalUnits A)

private theorem continuous_glue : Continuous (glue e) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact (continuous_pi (fun i => Units.continuous_val.comp
      (continuous_apply i))).matrix_blockDiagonal'.matrix_reindex e e
  · exact (continuous_pi (fun i => Units.continuous_coe_inv.comp
      (continuous_apply i))).matrix_blockDiagonal'.matrix_reindex e e

private theorem compact {V : Type u} (f : ∀ i, V → ComplexGL (n i))
    (h : ∀ i, BoundedOnWeil (f i)) : BoundedOnWeil (fun w => glue e (fun i => f i w)) := by
  have hc := (isCompact_univ_pi (s := fun i => closure (Set.range (f i))) h).image
    (continuous_glue e)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨w,rfl⟩
  exact ⟨fun i => f i w,fun i _ => subset_closure ⟨w,rfl⟩,rfl⟩

private def join (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
  reindexAlgEquiv ℂ ℂ e (blockDiagonal' M)

private theorem join_mul (X Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    join e X * join e Y = join e (fun i => X i * Y i) := by
  unfold join
  rw [← map_mul, blockDiagonal'_mul]

private theorem join_transpose (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (join e X)ᵀ = join e (fun i => (X i)ᵀ) := by
  change (reindex e e (blockDiagonal' X))ᵀ = _
  rw [transpose_reindex, blockDiagonal'_transpose]
  rfl

private theorem join_smul (c : ℂ) (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    c • join e X = join e (fun i => c • X i) := by
  change c • join e X = join e (c • X)
  unfold join
  rw [blockDiagonal'_smul, map_smul]

private theorem join_det (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    det (join e X) = ∏ i, det (X i) := by
  change det (reindex e e (blockDiagonal' X)) = _
  rw [det_reindex_self, (blockTriangular_blockDiagonal' X).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_reindex_self (Equiv.sigmaSubtype i)]
  congr 1
  ext a b
  simp [toSquareBlock_def, Equiv.sigmaSubtype, blockDiagonal'_apply_eq]

private theorem combine {Γ : Type u} [Group Γ] (D : ConjugationData Γ) (ε : ℂ)
    (hε : ε = 1 ∨ ε = -1) (ρ : ∀ i, Γ →* ComplexGL (n i)) (π : Γ →* ComplexGL N)
    (he : ∀ z, (π z).val = join e (fun i => (ρ i z).val))
    (hs : ∀ i, HasMatrixParity D (ρ i) ε) : HasMatrixParity D π ε := by
  choose X hi hp using fun i => (hs i).2
  refine ⟨hε,glue e X,?_,?_⟩
  · intro z
    change (π (D.c z)).valᵀ * join e (fun i => (X i).val) * (π z).val =
      join e (fun i => (X i).val)
    rw [he,he,join_transpose,join_mul,join_mul]
    simp_rw [hi]
  · change (join e (fun i => (X i).val))ᵀ = ε • (join e (fun i => (X i).val) * (π D.d).val)
    rw [he,join_transpose,join_mul,join_smul]
    simp_rw [hp]

private theorem trivial {V : Type u} [Group V] [TopologicalSpace V]
    (A : ARep nonarchimedean V N) (ht : TemperedA A) (z : ASource nonarchimedean V) :
    (diagonalL A).val z.1 = A.val z := by
  rcases z with ⟨⟨w,d⟩,a⟩
  change A.val ((w,d),d) = A.val ((w,d),a)
  have h (b : SL₂) : A.val ((w,d),b) = A.val ((w,d),1) := by
    rw [show ((w,d),b) = ((w,d),(1 : SL₂)) * ((1 : V × SL₂),b) by simp,
      map_mul, ht, mul_one]
  exact (h d).trans (h a).symm

end StarBlockAssembly
open StarBlockAssembly

theorem starBlockAssembly : StarBlockAssemblyStatement.{u} := by
  intro direct gram V _ _ r N n D ε hε A ht hp size
  let e : (Σ i, Fin (n i)) ≃ Fin N := Fintype.equivOfCardEq (by simpa using size)
  obtain ⟨Φ,hΦ⟩ := direct (fun i => diagonalL (A i)) e
  let Ψ := Φ.val.comp (MonoidHom.fst _ SL₂)
  have he (z : ASource nonarchimedean V) : (Ψ z).val =
      join e (fun i => ((A i).val z).val) := by
    change (Φ.val z.1).val = _
    rw [hΦ]
    simp_rw [StarBlockAssembly.trivial _ (ht _) z]
    rfl
  have hΨ : IsA Ψ := by
    refine ⟨⟨Φ.property.1,Φ.property.2.1,?_⟩,?_⟩
    · intro i j
      obtain ⟨p,hp⟩ := Φ.property.2.2 i j
      refine ⟨MvPolynomial.rename (fun x => (false,x)) p,fun d a => ?_⟩
      rw [MvPolynomial.eval_rename]
      exact hp d
    · have eq : aWeil Ψ = fun w => glue e (fun i => aWeil (A i).val w) := by
        funext w
        exact Units.ext (he (weilIn nonarchimedean V w,1))
      rw [eq]
      exact StarBlockAssembly.compact e (fun i => aWeil (A i).val) (fun i => (A i).property.2)
  refine ⟨⟨Ψ,hΨ⟩,fun _ => map_one Φ.val,(gram _ D _ Ψ ε).mpr
    (combine e D ε hε (fun i => (A i).val) Ψ he (fun i => (gram _ D _ _ ε).mp (hp i))),?_,?_⟩
  · intro z
    change trace (Ψ z).val = _
    rw [he, ← trace_blockDiagonal']
    exact e.symm.sum_comp (fun i => (blockDiagonal' (fun j => ((A j).val z).val)) i i)
  · intro z
    change det (Ψ z).val = _
    rw [he,join_det]

end Langlands.Endoscopy.CoTempered
