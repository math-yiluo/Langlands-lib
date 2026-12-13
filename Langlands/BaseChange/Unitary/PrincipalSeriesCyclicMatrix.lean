import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicBruhat
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixCells

/-! # Equivariant permutation representatives in a matrix model -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData.MatrixModel

open Langlands.Group.RelativeWeyl
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {n : ℕ} {S : Type v}
  {L : S → Type w} [∀ s, Field (L s)] (X : B.MatrixModel n L)

/-- The entries of every component matrix are idempotent. -/
def IdempotentEntries (g : G) : Prop :=
  ∀ s i j, (X.toHom g s).val i j * (X.toHom g s).val i j = (X.toHom g s).val i j

theorem idempotentEntries_of_permutation (g : G)
    (hg : ∀ s, ∃ π, X.toHom g s = permutation n (L s) π) : X.IdempotentEntries g := by
  intro s i j
  obtain ⟨π, hπ⟩ := hg s
  rw [hπ, permutation_entry]
  split <;> simp

/-- A representative of the same Weyl class as a permutation representative coincides
with it as soon as its matrix entries are idempotent. -/
theorem eq_of_idempotentEntries (x y : normalizer B.borel.M)
    (he : (QuotientGroup.mk x : B.W) = QuotientGroup.mk y)
    (hx : X.IdempotentEntries x) (hy : ∀ s, ∃ π, X.toHom y s = permutation n (L s) π) :
    (x : G) = y := by
  let t := (y : G)⁻¹ * x
  have hxy := QuotientGroup.eq.mp he.symm
  have ht : t ∈ B.borel.M := X.mem_M_of_mem_centralizer hxy
  have heq : (x : G) = y * t := (mul_inv_cancel_left _ _).symm
  apply X.injective
  funext s
  obtain ⟨π, hπ⟩ := hy s
  obtain ⟨a, ha⟩ := X.exists_diagonalUnits ht s
  have hm : X.toHom x s = permutation n (L s) π * Iwasawa.diagonalUnits a := by
    rw [heq, map_mul, Pi.mul_apply, hπ, ha]
  have ha1 (j : Fin n) : a j = 1 := by
    have hi := hx s (π j) j
    simp only [hm, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal,
      permutation_entry, ite_true, one_mul] at hi
    exact Units.ext (mul_left_cancel₀ (a j).ne_zero (by rw [Units.val_one, mul_one]; exact hi))
  rw [hm, hπ, show a = 1 from funext ha1, map_one, mul_one]

variable {X}

/-- The inverse-transpose criterion for the cyclic grading when the generator preserves
idempotent entries and permutation representatives exist. -/
theorem hasCanonicalGrading_of_inverseTranspose [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite S]
    [∀ s, TopologicalSpace (L s)] [∀ s, IsTopologicalDivisionRing (L s)] [∀ s, T2Space (L s)]
    (X : B.MatrixModel n L) (hX : Topology.IsEmbedding X.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (θ : G ≃ₜ* G) (hθ : ∀ g s, X.toHom (θ g) s = inverseTranspose n (L s) (X.toHom g s))
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U, ∀ a b : (∀ s, GeneralLinear n (L s)),
      a ∈ piUpper n L → (X.toHom x)⁻¹ * a * X.toHom x ∈ piUpper n L →
      b ∈ piUpper n L → (X.toHom x)⁻¹ * b * X.toHom x ∈ piLower n L →
      X.toHom u = a * b → ∃ g, X.toHom g = a)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) :
    ∀ (σ : CyclicBorelAction B), Continuous σ.automorphism → B.IsIwasawa →
      σ.weyl = weylMulAut σ.automorphism B.borel.M σ.preserves_torus →
      (∀ g, X.IdempotentEntries g → X.IdempotentEntries (σ.automorphism g)) →
      ∀ rep : B.W → normalizer B.borel.M, (∀ a, (QuotientGroup.mk (rep a) : B.W) = a) →
        (∀ a s, ∃ π, X.toHom (rep a) s = permutation n (L s) π) → σ.HasCanonicalGrading := by
  intro σ hc hIw hweyl hentry rep hrep hperm
  have hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hop, hop, Subgroup.mem_pi, Subgroup.mem_pi]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    obtain ⟨a, ha⟩ := X.exists_diagonalUnits hm s
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, ha]
    constructor
    · exact diagonalUnits_conj_mem_lowerUnipotent a
    · intro h'
      have h'' := diagonalUnits_conj_mem_lowerUnipotent a⁻¹ h'
      rw [map_inv, inv_inv] at h''
      convert h'' using 1
      group
  have hθU : ∀ g, g ∈ B.opposite ↔ θ g ∈ B.borel.U := by
    intro g
    rw [hop, X.mem_U_iff, Subgroup.mem_pi, Subgroup.mem_pi]
    simp only [hθ, inverseTranspose_mem_upperUnipotent_iff]
  have hθop : ∀ g, g ∈ B.borel.U ↔ θ g ∈ B.opposite := by
    intro g
    rw [hop, X.mem_U_iff, Subgroup.mem_pi, Subgroup.mem_pi]
    simp only [hθ, inverseTranspose_mem_lowerUnipotent_iff]
  have hθM : ∀ g, g ∈ B.borel.M ↔ θ g ∈ B.borel.M := by
    intro g
    rw [X.mem_M_iff, X.mem_M_iff]
    simp only [hθ, isDiag_inverseTranspose_iff]
  have hθinv : ∀ m ∈ B.borel.M, θ m = m⁻¹ := by
    intro m hm
    apply X.injective
    funext s
    rw [hθ, inverseTranspose_of_isDiag ((X.mem_M_iff m).mp hm s), map_inv, Pi.inv_apply]
  have hθx : ∀ x ∈ normalizer B.borel.M, x⁻¹ * θ x ∈ B.borel.M := fun x hx =>
    inv_mul_map_mem_of_inverts θ.toMulEquiv hθinv (fun c hc => X.mem_M_of_mem_centralizer hc) hx
  have := X.finite_W
  refine σ.hasCanonicalGrading_of_bruhat hc hIw hlim hproj rep hrep ?_
    (X.bijective_doubleCoset rep hrep)
    (fun a h hh hP => X.conj_mem_U (rep a).property hh hP) (fun a l => ?_)
  · intro a
    apply X.eq_of_idempotentEntries
      (normalizerMulAut σ.automorphism B.borel.M σ.preserves_torus (rep a)) (rep (σ.weyl a))
    · rw [hrep, hweyl, ← weylMulAut_mk, hrep]
    · exact hentry _ (X.idempotentEntries_of_permutation _ (hperm a))
    · exact hperm _
  · exact B.modulus_mul_leviConj_eq_cellModulus_sq hMop
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ hlim)
      (X.exists_cellDecomposition hX hop hfac) θ hθU hθop hθM hθinv hθx (rep a) l

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData.MatrixModel
