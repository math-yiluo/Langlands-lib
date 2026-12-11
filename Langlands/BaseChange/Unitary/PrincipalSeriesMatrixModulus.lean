import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningCovariance
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixCells
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixTopology
import Langlands.BaseChange.Unitary.PrincipalSeriesUnitaryComponents
import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology

/-!
# The modulus identity of intertwining radicals in matrix models

For Borel data with a matrix model in which `Ū` is the preimage of the lower unipotent
elements, the torus normalizes `Ū` (`MatrixModel.le_normalizer_opposite`). If moreover an
automorphism acts as the inverse transpose and the factors of the Bruhat-cell factorizations
come from the group, then for every Weyl representative `n` and every `m ∈ M`
`δ_B^{1/2}(n⁻¹ m n) · δ_{U ∩ n Ū n⁻¹}(m) = δ_B^{1/2}(m)`
(`MatrixModel.halfModulus_leviConj_mul_radicalModulus_of_inverseTranspose`).

For the principal-series Borel data of the similitude group (with `2` a unit in the multiplier
algebra) this gives the modulus identity, and the Iwasawa decomposition `G = B K` together
with the integrality of the torus part of an integral element of `B` gives `IsIwasawa`
(`SimilitudeModel.principalSeriesBorel_isIwasawa`).
-/

set_option autoImplicit false

noncomputable section

open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

universe u v w

namespace BorelData

/-- The Levi projection of the semidirect decomposition `P = M ⋉ U` is the Levi part of the
factorization `p = u m`. -/
theorem decomposition_projection_eq {G : Type u} [Group G] [TopologicalSpace G]
    (B : BorelData G) (p : B.borel.P) :
    B.decomposition.projection p = B.borel.projection p := by
  rw [B.decomposition.projection_eq_iff, B.borel.projection_apply]
  rw [← B.borel.decomposition_val p]
  set u := (B.borel.decomposition p).1
  set m := (B.borel.decomposition p).2
  have hconj := (Subgroup.mem_normalizer_iff.mp (B.borel.normalizes (inv_mem m.2)) (u : G)).mp
    u.2
  rw [inv_inv] at hconj
  simpa only [mul_assoc] using hconj

namespace MatrixModel

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {n : ℕ} {S : Type v}
  {L : S → Type w} [∀ s, Field (L s)]

/-- In a matrix model with `Ū` the preimage of the lower unipotent elements, the torus
normalizes `Ū`. -/
theorem le_normalizer_opposite (X : B.MatrixModel n L)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L) :
    B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G) := by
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

/-- **The modulus identity of intertwining radicals in a matrix model.** Under the
hypotheses of `jacquetStatement_of_inverseTranspose` on the matrix model, for every Weyl
representative `n` and every `m ∈ M`,
`δ_B^{1/2}(n⁻¹ m n) · δ_{U ∩ n Ū n⁻¹}(m) = δ_B^{1/2}(m)`. -/
theorem halfModulus_leviConj_mul_radicalModulus_of_inverseTranspose [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    [∀ s, TopologicalSpace (L s)] [∀ s, IsTopologicalDivisionRing (L s)] [∀ s, T2Space (L s)]
    (X : B.MatrixModel n L) (hX : Topology.IsEmbedding X.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (θ : G ≃ₜ* G) (hθ : ∀ g s, X.toHom (θ g) s = inverseTranspose n (L s) (X.toHom g s))
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U, ∀ a b : (∀ s, GeneralLinear n (L s)),
      a ∈ piUpper n L → (X.toHom x)⁻¹ * a * X.toHom x ∈ piUpper n L →
      b ∈ piUpper n L → (X.toHom x)⁻¹ * b * X.toHom x ∈ piLower n L →
      X.toHom u = a * b → ∃ g, X.toHom g = a)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (m : B.borel.M) :
    (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m := by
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
  exact B.halfModulus_leviConj_mul_radicalModulus hMop
    (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ hlim)
    (X.exists_cellDecomposition hX hop hfac) θ hθU hθop hθM hθinv hθx s m

end MatrixModel

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open Langlands.GeneralLinear

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The torus of the similitude group normalizes the opposite radical. -/
theorem principalSeriesBorel_le_normalizer_opposite (h2 : IsUnit (2 : S)) :
    C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G) :=
  (C.principalSeriesMatrixModel h2).le_normalizer_opposite C.mem_oppositeRadical_iff

/-- **The modulus identity of intertwining radicals of the similitude group.** -/
theorem principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus (h2 : IsUnit (2 : S))
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (s : C.principalSeriesBorel.WeylRepresentative) (m : C.principalSeriesBorel.borel.M) :
    (C.principalSeriesBorel.borel.halfModulus (C.principalSeriesBorel.leviConj s.element m) :
        ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) =
      C.principalSeriesBorel.borel.halfModulus m :=
  (C.principalSeriesMatrixModel h2).halfModulus_leviConj_mul_radicalModulus_of_inverseTranspose
    C.isClosedEmbedding_toPi.isEmbedding C.mem_oppositeRadical_iff
    C.inverseTransposeContinuousAut (fun g w => congrFun (C.toPi_inverseTransposeFun g) w)
    (fun x _ u hu a b ha ha' hb hb' hab =>
      (C.exists_toPi_eq_of_factorization x u hu a b ha ha' hb hb' hab).imp fun _ hg => hg.1)
    (C.principalSeriesBorel_isLimitOfCompactSubgroups h2) hMop s m

/-- **The Iwasawa property of the similitude group.** Every element is `p k` with `p` in the
Borel and `k` hyperspecial, and the torus part of an integral element of the Borel is
integral. -/
theorem principalSeriesBorel_isIwasawa (h2 : IsUnit (2 : S)) :
    C.principalSeriesBorel.IsIwasawa where
  exists_mul_mem g := C.exists_mul_mem_B g
  projection_mem p hp := by
    have hp' : (p : C.G) ∈ C.K.subgroup := hp
    change _ ∈ C.K.subgroup
    rw [C.mem_K_iff_integralMatrices] at hp' ⊢
    intro w
    have hpw := hp' w
    rw [mem_integralMatrices_iff] at hpw ⊢
    have h1 := (C.principalSeriesMatrixModel h2).toHom_projection_val p w
    have h1' := (C.principalSeriesMatrixModel h2).toHom_projection_inv_val p w
    rw [PrincipalSeries.BorelData.decomposition_projection_eq] at h1 h1'
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have e : (C.toPi ((C.principalSeriesBorel.borel.projection p :
          C.principalSeriesBorel.borel.M) : C.G) w).val i j =
          Matrix.diagonal (fun i => (C.toPi (p : C.G) w).val i i) i j :=
        congrFun (congrFun h1 i) j
      rw [e, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        exact hpw.1 i i
      · exact zero_mem _
    · have e : ((C.toPi ((C.principalSeriesBorel.borel.projection p :
          C.principalSeriesBorel.borel.M) : C.G) w)⁻¹).val i j =
          Matrix.diagonal (fun i => ((C.toPi (p : C.G) w)⁻¹).val i i) i j :=
        congrFun (congrFun h1' i) j
      rw [e, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        exact hpw.2 i i
      · exact zero_mem _

end Langlands.BaseChange.Unitary.SimilitudeModel
