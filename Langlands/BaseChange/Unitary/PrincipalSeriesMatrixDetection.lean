import Langlands.BaseChange.Unitary.PrincipalSeriesStrictLevel
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus

/-! # Detection of quotients by a reversing permutation in a matrix model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries Langlands.Group.RelativeWeyl
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
open scoped NNReal

namespace PrincipalSeries.BorelData.MatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {n : ℕ} {S : Type*} {L : S → Type*} [∀ s, Field (L s)] (X : B.MatrixModel n L)

/-- Entries below the diagonal vanish after reindexing an opposite radical element
by the permutation of the given Weyl class. -/
def ReversesOpposite (w : B.W) : Prop :=
  ∀ l ∈ B.opposite, ∀ s i j, j < i → (X.toHom l s).val (X.weylPerm w s i) (X.weylPerm w s j) = 0

theorem conj_opposite_mem_U (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (x : normalizer B.borel.M) (hr : X.ReversesOpposite (QuotientGroup.mk x))
    (l : G) (hl : l ∈ B.opposite) : x.val⁻¹ * l * x.val ∈ B.borel.U := by
  rw [X.mem_U_iff]
  refine (Subgroup.mem_pi _).mpr fun s _ => ?_
  obtain ⟨σ,d,hd⟩ := X.isPiMonomial_of_mem_normalizer x.property s
  have hw := X.weylPerm_mk_of_monomial x s hd
  have hlo := (mem_lowerUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp ((hop _).mp hl) s trivial)
  simp only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,hd]
  rw [monomial_conj_mem_iff (fun e g hg => diagonalUnits_conj_mem_upperUnipotent e hg),
    mem_upperUnipotent_iff]
  constructor
  · intro i j hij
    rw [permutation_conjugate_entry, inv_inv, ← hw]
    exact hr _ hl s i j hij
  · intro i
    rw [permutation_conjugate_entry, inv_inv]
    exact hlo.2 _

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [SigmaCompactSpace G] [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite S]
  [∀ s, TopologicalSpace (L s)] [∀ s, IsTopologicalDivisionRing (L s)] [∀ s, T2Space (L s)]

/-- A reversing class detects every nonzero quotient of the principal series. -/
theorem detectsQuotients (hX : Topology.IsEmbedding X.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ X.toHom g ∈ piLower n L)
    (θ : G ≃ₜ* G) (hθ : ∀ g s, X.toHom (θ g) s = inverseTranspose n (L s) (X.toHom g s))
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U, ∀ a b : (∀ s, GeneralLinear n (L s)),
      a ∈ piUpper n L → (X.toHom x)⁻¹ * a * X.toHom x ∈ piUpper n L →
      b ∈ piUpper n L → (X.toHom x)⁻¹ * b * X.toHom x ∈ piLower n L →
      X.toHom u = a * b → ∃ g, X.toHom g = a)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) (hB : B.IsIwasawa) (hI : B.HasStrictLevel)
    (rep : B.W → B.WeylRepresentative) (he : ∀ w, (rep w).classOf = w)
    (χ : B.UnramifiedCharacter) (w : B.W) (hw : X.ReversesOpposite w) :
    B.DetectsQuotients (B.principalSeries χ) (B.jacquetWeight χ w) := by
  have := X.finite_W
  refine detectsQuotients_of_openCell χ hB hlim hproj (fun v => (rep v).element) he
    (X.bijective_doubleCoset _ he) (fun v _ hh hP => X.conj_mem_U (rep v).element.property hh hP)
    (fun v m => ?_) w (rep w).mem_level (hI.hasCellNeighborhood _ ?_) hI.contractsRadical
  · have hθU : ∀ g, g ∈ B.opposite ↔ θ g ∈ B.borel.U := by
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
      intro a ha
      apply X.injective
      funext s
      rw [hθ, inverseTranspose_of_isDiag ((X.mem_M_iff a).mp ha s), map_inv, Pi.inv_apply]
    exact B.modulus_mul_leviConj_eq_cellModulus_sq (X.le_normalizer_opposite hop)
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ hlim)
      (X.exists_cellDecomposition hX hop hfac) θ hθU hθop hθM hθinv
      (fun _ hx => inv_mul_map_mem_of_inverts θ.toMulEquiv hθinv
        (fun _ hc => X.mem_M_of_mem_centralizer hc) hx) (rep v).element m
  · intro l hl
    apply B.borel.U_le_P
    apply X.conj_opposite_mem_U hop (rep w).element _ l hl
    change X.ReversesOpposite (rep w).classOf
    rwa [he]

end PrincipalSeries.BorelData.MatrixModel

namespace SimilitudeModel.MatrixChart

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) {P : Option (StandardLeviShape C.unitary)}

theorem reversesOpposite_of_reverses (hb : M.PreservesBlocks P)
    (hP : ∀ Q ∈ P, ∀ g, M.hom g ∈ C.standardLevi Q)
    (hop : ∀ g, g ∈ B.opposite ↔ M.model.toHom g ∈ piLower n C.unitary.B)
    (w : B.W) (hw : ∀ e, C.IsPositiveEntry P e → M.model.weylPerm w e.1 e.2.2 < M.model.weylPerm w e.1 e.2.1) :
    M.model.ReversesOpposite w := by
  intro l hl s i j hij
  by_cases h : C.IsPositiveEntry P (s,j,i)
  · have hL := (mem_lowerUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp ((hop _).mp hl) s trivial)
    exact hL.1 _ _ (hw _ h)
  · rw [IsPositiveEntry] at h
    have hn : ¬ ∀ Q ∈ P, (Q.blocks s).coordinateBlock j = (Q.blocks s).coordinateBlock i :=
      fun he => h ⟨hij,he⟩
    push Not at hn
    obtain ⟨Q,hQ,hne⟩ := hn
    rw [M.toHom_eq]
    apply (C.mem_standardLevi_iff_entry Q _).mp (hP _ hQ l)
    rw [hb w Q hQ, hb w Q hQ]
    exact Ne.symm hne

end SimilitudeModel.MatrixChart
end Langlands.BaseChange.Unitary
