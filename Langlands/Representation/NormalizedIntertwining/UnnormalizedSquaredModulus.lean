import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData
import Langlands.Representation.Plancherel.StandardIntertwiningModulus
import Langlands.Representation.Geometric.IntersectionLeviModulusBalance
import Langlands.Group.GL.UpperCorrectionHaar

/-!
# The squared-modulus identity for the standard intertwining integral of block inductions

For the block parabolic `P = M U` of a block shape `B` of `N` and the conjugate parabolic
`P' = w_σ⁻¹ P_{σB} w_σ = M U'`, this module proves the Library's premise
`Plancherel.StandardIntertwining.SquaredModulusCompatibility`: for `m ∈ M`,
`δ_U(m) δ_{U'}(m) = δ_{U ∩ U'}(m)²`. Both sides are characters of `M`, so it suffices to
compare them on diagonal matrices, where all three moduli are explicit products of root
quotients `|t_a| / |t_b|`. See the paired Markdown.
-/

noncomputable section

open Langlands.Aubert.General Langlands.Aubert.General.CorrectedFiltration
open scoped NNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Geometric.DiagonalCharacter

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-! ### The canonical topology of `F` as local instances -/

local instance squaredModulusFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance squaredModulusFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance squaredModulusFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance squaredModulusFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance squaredModulusFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance squaredModulusGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance squaredModulusGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n
local instance squaredModulusCharZero : CharZero F.Carrier :=
  charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective

/-! ### Transport of closed-normalizer characters along equal subgroups -/

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G]

omit [LocallyCompactSpace G] in
/-- Equal closed subgroups have the same normalizer modulus at the same element. -/
theorem closedNormalizerCharacter_congr [LocallyCompactSpace G] {Z H : Subgroup G}
    (e : Z = H) (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G))
    (d : Subgroup.normalizer (Z : Set G)) (d' : Subgroup.normalizer (H : Set G))
    (hd : (d : G) = d') :
    HaarModulus.closedNormalizerCharacter Z hZ d =
      HaarModulus.closedNormalizerCharacter H hH d' := by
  subst e
  have : d = d' := Subtype.ext hd
  subst this
  rfl

end Transport

/-! ### Characters of the block Levi are detected on diagonal matrices -/

section Characters

variable {N : ℕ} (B : BlockShape N)

/-- Two positive characters of the block Levi `M` agreeing on all diagonal matrices agree. -/
theorem leviCharacter_eq_of_diagonal (χ ψ : B.leviSubgroup F.Carrier →* ℝ≥0ˣ)
    (hd : ∀ t : ∀ i, Fin (B.size i) → F.Carrierˣ,
      χ (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))) =
        ψ (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))))
    (m : B.leviSubgroup F.Carrier) : χ m = ψ m := by
  let η := χ / ψ
  let e := B.leviEquiv F.Carrier
  let ξ := Jacquet.complexCharacter (η.comp e.toMonoidHom)
  have hξ : ∀ g : B.Levi F.Carrier, ξ g = 1 := by
    apply character_pi_GL B.size
    intro t
    have heq : η (e (fun i => diagonalUnit (t i))) = 1 := div_eq_one.mpr (hd t)
    change (Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom)
      (η (e (fun i => diagonalUnit (t i)))) = 1
    rw [heq, map_one]
  have hone := congrArg Units.val (hξ (e.symm m))
  change ((((η (e (e.symm m)) : ℝ≥0) : ℝ) : ℂ)) = 1 at hone
  rw [e.apply_symm_apply] at hone
  exact div_eq_one.mp (Units.ext (NNReal.coe_eq_one.mp (Complex.ofReal_eq_one.mp hone)))

/-- The coordinates `a ↦ t_{i}(k)` of the diagonal of `(diag(t_1), …, diag(t_m))`, where
`a` is position `k` of block `i`. -/
def diagonalCoordinates (t : ∀ i, Fin (B.size i) → F.Carrierˣ) (a : Fin N) : F.Carrierˣ :=
  t (B.indexEquiv.symm a).1 (B.indexEquiv.symm a).2

theorem leviEquiv_diagonal_val (t : ∀ i, Fin (B.size i) → F.Carrierˣ) :
    (((B.leviEquiv F.Carrier (fun i => diagonalUnit (t i)) : GeneralLinear N F.Carrier)) :
        Matrix (Fin N) (Fin N) F.Carrier) =
      Matrix.diagonal (fun a => (diagonalCoordinates F B t a : F.Carrier)) :=
  leviEmbedding_diagonalUnit B t

end Characters

/-! ### The three moduli on diagonal matrices -/

section Moduli

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The coordinate permutation `τ` moves block `j` of `B` onto block `σ j` of `σB`. -/
theorem blockIndex_blockPermutation_inv (a : Fin N) :
    blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ a) = σ (blockIndex B a) :=
  CuspidalSupport.blockIndex_blockPermutation B σ⁻¹ a

/-- The modulus `δ_U` of the block Levi `M` on the radical `U` of the block parabolic. -/
def sourceLeviModulus : B.leviSubgroup F.Carrier →* ℝ≥0ˣ :=
  HaarModulus.closedRestrictCharacter (B.unipotentSubgroup F.Carrier)
    (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
    B.generalSemidirectDecomposition.levi_le_normalizer

/-- The modulus `m ↦ δ_{U_{σB}}(w_σ m w_σ⁻¹)` of `M`, transported from the Levi of `σB`. -/
def targetLeviModulus : B.leviSubgroup F.Carrier →* ℝ≥0ˣ :=
  (HaarModulus.closedRestrictCharacter ((permutedShape B σ).unipotentSubgroup F.Carrier)
    ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
    ((permutedShape B σ).leviSubgroup F.Carrier)
    (permutedShape B σ).generalSemidirectDecomposition.levi_le_normalizer).comp
      (conjugationEquiv (weylRepresentative B σ)⁻¹
        (leviSubgroup_conj_iff F B σ)).toMulEquiv.toMonoidHom

/-- The modulus of `M` on `U ∩ U' = {x ∈ U : w_σ x w_σ⁻¹ ∈ U_{σB}}`. -/
def intersectionLeviModulus : B.leviSubgroup F.Carrier →* ℝ≥0ˣ :=
  HaarModulus.closedRestrictCharacter
    (orbitUnipotentIntersection (B.unipotentSubgroup F.Carrier)
      ((permutedShape B σ).unipotentSubgroup F.Carrier) (weylRepresentative B σ)⁻¹)
    (isClosed_orbitUnipotentIntersection (B.isClosed_unipotentSubgroup F.Carrier)
      ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier) _)
    (B.leviSubgroup F.Carrier)
    (levi_le_normalizer_orbitUnipotentIntersection B.generalSemidirectDecomposition
      (permutedShape B σ).generalSemidirectDecomposition _ (leviSubgroup_conj_iff F B σ))

/-- The source modulus `δ_U` on a diagonal matrix. -/
theorem sourceModulus_diagonal (t : ∀ i, Fin (B.size i) → F.Carrierˣ) :
    sourceLeviModulus F B (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))) =
      ∏ ab : {ab : Fin N × Fin N // blockIndex B ab.1 < blockIndex B ab.2},
        F.canonicalTopologicalData.normalizedAbsUnits (diagonalCoordinates F B t ab.1.1) /
          F.canonicalTopologicalData.normalizedAbsUnits (diagonalCoordinates F B t ab.1.2) := by
  unfold sourceLeviModulus
  rw [B.generalLeviModulus_eq (F.canonicalTopologicalData.leviModulus B)
    (Parabolic.generalLinearModulusCompatibility F F.canonicalTopologicalData B)]
  change F.canonicalTopologicalData.leviModulus B ((B.leviEquiv F.Carrier).symm
    (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i)))) = _
  rw [MulEquiv.symm_apply_apply]
  exact leviModulus_of_diagonal F.canonicalTopologicalData B _ _ (leviEmbedding_diagonalUnit B t)

/-- Conjugation by `w_σ` of a diagonal matrix permutes its diagonal entries. -/
theorem weylRepresentative_conj_diagonal (t : ∀ i, Fin (B.size i) → F.Carrierˣ) :
    ((weylRepresentative B σ * (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i)) :
        GeneralLinear N F.Carrier) * (weylRepresentative B σ)⁻¹ : GeneralLinear N F.Carrier) :
        Matrix (Fin N) (Fin N) F.Carrier) =
      Matrix.diagonal (fun a =>
        (diagonalCoordinates F B t ((B.blockPermutation σ⁻¹).symm a) : F.Carrier)) := by
  set τ := B.blockPermutation σ⁻¹ with hτ
  set m : GeneralLinear N F.Carrier :=
    (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))).val with hm_def
  have hm : (m : Matrix (Fin N) (Fin N) F.Carrier) =
      Matrix.diagonal (fun a => (diagonalCoordinates F B t a : F.Carrier)) :=
    leviEquiv_diagonal_val F B t
  have hS : titsSign F τ * m * (titsSign F τ)⁻¹ = m := by
    apply Units.ext
    change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) *
        (m : Matrix (Fin N) (Fin N) F.Carrier) *
        Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) = m
    rw [hm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    have hsq : ((-1 : F.Carrier) ^ titsExponent τ j) * (-1 : F.Carrier) ^ titsExponent τ j = 1 := by
      rw [← mul_pow]
      simp
    calc (-1 : F.Carrier) ^ titsExponent τ j * (diagonalCoordinates F B t j : F.Carrier) *
          (-1 : F.Carrier) ^ titsExponent τ j =
        (diagonalCoordinates F B t j : F.Carrier) *
          ((-1 : F.Carrier) ^ titsExponent τ j * (-1 : F.Carrier) ^ titsExponent τ j) := by ring
      _ = _ := by rw [hsq, mul_one]
  have hw : weylRepresentative B σ * m * (weylRepresentative B σ)⁻¹ =
      permutation N F.Carrier τ * m * (permutation N F.Carrier τ)⁻¹ := by
    calc weylRepresentative B σ * m * (weylRepresentative B σ)⁻¹ =
        permutation N F.Carrier τ * (titsSign F τ * m * (titsSign F τ)⁻¹) *
          (permutation N F.Carrier τ)⁻¹ := by
          change titsLift F τ * m * (titsLift F τ)⁻¹ = _
          unfold titsLift
          group
      _ = _ := by rw [hS]
  rw [hw]
  ext a b
  rw [permutation_conjugate_entry, hm]
  simp only [Matrix.diagonal_apply, Equiv.Perm.inv_def, EmbeddingLike.apply_eq_iff_eq]

/-- The target modulus `δ_{U_{σB}}` at `w_σ m w_σ⁻¹` for a diagonal matrix `m`. -/
theorem targetModulus_diagonal (t : ∀ i, Fin (B.size i) → F.Carrierˣ) :
    targetLeviModulus F B σ (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))) =
      ∏ ab : {ab : Fin N × Fin N //
          blockIndex (permutedShape B σ) ab.1 < blockIndex (permutedShape B σ) ab.2},
        F.canonicalTopologicalData.normalizedAbsUnits
            (diagonalCoordinates F B t ((B.blockPermutation σ⁻¹).symm ab.1.1)) /
          F.canonicalTopologicalData.normalizedAbsUnits
            (diagonalCoordinates F B t ((B.blockPermutation σ⁻¹).symm ab.1.2)) := by
  unfold targetLeviModulus
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  set C := permutedShape B σ with hC
  set c := conjugationEquiv (weylRepresentative B σ)⁻¹ (leviSubgroup_conj_iff F B σ)
    (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))) with hc_def
  rw [C.generalLeviModulus_eq (F.canonicalTopologicalData.leviModulus C)
    (Parabolic.generalLinearModulusCompatibility F F.canonicalTopologicalData C)]
  change F.canonicalTopologicalData.leviModulus C ((C.leviEquiv F.Carrier).symm c) = _
  refine leviModulus_of_diagonal F.canonicalTopologicalData C _
    (fun a => diagonalCoordinates F B t ((B.blockPermutation σ⁻¹).symm a)) ?_
  have h1 : C.leviEmbedding F.Carrier ((C.leviEquiv F.Carrier).symm c) =
      (c : GeneralLinear N F.Carrier) :=
    congrArg Subtype.val ((C.leviEquiv F.Carrier).apply_symm_apply c)
  rw [h1, hc_def, conjugationEquiv_apply, inv_inv]
  exact weylRepresentative_conj_diagonal F B σ t

/-- The intersection `U ∩ U'`, written as the Library's orbit intersection
`{x ∈ U : w_σ x w_σ⁻¹ ∈ U_{σB}}`, is the correction subgroup
`{x ∈ U : τ x τ⁻¹ ∈ P_{σB}}` of the coordinate permutation `τ`. -/
theorem orbitIntersection_eq :
    orbitUnipotentIntersection (B.unipotentSubgroup F.Carrier)
        ((permutedShape B σ).unipotentSubgroup F.Carrier) (weylRepresentative B σ)⁻¹ =
      intersectionSource (B.unipotentSubgroup F.Carrier)
        ((permutedShape B σ).parabolic F.Carrier)
        (permutation N F.Carrier (B.blockPermutation σ⁻¹)) := by
  set τ := B.blockPermutation σ⁻¹ with hτ
  set C := permutedShape B σ with hC
  set g := permutation N F.Carrier τ with hg
  set S := titsSign F τ with hS
  have hD : g * S * g⁻¹ ∈ C.leviSubgroup F.Carrier := by
    apply C.mem_leviSubgroup_of_apply_eq_zero
    intro a b hab
    rw [hg, permutation_conjugate_entry]
    change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) (τ⁻¹ a) (τ⁻¹ b) = 0
    rw [Matrix.diagonal_apply_ne]
    intro h
    exact hab (by rw [τ⁻¹.injective h])
  have hN := C.generalSemidirectDecomposition.levi_le_normalizer hD
  ext x
  rw [mem_orbitUnipotentIntersection, General.mem_correctionSubgroup, inv_inv]
  refine and_congr_right fun hx => ?_
  have e1 : weylRepresentative B σ * x * (weylRepresentative B σ)⁻¹ =
      (g * S * g⁻¹) * (g * x * g⁻¹) * (g * S * g⁻¹)⁻¹ := by
    rw [hg, hS]
    change titsLift F τ * x * (titsLift F τ)⁻¹ = _
    unfold titsLift
    group
  rw [e1, ← Subgroup.mem_normalizer_iff.mp hN]
  constructor
  · intro h
    exact C.unipotentSubgroup_le_parabolic F.Carrier h
  · intro hP
    rw [mem_unipotent_iff_blockIndex]
    refine ⟨hP, fun a b hab => ?_⟩
    rw [hg, permutation_conjugate_entry]
    have key : ∀ a, blockIndex C a = σ (blockIndex B (τ⁻¹ a)) := by
      intro a
      have h := blockIndex_blockPermutation_inv B σ (τ⁻¹ a)
      have h' : B.blockPermutation σ⁻¹ (τ⁻¹ a) = a := τ.apply_symm_apply a
      rw [h'] at h
      exact h
    have hblock : blockIndex B (τ⁻¹ a) = blockIndex B (τ⁻¹ b) := by
      rw [key a, key b] at hab
      exact σ.injective hab
    rw [((mem_unipotent_iff_blockIndex F.Carrier B x).mp hx).2 _ _ hblock]
    simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The modulus of `U ∩ U'` on a diagonal matrix. -/
theorem intersectionModulus_diagonal (t : ∀ i, Fin (B.size i) → F.Carrierˣ) :
    intersectionLeviModulus F B σ (B.leviEquiv F.Carrier (fun i => diagonalUnit (t i))) =
      ∏ ab : {ab : Fin N × Fin N // blockIndex B ab.1 < blockIndex B ab.2 ∧
          blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.1) ≤
            blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.2)},
        F.canonicalTopologicalData.normalizedAbsUnits (diagonalCoordinates F B t ab.1.1) /
          F.canonicalTopologicalData.normalizedAbsUnits (diagonalCoordinates F B t ab.1.2) := by
  unfold intersectionLeviModulus
  set m := B.leviEquiv F.Carrier (fun i => diagonalUnit (t i)) with hm_def
  have e := orbitIntersection_eq F B σ
  have hMZ := levi_le_normalizer_orbitUnipotentIntersection B.generalSemidirectDecomposition
    (permutedShape B σ).generalSemidirectDecomposition _ (leviSubgroup_conj_iff F B σ)
  have hZ := isClosed_orbitUnipotentIntersection (B.isClosed_unipotentSubgroup F.Carrier)
    ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier) (weylRepresentative B σ)⁻¹
  have hH : IsClosed (intersectionSource (B.unipotentSubgroup F.Carrier)
      ((permutedShape B σ).parabolic F.Carrier)
      (permutation N F.Carrier (B.blockPermutation σ⁻¹)) : Set (GeneralLinear N F.Carrier)) :=
    e ▸ hZ
  have hmH : (m : GeneralLinear N F.Carrier) ∈ Subgroup.normalizer
      (intersectionSource (B.unipotentSubgroup F.Carrier)
        ((permutedShape B σ).parabolic F.Carrier)
        (permutation N F.Carrier (B.blockPermutation σ⁻¹)) : Set (GeneralLinear N F.Carrier)) :=
    e ▸ hMZ m.property
  change HaarModulus.closedNormalizerCharacter _ hZ (Subgroup.inclusion hMZ m) = _
  rw [closedNormalizerCharacter_congr e hZ hH (Subgroup.inclusion hMZ m) ⟨m, hmH⟩ rfl]
  exact correctionSubgroupDiagonalHaar p F F.canonicalTopologicalData N B (permutedShape B σ)
    (B.blockPermutation σ⁻¹) (diagonalCoordinates F B t) ⟨m, hmH⟩ (leviEquiv_diagonal_val F B t)

/-- The root count: `δ_U(m) δ_{U_{σB}}(w_σ m w_σ⁻¹) = δ_{U ∩ U'}(m)²` on diagonal `m`. -/
theorem root_products_balance (a : Fin N → ℝ≥0ˣ) :
    (∏ ab : {ab : Fin N × Fin N // blockIndex B ab.1 < blockIndex B ab.2},
        a ab.1.1 / a ab.1.2) *
      (∏ ab : {ab : Fin N × Fin N //
          blockIndex (permutedShape B σ) ab.1 < blockIndex (permutedShape B σ) ab.2},
        a ((B.blockPermutation σ⁻¹).symm ab.1.1) / a ((B.blockPermutation σ⁻¹).symm ab.1.2)) =
      (∏ ab : {ab : Fin N × Fin N // blockIndex B ab.1 < blockIndex B ab.2 ∧
          blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.1) ≤
            blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.2)},
        a ab.1.1 / a ab.1.2) *
      (∏ ab : {ab : Fin N × Fin N // blockIndex B ab.1 < blockIndex B ab.2 ∧
          blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.1) ≤
            blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ ab.2)},
        a ab.1.1 / a ab.1.2) := by
  classical
  set τ := B.blockPermutation σ⁻¹ with hτ
  set C := permutedShape B σ with hC
  rw [correction_root_products_reindex τ (blockIndex B) (blockIndex C) a]
  congr 1
  apply prod_pairs_reindex_iff τ
  intro ab
  have hfg : blockIndex C (τ ab.1) = blockIndex C (τ ab.2) ↔
      blockIndex B ab.1 = blockIndex B ab.2 := by
    rw [hτ, hC, blockIndex_blockPermutation_inv, blockIndex_blockPermutation_inv]
    exact σ.injective.eq_iff
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h2 (fun h => h1.ne (hfg.mpr h)), h1.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h2 (fun h => h1.ne (hfg.mp h)), h1.le⟩

/-- The squared-modulus identity in the form consumed by
`squaredModulusCompatibility_of_orbit`. -/
theorem squaredModulus_orbit (m : B.leviSubgroup F.Carrier) :
    (HaarModulus.closedRestrictCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer m : ℝ≥0) *
      (HaarModulus.closedRestrictCharacter ((permutedShape B σ).unipotentSubgroup F.Carrier)
        ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
        ((permutedShape B σ).leviSubgroup F.Carrier)
        (permutedShape B σ).generalSemidirectDecomposition.levi_le_normalizer
        (conjugationEquiv (weylRepresentative B σ)⁻¹ (leviSubgroup_conj_iff F B σ) m) : ℝ≥0) =
    (HaarModulus.closedRestrictCharacter
        (orbitUnipotentIntersection (B.unipotentSubgroup F.Carrier)
          ((permutedShape B σ).unipotentSubgroup F.Carrier) (weylRepresentative B σ)⁻¹)
        (isClosed_orbitUnipotentIntersection (B.isClosed_unipotentSubgroup F.Carrier)
          ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier) _)
        (B.leviSubgroup F.Carrier)
        (levi_le_normalizer_orbitUnipotentIntersection B.generalSemidirectDecomposition
          (permutedShape B σ).generalSemidirectDecomposition _ (leviSubgroup_conj_iff F B σ))
        m : ℝ≥0) ^ 2 := by
  have key := leviCharacter_eq_of_diagonal F B
    (sourceLeviModulus F B * targetLeviModulus F B σ)
    (intersectionLeviModulus F B σ * intersectionLeviModulus F B σ) (fun t => by
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, sourceModulus_diagonal,
        targetModulus_diagonal, intersectionModulus_diagonal]
      exact root_products_balance B σ
        (fun a => F.canonicalTopologicalData.normalizedAbsUnits (diagonalCoordinates F B t a))) m
  have hm := congrArg (fun u : ℝ≥0ˣ => (u : ℝ≥0)) key
  simp only [MonoidHom.mul_apply, Units.val_mul] at hm
  rw [sq]
  exact hm

/-- The Library's squared-modulus premise for the block parabolic and its conjugate
`P' = w_σ⁻¹ P_{σB} w_σ`: `δ_U(m) δ_{U'}(m) = δ_{U ∩ U'}(m)²` on the block Levi. -/
theorem squaredModulusCompatibility
    [MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ))]
    [BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ))] :
    Plancherel.StandardIntertwining.SquaredModulusCompatibility
      B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (targetDecomposition F B σ) (isClosed_targetRadical F B σ) :=
  Plancherel.StandardIntertwining.squaredModulusCompatibility_of_orbit
    B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (permutedShape B σ).generalSemidirectDecomposition
    ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
    (weylRepresentative B σ)⁻¹ (leviSubgroup_conj_iff F B σ)
    (fun x => by rw [targetRadical_eq, mem_conjugateSubgroup])
    (squaredModulus_orbit F B σ)

end Moduli

end Langlands.NormalizedIntertwining.Unnormalized
