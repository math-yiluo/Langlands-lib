import Langlands.LocalField.UnitFiltrationIndex
import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.InducedStandardShift
import Langlands.Geometry.Building.DepthZero.GeneralLinear.CentralizerZero
import Langlands.Geometry.Building.KPSplitUnitKernel
import Langlands.GroupScheme.Rational.SplitTorusPowerGridBaseChange

/-!
# The minimal congruent filtration of a split torus in coordinates

For a nonarchimedean local field `F` and the split torus `T = 𝔾ₘ^I` over `F`, this module
identifies the minimal congruent subgroup `T(F)_r = minimalCongruentBasePoints F T hS r`, for
`r > 0`, with the product `(1 + 𝔪^⌈r⌉)^I = (U^⌈r⌉)^I` of unit filtration subgroups in the
coordinates `T(F) ≃ (Fˣ)^I` (`mem_minimalCongruentBasePoints_splitTorus_iff`,
`minimalCongruentBasePoints_splitTorus_eq_comap`), and computes the index
`[T(F)_r : T(F)_s] = q^((⌈s⌉ - ⌈r⌉)·|I|)` for `0 < r ≤ s`
(`relIndex_minimalCongruentBasePoints_splitTorus`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

section CharacterCongruence

variable {k : Type u} [Field k] (ω : AddValuation k (WithTop ℝ))

/-- Character congruence is transported by isomorphisms of group schemes. -/
theorem mem_characterCongruence_map_iso_iff {G H : GroupScheme (Spec (CommRingCat.of k))}
    (e : G ≅ H) (r : ℝ≥0) (x : rationalPoints G) :
    rationalPoints.map e.hom x ∈ characterCongruence ω H r ↔
      x ∈ characterCongruence ω G r := by
  constructor
  · intro hx
    have h := map_characterCongruence_le ω e.inv r ⟨_, hx, rfl⟩
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      e.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using h
  · intro hx
    exact map_characterCongruence_le ω e.hom r ⟨_, hx, rfl⟩

/-- On `𝔾ₘ`, character congruence of depth `r` is congruence of the coordinate. -/
theorem mem_characterCongruence_gm_iff (r : ℝ≥0)
    (x : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp) :
    x ∈ characterCongruence ω (Gm (Spec (CommRingCat.of k))).toGrp r ↔
      Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k))) x ∈ addValuationUnitFiltration ω r := by
  constructor
  · intro hx
    exact (mem_characterCongruence ω _ _ _).mp hx (Additive.ofMul (𝟙 _))
  · intro hx
    rw [mem_characterCongruence]
    intro χ
    let φ : Gm (Spec (CommRingCat.of k)) ⟶ Gm (Spec (CommRingCat.of k)) := χ
    change Gm.affinePointsEquiv (𝟙 _) (x ≫ (CommGroupScheme.groupHom φ).hom.hom) ∈ _
    rw [← (gmEndEquiv k).symm_apply_apply φ, gmEndEquiv_symm_comp, map_zpow]
    exact Subgroup.zpow_mem _ hx _

/-- On a split torus `𝔾ₘ^I`, character congruence of depth `r` is congruence of every
coordinate. -/
theorem mem_characterCongruence_splitTorus_iff (r : ℝ≥0) (I : Type u) [Fintype I]
    (x : rationalPoints (splitTorus (Spec (CommRingCat.of k)) I)) :
    x ∈ characterCongruence ω _ r ↔
      ∀ i, splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of k))) x i ∈
        addValuationUnitFiltration ω r := by
  constructor
  · intro hx i
    exact (mem_characterCongruence_gm_iff ω r _).mp
      (map_characterCongruence_le ω
        (CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of k)) I i)) r
        ⟨x, hx, rfl⟩)
  · intro hx
    rw [splitPoint_decomposition k I x]
    apply Subgroup.prod_mem
    intro i _
    have hi := (mem_characterCongruence_gm_iff ω r
      (rationalPoints.map
        (CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of k)) I i)) x)).mpr (hx i)
    exact map_characterCongruence_le ω
      (CommGroupScheme.groupHom (splitTorus.single (Spec (CommRingCat.of k)) I i)) r
      ⟨_, hi, rfl⟩

end CharacterCongruence

section Extended

variable (k L : Type u) [Field k] [Field L] [Algebra k L] (ω : AddValuation L (WithTop ℝ))
  (I : Type u) [Fintype I] [DecidableEq I]

/-- The coordinate tuple of a rational point of `𝔾ₘ^I` recovers the point. -/
theorem tuplePoint_affinePointsEquiv
    (x : rationalPoints (splitTorus (Spec (CommRingCat.of k)) I)) :
    BoundedTorusOrbits.tuplePoint I
      (splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of k))) x) = x := by
  apply (splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of k)))).injective
  exact BoundedTorusOrbits.affinePointsEquiv_tuplePoint I _

/-- Character congruence after extension of scalars to `L`, for the point of `𝔾ₘ^I` with
coordinates `t`, is congruence of every coordinate in `L`. -/
theorem tuplePoint_mem_extendedCharacterCongruence_iff (r : ℝ≥0) (t : I → kˣ) :
    BoundedTorusOrbits.tuplePoint I t ∈
        extendedCharacterCongruence k L ω (splitTorus (Spec (CommRingCat.of k)) I) r ↔
      ∀ i, Units.map (algebraMap k L).toMonoidHom (t i) ∈ addValuationUnitFiltration ω r := by
  rw [mem_extendedCharacterCongruence,
    ← BoundedTorusOrbits.baseChangeIso_inv_tuplePoint,
    show (splitTorus.baseChangeIso (baseMap k L) I).inv =
      (splitTorus.baseChangeIso (baseMap k L) I).symm.hom from rfl,
    mem_characterCongruence_map_iso_iff, mem_characterCongruence_splitTorus_iff ω r I,
    BoundedTorusOrbits.affinePointsEquiv_tuplePoint]

end Extended

section RelIndex

/-- The relative index of the constant product subgroups `H^J ≤ K^J` of `G^J` is the
`|J|`-th power of the relative index of `H` in `K`. -/
theorem relIndex_pi_const {G : Type*} [Group G] (J : Type*) [Finite J] (H K : Subgroup G) :
    (Subgroup.pi Set.univ fun _ : J => H).relIndex (Subgroup.pi Set.univ fun _ : J => K) =
      H.relIndex K ^ Nat.card J := by
  classical
  have : Fintype J := Fintype.ofFinite J
  let φ : (J → K) →* (J → G) := MonoidHom.compLeft K.subtype J
  have hrange : φ.range = Subgroup.pi Set.univ fun _ : J => K := by
    ext x
    simp only [MonoidHom.mem_range, Subgroup.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact (y i).2
    · intro hx
      exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
  have hcomap : (Subgroup.pi Set.univ fun _ : J => H).comap φ =
      Subgroup.pi Set.univ fun _ : J => H.subgroupOf K := by
    ext y
    simp [φ, Subgroup.mem_pi, Subgroup.mem_subgroupOf]
  rw [← hrange, ← Subgroup.index_comap, hcomap, Subgroup.index_pi, Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]
  rfl

end RelIndex

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- A unit of `F` is congruent to one to real depth `r > 0` in the separable closure, for the
valuation normalized by `F`, exactly when it lies in `U^⌈r⌉ = 1 + 𝔪^⌈r⌉`. -/
theorem units_map_mem_addValuationUnitFiltration_iff {r : ℝ≥0} (hr : 0 < r) (a : Fˣ) :
    Units.map (algebraMap F Ω).toMonoidHom a ∈ addValuationUnitFiltration ν r ↔
      a ∈ FML.unitFiltration F ⌈(r : ℝ)⌉₊ := by
  rw [mem_addValuationUnitFiltration_of_pos _ hr,
    FML.mem_unitFiltration_iff_of_pos F (Nat.ceil_pos.mpr (by exact_mod_cast hr))]
  have hv : ((Units.map (algebraMap F Ω).toMonoidHom a : Ωˣ) : Ω) - 1 =
      algebraMap F Ω ((a : F) - 1) := by
    simp
  rw [hv]
  by_cases h0 : (a : F) - 1 = 0
  · simp [h0]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr h0)
    rw [← hn, algebraicExtensionAddValuation_base_of_ord_eq F Ω hn.symm, WithTop.coe_le_coe,
      WithTop.coe_le_coe, Int.natCast_ceil_eq_ceil (by positivity), Int.ceil_le]

variable (I : Type u) [Finite I]

local notation "T" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I

/-- The scalar extension of `𝔾ₘ^I` to the maximal unramified extension is affine. -/
instance splitTorus_unramifiedBaseChange_isAffine :
    IsAffine (torusUnramifiedBaseChange F T).X.left := by
  have : IsAffineHom (T).toGrp.X.hom := isAffineHom_splitTorus_spec _ I
  have : IsAffine (T).X.left := isAffine_of_isAffineHom (T).toGrp.X.hom
  change IsAffine (Limits.pullback (T).X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

set_option maxHeartbeats 400000 in
/-- Transport of depth-`r` congruence along the coordinate identification of the scalar
extension of `𝔾ₘ^I` with the split torus `𝔾ₘ^I` over `K`. -/
theorem splitTorus_map_baseChangeIso_inv_mem_iff (r : ℝ≥0)
    (y : rationalPoints (splitTorus (Spec (CommRingCat.of K)) I)) :
    rationalPoints.map (splitTorus.baseChangeIso (baseMap F K) I).inv y ∈
        localGeometricCharacterCongruence F (torusUnramifiedBaseChange F T) r ↔
      y ∈ extendedCharacterCongruence K Ω ν (splitTorus (Spec (CommRingCat.of K)) I) r := by
  constructor
  · intro hy
    have h := map_extendedCharacterCongruence_le K Ω ν _
      (splitTorus.baseChangeIso (baseMap F K) I).hom r ⟨_, hy, rfl⟩
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id] using h
  · intro hy
    exact map_extendedCharacterCongruence_le K Ω ν _
      (splitTorus.baseChangeIso (baseMap F K) I).inv r ⟨y, hy, rfl⟩

set_option maxHeartbeats 400000 in
/-- **The minimal congruent filtration of `𝔾ₘ^I` in coordinates.** For `r > 0`, a rational
point of the split torus `𝔾ₘ^I` over `F` lies in the minimal congruent subgroup `T(F)_r`
exactly when each of its coordinates lies in `U^⌈r⌉ = 1 + 𝔪^⌈r⌉`. -/
theorem mem_minimalCongruentBasePoints_splitTorus_iff
    (hS : IsTorus (torusUnramifiedBaseChange F T).toGrp) {r : ℝ≥0} (hr : 0 < r)
    (z : rationalPoints (T).toGrp) :
    z ∈ minimalCongruentBasePoints F T hS r ↔
      ∀ i, splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of F))) z i ∈
        FML.unitFiltration F ⌈(r : ℝ)⌉₊ := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hInd : IsInducedTorus (torusUnramifiedBaseChange F T) :=
    GeneralLinearParahoric.isInducedTorus_of_isSplitTorus _
      ((isSplitTorus_splitTorus I).baseChange _)
  obtain ⟨t, rfl⟩ : ∃ t, z = BoundedTorusOrbits.tuplePoint I t :=
    ⟨_, (tuplePoint_affinePointsEquiv F I z).symm⟩
  rw [BoundedTorusOrbits.affinePointsEquiv_tuplePoint]
  change rationalExtend F K _ (BoundedTorusOrbits.tuplePoint I t) ∈
    minimalCongruentPoints F (torusUnramifiedBaseChange F T) hInd.isTorus r ↔ _
  rw [points_eq_standard_of_induced F _ hInd r,
    localTorusFiltration_eq_geometric_of_induced F _ hInd hr,
    ← BoundedTorusOrbits.baseChangeIso_inv_tuplePoint]
  rw [splitTorus_map_baseChangeIso_inv_mem_iff F I r,
    tuplePoint_mem_extendedCharacterCongruence_iff]
  refine forall_congr' fun i => ?_
  have hmap : Units.map (algebraMap K Ω).toMonoidHom
      (Units.map (algebraMap F K).toMonoidHom (t i)) =
        Units.map (algebraMap F Ω).toMonoidHom (t i) := by
    apply Units.ext
    simp only [Units.coe_map]
    exact (IsScalarTower.algebraMap_apply F K Ω _).symm
  rw [hmap, units_map_mem_addValuationUnitFiltration_iff F hr]

/-- **`T(F)_r = (1 + 𝔪^⌈r⌉)^I` for `T = 𝔾ₘ^I`**, `r > 0`, as the preimage of the product
subgroup under the coordinate isomorphism `T(F) ≃ (Fˣ)^I`. -/
theorem minimalCongruentBasePoints_splitTorus_eq_comap
    (hS : IsTorus (torusUnramifiedBaseChange F T).toGrp) {r : ℝ≥0} (hr : 0 < r) :
    minimalCongruentBasePoints F T hS r =
      (Subgroup.pi Set.univ fun _ : I => FML.unitFiltration F ⌈(r : ℝ)⌉₊).comap
        (splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of F)))).toMonoidHom := by
  ext z
  rw [mem_minimalCongruentBasePoints_splitTorus_iff F I hS hr, Subgroup.mem_comap,
    Subgroup.mem_pi]
  simp

/-- **`[T(F)_r : T(F)_s] = q^((⌈s⌉ - ⌈r⌉)·|I|)`** for `0 < r ≤ s` and `T = 𝔾ₘ^I`, where `q`
is the order of the residue field of `F`. -/
theorem relIndex_minimalCongruentBasePoints_splitTorus
    (hS : IsTorus (torusUnramifiedBaseChange F T).toGrp) {r s : ℝ≥0} (hr : 0 < r)
    (hrs : r ≤ s) :
    (minimalCongruentBasePoints F T hS s).relIndex (minimalCongruentBasePoints F T hS r) =
      Nat.card 𝓀[F] ^ ((⌈(s : ℝ)⌉₊ - ⌈(r : ℝ)⌉₊) * Nat.card I) := by
  rw [minimalCongruentBasePoints_splitTorus_eq_comap F I hS hr,
    minimalCongruentBasePoints_splitTorus_eq_comap F I hS (hr.trans_le hrs),
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _),
    relIndex_pi_const, FML.relIndex_unitFiltration F (Nat.ceil_pos.mpr (by exact_mod_cast hr))
      (Nat.ceil_mono (by exact_mod_cast hrs)), ← pow_mul]

end Local

end Langlands.Geometry.Building
