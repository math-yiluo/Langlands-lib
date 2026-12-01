import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.ArthurTruncationRadicalInvariance

/-! # The projected compact and the Iwasawa height on a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "T" => fam.T
local notation "p" => fam.p J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "P₀" => Standard.parabolicScheme fam.i fam.ν ∅
local notation "p₀" => Standard.parabolicHom fam.i fam.ν ∅
local notation "Lmap" => map F M G (fam.l J ≫ fam.p J)
local notation "Pmap" => map F P₀ G p₀
local notation "πL" => fam.leviProjection J

local instance : IsAffineHom (M).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (P).X.left := fam.affineP J
local instance : IsClosedImmersion (p).hom.hom.left := fam.isClosedImmersion_p J

local notation "PL" => Standard.parabolicScheme (fam.torus J) fam.ν ∅
local notation "pL" => Standard.parabolicHom (fam.torus J) fam.ν ∅

local instance : Mono (tL).hom.hom.left :=
  (fam.intrinsicStandardRootData J).1.isSplitSubtorus.mono

/-- The image in the standard Levi of the intersection of the ambient compact with its
parabolic, under the Levi projection. -/
def projectedLeviCompact (K : Subgroup (AdelicGroupPoints F G)) :
    Subgroup (AdelicGroupPoints F M) :=
  (K.comap (map F P G p).toMonoidHom).map (πL).toMonoidHom

private theorem isCompact_projectedLeviCompact (hK : IsCompact (K : Set (AdelicGroupPoints F G))) :
    IsCompact (fam.projectedLeviCompact J K : Set (AdelicGroupPoints F M)) := by
  have hP : IsCompact (K.comap (map F P G p).toMonoidHom : Set (AdelicGroupPoints F P)) :=
    (isClosedEmbedding_map F P G p).isCompact_preimage hK
  exact hP.image (πL).continuous

omit [NumberField F] in
private theorem range_intrinsicMinimal_le :
    SubgroupFunctor.range (pL ≫ j) ≤ SubgroupFunctor.range p₀ := by
  intro X x hx
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hm : s ≫ (pL).hom.hom ∈ (standardParabolic tL fam.ν ∅).carrier X := by
    rw [← (Standard.isRepresentedBy_parabolicHom tL fam.ν ∅).2]
    exact ⟨s, rfl⟩
  rw [((fam.intrinsicStandardRootData J).2.2.2 ∅ (Set.empty_subset _)).1] at hm
  rw [(Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2, Grp.comp_hom_hom,
    ← Category.assoc]
  exact hm

omit [NumberField F] in
private theorem range_minimal_le : SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range p := by
  have h := (fam.isCompatible fam.bot).parabolic_eq.trans
    (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.symm
  rw [← h]
  exact (fam.le_iff_range_le fam.bot J).mp (Set.empty_subset _)

omit [NumberField F] in
private theorem range_outerRadical_le_minimal :
    SubgroupFunctor.range (fam.iU J ≫ p) ≤ SubgroupFunctor.range p₀ := by
  have h := (fam.isCompatible fam.bot).parabolic_eq.trans
    (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.symm
  rw [← h]
  have hbot : fam.bot ≤ J := Set.empty_subset _
  exact (fam.radical_le_of_le hbot).trans (SubgroupFunctor.range_comp_le _ _)

local notation "Rad" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ p))
local notation "StdRad" => AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range (Standard.unipotentHom fam.i fam.ν J.val))

private theorem mem_stdRad (n : Rad) : n.val ∈ StdRad := by
  rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν J.val).2,
    ← fam.range_radical_eq_standardUnipotent J]
  exact n.property

private theorem rad_mem_range_minimal (n : Rad) : n.val ∈ (Pmap).toMonoidHom.range := by
  apply (mem_range_map_iff_of_isRepresentedBy F
    (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅) _).mpr
  rw [← (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2]
  exact fam.range_outerRadical_le_minimal J _ n.property

private theorem mem_range_intrinsicMinimal_iff (m : AdelicGroupPoints F M) :
    m ∈ (map F PL M pL).toMonoidHom.range ↔ Lmap m ∈ (Pmap).toMonoidHom.range := by
  rw [mem_range_map_iff_of_isRepresentedBy F (Standard.isRepresentedBy_parabolicHom tL fam.ν ∅),
    mem_range_map_iff_of_isRepresentedBy F (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅),
    ((fam.intrinsicStandardRootData J).2.2.2 ∅ (Set.empty_subset _)).1]
  rfl

set_option maxHeartbeats 1000000 in
private theorem exists_projection_minimalFactor (q₀ : AdelicGroupPoints F P₀) :
    ∃ (r : AdelicGroupPoints F P) (q : AdelicGroupPoints F PL) (n : StdRad),
      map F P G p r = Pmap q₀ ∧ map F PL M pL q = πL r ∧
      n.val * Lmap (map F PL M pL q) = Pmap q₀ := by
  let inc := SubgroupFunctor.rangeFactor p₀ p (fam.range_minimal_le J)
  have hinc : inc ≫ p = p₀ := SubgroupFunctor.rangeFactor_comp _ _ _
  let r := map F P₀ P inc q₀
  have hr : map F P G p r = Pmap q₀ := by
    change map F P G p (map F P₀ P inc q₀) = Pmap q₀
    rw [← map_comp_apply_of_hom, hinc]
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  let E := coordinates p (fam.iU J) (fam.l J) (fam.isUnipotentRadical J)
  let z := E.symm r
  have hz : E z = r := E.apply_symm_apply r
  have hπ : πL r = z.2 := by
    rw [← hz]
    exact proj_coordinates p (fam.iU J) (fam.l J) (fam.isUnipotentRadical J) z
  have hprod : z.1.val * Lmap z.2 = Pmap q₀ := by
    rw [← hr, ← hz]
    exact (map_coordinates p (fam.iU J) (fam.l J) (fam.isUnipotentRadical J) z).symm
  have hm₀ : Lmap z.2 ∈ (Pmap).toMonoidHom.range := by
    rw [show Lmap z.2 = z.1.val⁻¹ * Pmap q₀ by rw [← hprod, inv_mul_cancel_left]]
    exact (Pmap).toMonoidHom.range.mul_mem
      ((Pmap).toMonoidHom.range.inv_mem (fam.rad_mem_range_minimal J z.1)) ⟨q₀, rfl⟩
  obtain ⟨q, hq⟩ := (fam.mem_range_intrinsicMinimal_iff J z.2).mpr hm₀
  change map F PL M pL q = z.2 at hq
  refine ⟨r, q, ⟨z.1.val, fam.mem_stdRad J z.1⟩, hr, hq.trans hπ.symm, ?_⟩
  change z.1.val * Lmap (map F PL M pL q) = Pmap q₀
  rwa [hq]

set_option maxHeartbeats 1000000 in
private theorem exists_projectedLeviFactorization (hK : IsIwasawaCompact p₀ K)
    (m : AdelicGroupPoints F M) :
    ∃ (q : AdelicGroupPoints F PL) (k : AdelicGroupPoints F P) (n : StdRad),
      map F P G p k ∈ K ∧
      map F PL M pL q * πL k = m ∧
      n.val * (Lmap (map F PL M pL q) * map F P G p k) = Lmap m := by
  let f : AdelicGroupPoints F P →ₜ* AdelicGroupPoints F G := map F P G p
  let l : AdelicGroupPoints F M →ₜ* AdelicGroupPoints F P := map F M P (fam.l J)
  let qL : AdelicGroupPoints F PL →ₜ* AdelicGroupPoints F M := map F PL M pL
  change ∃ (q : AdelicGroupPoints F PL) (k : AdelicGroupPoints F P) (n : StdRad),
    f k ∈ K ∧ qL q * πL k = m ∧ n.val * (Lmap (qL q) * f k) = Lmap m
  obtain ⟨q₀, k₀, hk₀, hqk⟩ := hK.exists_eq (Lmap m)
  obtain ⟨r, q, n, hr, hq, hprod⟩ := fam.exists_projection_minimalFactor J q₀
  change f r = Pmap q₀ at hr
  change qL q = πL r at hq
  change n.val * Lmap (qL q) = Pmap q₀ at hprod
  let k := r⁻¹ * l m
  have hfl : f (l m) = Lmap m := (map_comp_apply_of_hom (fam.l J) («p» := p) m).symm
  have hk : f k = k₀ := by
    change f (r⁻¹ * l m) = k₀
    rw [map_mul, map_inv, hr, hfl, ← hqk]
    exact inv_mul_cancel_left _ _
  have hm : qL q * πL k = m := by
    rw [hq, ← map_mul (πL)]
    change πL (r * (r⁻¹ * l m)) = m
    rw [mul_inv_cancel_left, leviProjection_levi]
  have hg : n.val * (Lmap (qL q) * f k) = Lmap m := by
    rw [hk, ← mul_assoc, hprod, hqk]
  exact ⟨q, k, n, hk.symm ▸ hk₀, hm, hg⟩

/-- Minimal Iwasawa coverage descends to the intrinsic Levi for the projected compact. -/
theorem projectedLevi_isIwasawaCompact (hK : IsIwasawaCompact p₀ K) :
    IsIwasawaCompact pL (fam.projectedLeviCompact J K) := by
  refine ⟨fam.isCompact_projectedLeviCompact J hK.isCompact, Set.eq_univ_of_univ_subset fun m _ => ?_⟩
  obtain ⟨q, k, _, hk, hm, _⟩ := fam.exists_projectedLeviFactorization J hK m
  have hkL : πL k ∈ fam.projectedLeviCompact J K := ⟨k, hk, rfl⟩
  exact ⟨_, ⟨q, rfl⟩, πL k, hkL, hm⟩

set_option maxHeartbeats 1400000 in
/-- The minimal height on the ambient group restricts to the minimal height on the Levi
formed using the projected compact and the common maximal split torus. -/
theorem height_map_levi_eq_projected (hK : IsIwasawaCompact p₀ K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅)) (hiL : IsMaximalSplitTorus tL)
    (hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅)) (m : AdelicGroupPoints F M) :
    height (i := fam.i) (ν := fam.ν) fam.maximalSplit hK hρ (Lmap m) =
      height (i := tL) (ν := fam.ν) hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL m := by
  let f := SubgroupFunctor.rangeFactor (pL ≫ j) p₀ (fam.range_intrinsicMinimal_le J)
  have hf : f ≫ p₀ = pL ≫ j := SubgroupFunctor.rangeFactor_comp _ _ _
  have ht : torusToParabolic F tL fam.ν ∅ ≫ f = torusToParabolic F fam.i fam.ν ∅ := by
    apply (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).hom_ext
    rw [Category.assoc, hf, ← Category.assoc, torusToParabolic_comp, fam.torus_comp J, torusToParabolic_comp]
  obtain ⟨q, k, n, hk, hm, hg⟩ := fam.exists_projectedLeviFactorization J hK m
  have hkL : πL k ∈ fam.projectedLeviCompact J K := ⟨k, hk, rfl⟩
  have hLLog := (fam.projectedLevi_isIwasawaCompact J hK).height_eq hkL hm
  have hq : Pmap (map F PL P₀ f q) = Lmap (map F PL M pL q) := by
    rw [← map_comp_apply_of_hom, hf, map_comp_apply_of_hom]
  have hgHeight : height fam.maximalSplit hK hρ (Lmap m) =
      height fam.maximalSplit hK hρ (Pmap (map F PL P₀ f q) * map F P G p k) := by
    rw [← hg, ArthurTruncation.Idempotence.height_radical_mul fam.connectedReductive fam.maximalSplit
      fam.generic hK hρ J.property, ← hq]
  rw [hgHeight]
  have hGLog := hK.height_eq hk (rfl :
    Pmap (map F PL P₀ f q) * map F P G p k = _)
  apply (isPerfPair_of_isSplitTorus fam.maximalSplit.isSplitSubtorus.1).bijective_right.injective
  apply LinearMap.ext
  intro y
  obtain ⟨χ, rfl⟩ := hρ.surjective y
  let x := rationalCharacterRestrictReal f χ
  have hx : restrictToTorus F tL fam.ν ∅ x = restrictToTorus F fam.i fam.ν ∅ χ := by
    change rationalCharacterRestrictReal (torusToParabolic F tL fam.ν ∅) (rationalCharacterRestrictReal f χ) = _
    rw [rationalCharacterRestrictReal_comp_apply, ht]
    rfl
  change pair T (restrictToTorus F fam.i fam.ν ∅ χ)
      (height fam.maximalSplit hK hρ (Pmap (map F PL P₀ f q) * map F P G p k)) =
    pair T (restrictToTorus F fam.i fam.ν ∅ χ)
      (height hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL m)
  rw [height, hGLog, pair_toA0, characterLog_map, realParameterPairing_realCharacterDualMap,
    ← hx, height, hLLog, pair_toA0]

end Langlands.Global.StandardParabolicFamily
