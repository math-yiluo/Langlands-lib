import Langlands.Geometry.Building.KPLocalMoyPrasadWithNormality
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.Geometry.Building.KPLocalCentralizerFiltrationRootCompatible
import Langlands.Geometry.Building.KPLocalTorusRootCommutatorProof
import Langlands.Geometry.Building.KPLocalCentralizerFiltrationNormalizerStable
import Langlands.Geometry.Building.RankOneDoubledInputCoroot
import Langlands.Geometry.Building.QuasiSplitValuedRankOneCoordinatesProof

/-! # The minimal congruent Moy–Prasad groups over the maximal unramified field

For building data `B` over `K = F^ur` whose centralizer `Z` is a torus, this module proves
that the minimal congruent torus filtration `Z(K)ᵐᶜ_r` (KP Definition B.10.8) lies in the
standard filtration `Z(K)_r` of KP §B.5 at every depth (the inclusion half of KP
Corollary B.10.13, which uses only KP Lemma B.10.4), and that it satisfies the remaining
inputs of the module `KPLocalMoyPrasadWithNormality`: root compatibility, the doubled-root
bound and stability under `N(K)`. Hence the groups `G(K)ᵐᶜ_{x,r}` are normalized by
`G(K)ᵐᶜ_{x,0}` (KP Proposition 7.3.17), are permuted by `H(K)` along its action on the
reduced building (the formula of KP Proposition 13.2.5(2)), and satisfy
`[G(K)ᵐᶜ_{x,r}, G(K)ᵐᶜ_{x,s}] ⊆ G(K)ᵐᶜ_{x,r+s}` (KP Proposition 13.2.5(4)), for this choice
of torus term.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

section Filtration

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

set_option maxHeartbeats 1500000 in
/-- Every torus `T` over `K` has an induced torus `S` and a morphism `i : T → S` such that,
for every `r > 0`, the geometric character congruence subgroup of `T` of depth `r` is the
preimage under `i` of the standard filtration `S(K)_r` (KP Lemma B.10.4). The proof takes
for `i` a monomorphism, so that every character of `T` extends to a character of `S` over a
common splitting field. -/
theorem exists_inducedTorus_localGeometricCharacterCongruence_eq_comap
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of K)))
      (hS : IsInducedTorus S) (hA : IsAffine S.X.left) (i : T ⟶ S),
      ∀ r : ℝ≥0, 0 < r → localGeometricCharacterCongruence F T r =
        (@localTorusFiltration F _ _ _ _ S hA hS.isTorus r).comap
          (rationalPoints.map (CommGroupScheme.groupHom i)) := by
  obtain ⟨S, i, hS, hi⟩ := hT.exists_mono_inducedTorus T
  let : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS.isTorus
  refine ⟨S, hS, inferInstance, i, ?_⟩
  intro r hr
  let base := inertiaFixedField F
  let sep := SeparableClosure F
  let ω := Langlands.LocalField.algebraicExtensionAddValuation F sep
  let j := CommGroupScheme.groupHom i
  let jSep := (GroupScheme.baseChange (baseMap base sep)).map j
  let : Mono j.hom.hom := hi
  let : Mono jSep.hom.hom.left := by
    change Mono (((Over.pullback (baseMap base sep)).map j.hom.hom).left)
    infer_instance
  let LT := localTorusSplittingData F T hT
  let LS := localTorusSplittingData F S hS.isTorus
  have ht := LT.splits.baseChange_fieldTower base LT.L sep T.toGrp
  have hs := LS.splits.baseChange_fieldTower base LS.L sep S.toGrp
  rw [localTorusFiltration_eq_geometric_of_induced F S hS hr]
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mp
      (map_extendedCharacterCongruence_le base sep ω T.toGrp j r)
  · intro x hx
    change rationalPoints.map j x ∈ extendedCharacterCongruence base sep ω S.toGrp r at hx
    change x ∈ extendedCharacterCongruence base sep ω T.toGrp r
    rw [mem_extendedCharacterCongruence, rationalExtend_map, mem_characterCongruence] at hx
    rw [mem_extendedCharacterCongruence, mem_characterCongruence]
    intro χ
    obtain ⟨ψ, rfl⟩ := ht.characterRestrict_surjective_of_mono hs jSep χ
    rw [rationalCharacterEval_characterRestrict]
    exact hx ψ

set_option maxHeartbeats 1500000 in
/-- **The minimal congruent filtration lies in the standard one** (the inclusion half of
KP Corollary B.10.13, valid for every torus): `T(K)ᵐᶜ_r ⊆ T(K)_r` for all `r ≥ 0`. At
positive depth, functoriality of the minimal congruent filtration and its equality with the
standard filtration on an induced torus put `T(K)ᵐᶜ_r` inside the geometric character
congruence subgroup (KP Lemma B.10.4); it also lies in `T(K)ᵐᶜ_0 = T(K)_0`. -/
theorem minimalCongruentPoints_le_localTorusFiltration
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (r : ℝ≥0) :
    minimalCongruentPoints F T hT r ≤ localTorusFiltration F T hT r := by
  by_cases hr : r = 0
  · subst hr
    exact ((minimalCongruentPoints_zero F T hT).trans
      (connectedNeronModel_integralPoints F T hT)).le
  have hpos : 0 < r := pos_of_ne_zero hr
  let L := localTorusSplittingData F T hT
  obtain ⟨S, hS, hA, i, hi⟩ :=
    exists_inducedTorus_localGeometricCharacterCongruence_eq_comap F T hT
  let : IsAffine S.X.left := hA
  have hmap := minimalCongruentFunctoriality F T S hT hS.isTorus i r
  rw [minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS] at hmap
  have hgeo := Subgroup.map_le_iff_le_comap.mp hmap
  rw [← hi r hpos] at hgeo
  rw [localTorusFiltration_eq_of_splitting F L.L T hT L.splits,
    localTorusFiltrationAtSplitting, ite_eq_right hr]
  refine le_inf ?_ hgeo
  have hle := minimalCongruentPoints_antitone F T hT (show 0 ≤ r from zero_le)
  rwa [minimalCongruentPoints_zero, connectedNeronModel_integralPoints,
    localTorusFiltration_zero F L.L T hT L.splits] at hle

end Filtration

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- `Z(K)ᵐᶜ_r ⊆ Z(K)_r` for the centralizer torus. -/
theorem minimalCongruentTorusFiltration_le_centralizerTorusFiltration (r : ℝ≥0) :
    B.minimalCongruentTorusFiltration hT r ≤ B.centralizerTorusFiltration hT r :=
  minimalCongruentPoints_le_localTorusFiltration F (B.centralizerTorus hT) hT r

/-- `G(K)ᵐᶜ_{x,r} ⊆ G(K)_{x,r}`. -/
theorem minimalCongruentMoyPrasad_le_moyPrasad (x : B.Apartment) (r : ℝ≥0) :
    B.minimalCongruentMoyPrasad hT x r ≤ B.moyPrasad hT x r := by
  change (B.minimalCongruentTorusFiltration hT r).map (rationalPoints.map B.centralizer.j) ⊔ _ ≤
    (B.centralizerTorusFiltration hT r).map (rationalPoints.map B.centralizer.j) ⊔ _
  exact sup_le_sup
    (Subgroup.map_mono (B.minimalCongruentTorusFiltration_le_centralizerTorusFiltration hT r))
    le_rfl

/-- Root compatibility of the minimal congruent torus filtration: for `z ∈ j(Z(K)ᵐᶜ_r)` and
`u ∈ U_{a,x,s}`, `z u z⁻¹ u⁻¹ ∈ U_{a,x,r+s} U_{2a,x,r+s}`. It follows from root
compatibility of the larger standard filtration. -/
theorem minimalCongruentTorusFiltration_torusRootCompatibleWith :
    B.TorusRootCompatibleWith (B.minimalCongruentTorusFiltration hT) := by
  rintro x a r s _ ⟨t, ht, rfl⟩ u hu
  exact B.centralizerTorusImage_isRootCompatible_of_torusRoot hT kpLocalTorusRootCommutator
    x a r s _ ⟨t, B.minimalCongruentTorusFiltration_le_centralizerTorusFiltration hT r ht, rfl⟩
    u hu

/-- Conjugation by `n ∈ N(K)`, restricted to `Z`, preserves `Z(K)ᵐᶜ_r` (functoriality of the
minimal congruent filtration). -/
theorem map_minimalCongruentTorusFiltration_conj_le (n : normalizerPoints B.i) (r : ℝ≥0) :
    (B.minimalCongruentTorusFiltration hT r).map
        (rationalPoints.map (centralizerConjIso B n).hom) ≤
      B.minimalCongruentTorusFiltration hT r :=
  minimalCongruentFunctoriality F (B.centralizerTorus hT) (B.centralizerTorus hT) hT hT
    (Additive.ofMul (centralizerConjIso B n).hom :
      B.centralizerTorus hT ⟶ B.centralizerTorus hT) r

theorem map_conj_minimalCongruentTorusImage_le (n : normalizerPoints B.i) (r : ℝ≥0) :
    (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r).map
        (MulAut.conj (n : rationalPoints H)).toMonoidHom ≤
      B.torusImageWith (B.minimalCongruentTorusFiltration hT) r := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨_, B.map_minimalCongruentTorusFiltration_conj_le hT n r ⟨z, hz, rfl⟩, ?_⟩
  rw [map_centralizerConjIso]
  rfl

/-- `j(Z(K)ᵐᶜ_r)` is stable under conjugation by `N(K)`. -/
theorem minimalCongruentTorusFiltration_torusNormalizerStableWith :
    B.TorusNormalizerStableWith (B.minimalCongruentTorusFiltration hT) := by
  intro n r
  refine le_antisymm (B.map_conj_minimalCongruentTorusImage_le hT n r) ?_
  have h := Subgroup.map_mono (f := (MulAut.conj (n : rationalPoints H)).toMonoidHom)
    (B.map_conj_minimalCongruentTorusImage_le hT n⁻¹ r)
  rw [Subgroup.map_map] at h
  refine le_trans (le_of_eq ?_) h
  conv_lhs => rw [← Subgroup.map_id (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r)]
  congr 1
  refine MonoidHom.ext fun g => ?_
  simp [mul_assoc]

set_option maxHeartbeats 800000 in
/-- The doubled-root bound for the minimal congruent torus filtration: when `u ∈ U_{2a}(K)`
or `u' ∈ U_{-2a}(K)` and the depth sum is `r > 0`, the centralizer factor of
`u'⁻¹ u u' u⁻¹` lies in `Z(K)ᵐᶜ_{2r}`. As for the standard filtration, the factor is the
image of a unit of a separable extension whose deviation from one has valuation `2r`; on
the induced Weil restriction of `𝔾_m` that point lies in the standard, hence the minimal
congruent, filtration, and the minimal congruent filtration is functorial. -/
theorem minimalCongruentTorusFiltration_torusDoubleRootCommutatorFriendlyWith :
    B.TorusDoubleRootCommutatorFriendlyWith (B.minimalCongruentTorusFiltration hT) := by
  intro x a u u' hu hu1 hu' hu1' hdouble r hr hdepth v' v z hv' hv hfactor
  have h2a : 2 • a.val ∈ relativeRoots B.i := by
    rcases hdouble with hd | hd
    · exact two_smul_mem_relativeRoots_of_mem_doubleRootGroup hd hu1
    · exact two_smul_mem_relativeRoots_of_two_smul_neg_mem
        (two_smul_mem_relativeRoots_of_mem_doubleRootGroup hd hu1')
  obtain ⟨C⟩ := (quasiSplitValuedRankOneCoordinates F H B hT a.val
    (mem_indivisibleRoots_of_two_smul_mem a h2a)).2 h2a
  obtain ⟨t, htz, ht⟩ := C.exists_corootPoint_of_doubledInput_factorization a.property.1 x u u'
    hu hu' hdouble (r : ℝ) (by exact_mod_cast hr) hdepth.symm v' v z hv' hv hfactor
  have : Module.Free (UnramifiedClosure F) C.extension := Module.Free.of_divisionRing _ _
  let W := WeilGm.commGroupScheme (CommRingCat.of (UnramifiedClosure F)) C.extension
  have : IsAffine W.X.left := by
    change IsAffine (Spec _)
    infer_instance
  have hW : IsTorus W.toGrp :=
    WeilGm.isTorus_of_finite_separable (UnramifiedClosure F) C.extension
  have hind : IsInducedTorus W :=
    WeilGm.isInducedTorus_of_finite_separable (UnramifiedClosure F) C.extension
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  let c : rationalPoints W.toGrp :=
    (WeilGm.rationalUnitsEquiv (UnramifiedClosure F) C.extension).symm t
  have hbound : (((2 * r : ℝ≥0) : ℝ) : WithTop ℝ) ≤
      Langlands.FieldTheory.henselianSeparableAddValuation (MaximalUnramified.valuation F)
        (MaximalUnramified.valuationSubring_isHenselian F) C.extension
          ((t : C.extension) - 1) := by
    rw [ht, NNReal.coe_mul, NNReal.coe_two]
  have hc : c ∈ localTorusFiltration F W hW (2 * r) := by
    rw [mem_localTorusFiltration_of_induced F W hW hind h2r c]
    intro χ
    exact MaximalUnramified.weilGm_geometricCharacter_bound F C.extension
      (MaximalUnramified.valuationSubring_isHenselian F) h2r t hbound χ
  rw [← minimalCongruentPoints_eq_localTorusFiltration_of_induced F W hind] at hc
  have hmap := minimalCongruentFunctoriality F W (B.centralizerTorus hT) hW hT
    C.corootMorphism (2 * r) (Subgroup.mem_map_of_mem _ hc)
  have hcz : rationalPoints.map (CommGroupScheme.groupHom C.corootMorphism) c = z := htz
  rw [← hcz]
  exact hmap

/-! ### Normality, equivariance and commutators -/

/-- **Normality** (KP Proposition 7.3.17): `G(K)ᵐᶜ_{x,0}` normalizes `G(K)ᵐᶜ_{x,r}`. -/
theorem minimalCongruentMoyPrasad_normality (x : B.Apartment) (r : ℝ≥0) :
    B.minimalCongruentMoyPrasad hT x 0 ≤
      Subgroup.normalizer (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) :=
  B.moyPrasadWith_normality hT (B.minimalCongruentTorusFiltration_antitone hT)
    (B.minimalCongruentTorusFiltration_le_characterValuationKernel hT)
    (B.minimalCongruentTorusFiltration_torusCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusDoubleRootCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusRootCompatibleWith hT) x r

/-- **Equivariance** (the formula of KP Proposition 13.2.5(2) over `K`): if `g · [x] = [x']`
in the reduced building, conjugation by `g` maps `G(K)ᵐᶜ_{x,r}` onto `G(K)ᵐᶜ_{x',r}`. The
proof combines normality with covariance under the normalizer `N(K)`. -/
theorem minimalCongruentMoyPrasad_map_conj (g : rationalPoints H) (x x' : B.Apartment)
    (hx : B.apartmentMap x' = g • B.apartmentMap x) (r : ℝ≥0) :
    (B.minimalCongruentMoyPrasad hT x r).map (MulAut.conj g).toMonoidHom =
      B.minimalCongruentMoyPrasad hT x' r :=
  B.moyPrasadWith_map_conj hT (B.minimalCongruentTorusFiltration_antitone hT)
    (B.minimalCongruentTorusFiltration_le_characterValuationKernel hT)
    (B.minimalCongruentTorusFiltration_torusCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusDoubleRootCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusRootCompatibleWith hT)
    (B.minimalCongruentTorusFiltration_torusNormalizerStableWith hT) g x x' hx r

/-- **Commutators**: `[G(K)ᵐᶜ_{x,r}, G(K)ᵐᶜ_{x,s}] ⊆ G(K)ᵐᶜ_{x,r+s}`. -/
theorem minimalCongruentMoyPrasad_commutator_le (x : B.Apartment) (r s : ℝ≥0) :
    ⁅B.minimalCongruentMoyPrasad hT x r, B.minimalCongruentMoyPrasad hT x s⁆ ≤
      B.minimalCongruentMoyPrasad hT x (r + s) :=
  B.moyPrasadWith_commutator_le hT (B.minimalCongruentTorusFiltration_antitone hT)
    (B.minimalCongruentTorusFiltration_le_characterValuationKernel hT)
    (B.minimalCongruentTorusFiltration_torusCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusDoubleRootCommutatorFriendlyWith hT)
    (B.minimalCongruentTorusFiltration_torusRootCompatibleWith hT) x r s

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
