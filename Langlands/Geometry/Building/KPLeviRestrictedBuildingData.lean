import Langlands.BruhatTits.SpecialCompact.LeviAffineRoots
import Langlands.Geometry.Building.KPLocalMoyPrasadProductWith
import Langlands.Geometry.Building.KPLocalMoyPrasadGroupProperties
import Langlands.GroupScheme.Rational.CocharacterCentralizerRootGeneration
import Langlands.GroupScheme.SubgroupFunctor.IntersectionNormalizer
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit

/-! # Building data over `K` restricted to a cocharacter Levi

For building data `B` of a group `H` over `K = F^ur` with maximal split torus `S`, and the
Levi subgroup `M = Z_H(ζ)` of a cocharacter `ζ` of `S`, this module builds the building data
of `M` on the same torus `S`: the apartment class is the restriction
`leviRestrictedApartmentData` of the class of `B`, and the centralizer datum is that of `B`
with its inclusion factored through `M`. For every torus filtration `Zf` of the centralizer,
the preimage in `M(K)` of `moyPrasadWith Zf` of `H` at a point `x` is `moyPrasadWith Zf` of
the Levi data at the projected point, provided that the Levi intersection (KP Lemma 8.5.19)
holds for `moyPrasadWith Zf` at `x` and `ν = 1 ⊗ ζ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable
open Langlands.BruhatTits.SpecialCompact

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H M : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
  (B : BuildingData F H) (ζ : cocharacterLattice B.S) (jM : M ⟶ H)
  (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ B.i)).IsRepresentedBy jM)

/-! ### The centralizer of `S` inside the Levi -/

/-- The centralizer `Z → H` of `S` factors through the Levi `M = Z_H(ζ)`, since
`Z_H(S) ⊆ Z_H(ζ)`. -/
def leviCentralizerFactor : B.centralizer.Z ⟶ M :=
  hj.factorHom B.centralizer.j (by
    rw [B.centralizer.isRepresentedBy.2]
    exact torusCentralizer_le_dynamicCentralizer _ _)

omit [IsAffineHom M.X.hom] in
@[simp]
theorem leviCentralizerFactor_comp :
    B.leviCentralizerFactor ζ jM hj ≫ jM = B.centralizer.j :=
  SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _

omit [IsAffineHom M.X.hom] in
theorem leviCentralizerFactor_map (z : rationalPoints B.centralizer.Z) :
    rationalPoints.map jM (rationalPoints.map (B.leviCentralizerFactor ζ jM hj) z) =
      rationalPoints.map B.centralizer.j z := by
  simpa only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom] using
    congrArg (fun f : B.centralizer.Z ⟶ H => z ≫ f.hom.hom)
      (B.leviCentralizerFactor_comp ζ jM hj)

variable (iM : B.S.toGrp ⟶ M) (hcomp : iM ≫ jM = B.i)

omit [IsAffineHom M.X.hom] in
include hcomp in
/-- The factor represents the centralizer of `S` in `M`. -/
theorem isRepresentedBy_leviCentralizerFactor :
    (torusCentralizer iM).IsRepresentedBy (B.leviCentralizerFactor ζ jM hj) := by
  have : Mono jM.hom.hom := hj.1
  have : Mono B.centralizer.j.hom.hom := B.centralizer.isRepresentedBy.1
  have hf : (B.leviCentralizerFactor ζ jM hj).hom.hom ≫ jM.hom.hom =
      B.centralizer.j.hom.hom := by
    rw [← Grp.comp_hom_hom, leviCentralizerFactor_comp]
  refine ⟨mono_of_mono_fac hf, ?_⟩
  rw [SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf
    (B.leviCentralizerFactor ζ jM hj) jM (torusCentralizer B.i) (by
      rw [leviCentralizerFactor_comp, B.centralizer.isRepresentedBy.2, hj.2]
      apply SubgroupFunctor.ext
      intro U
      ext z
      exact ⟨fun hz => ⟨torusCentralizer_le_dynamicCentralizer _ _ U hz, hz⟩, And.right⟩)]
  rw [← hcomp]
  exact torusCentralizer_comp_comap_of_mono iM jM

omit [IsAffineHom M.X.hom] in
include hcomp in
theorem s_comp_leviCentralizerFactor :
    B.centralizer.s ≫ B.leviCentralizerFactor ζ jM hj = iM := by
  have : Mono jM.hom.hom := hj.1
  apply Grp.hom_ext
  apply (cancel_mono jM.hom.hom).mp
  simp only [← Grp.comp_hom_hom, Category.assoc, leviCentralizerFactor_comp,
    B.centralizer.comp_eq, hcomp]

variable (hjc : IsClosedSubgroup jM)

/-- The centralizer datum of `S` in the Levi `M`: the same group `Z`, the same map from `S`
and the same restriction-evaluation bijection, with the inclusion factored through `M`. -/
def leviCentralizerDatum : CentralizerDatum iM where
  Z := B.centralizer.Z
  j := B.leviCentralizerFactor ζ jM hj
  s := B.centralizer.s
  isClosedSubgroup := IsClosedSubgroup.of_comp hjc
    (by rw [leviCentralizerFactor_comp]; exact B.centralizer.isClosedSubgroup)
  isRepresentedBy := B.isRepresentedBy_leviCentralizerFactor ζ jM hj iM hcomp
  comp_eq := B.s_comp_leviCentralizerFactor ζ jM hj iM hcomp
  bijective := B.centralizer.bijective

/-! ### The restricted apartment class -/

variable [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType M.X.hom]
  [Mono iM.hom.hom.left]

local notation "DM" => leviRestrictedApartmentData B.isMaximalSplitTorus.isSplitSubtorus.1
  B.i iM jM hcomp ζ hj hjc B.isConnectedReductive B.isMaximalSplitTorus B.apartment

/-- The restricted class satisfies V 6 on the factored centralizer: V 6 of the ambient
class, read on the roots of `M` and on `jM`-images of root group points. -/
theorem isOmegaCompatible_leviRestricted :
    IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) (DM)
      (B.leviCentralizerDatum ζ jM hj iM hcomp hjc) := by
  rintro _ ⟨φ, hφ, rfl⟩ a ha z m hm
  have haG : a ∈ relativeRoots B.i := relativeRoots_subset_of_factor hj iM hcomp ha
  have hmG : rationalPoints.map jM m ∈ rootGroupPoints B.i a := by
    simpa only [rootGroupPoints, rationalPoints.map_apply, hcomp] using
      RelativeRoot.comp_mem_subgroup iM a jM hm
  change leviRestrictedRootFunctionFamily iM jM φ a
      ((rationalPoints.map (B.leviCentralizerFactor ζ jM hj) z)⁻¹ * m *
        rationalPoints.map (B.leviCentralizerFactor ζ jM hj) z) =
    leviRestrictedRootFunctionFamily iM jM φ a m + _
  rw [leviRestrictedRootFunctionFamily_apply iM jM φ a ha,
    leviRestrictedRootFunctionFamily_apply iM jM φ a ha, map_mul, map_mul, map_inv,
    B.leviCentralizerFactor_map ζ jM hj z]
  exact B.isOmegaCompatible φ hφ a haG z _ hmG

variable (hM : IsConnectedReductive M) (hiM : IsMaximalSplitTorus iM)

/-- **The Levi building data.** The building data of `M = Z_H(ζ)` on the same split torus
`S`, with the restricted apartment class (`leviRestrictedApartmentData`) and the factored
centralizer datum. -/
def leviBuildingData : BuildingData F M where
  isConnectedReductive := hM
  S := B.S
  i := iM
  isMaximalSplitTorus := hiM
  apartment := DM
  centralizer := B.leviCentralizerDatum ζ jM hj iM hcomp hjc
  isOmegaCompatible := B.isOmegaCompatible_leviRestricted ζ jM hj iM hcomp hjc

local notation "BM" => B.leviBuildingData ζ jM hj iM hcomp hjc hM hiM
local notation "π" => leviApartmentProjection B.isMaximalSplitTorus.isSplitSubtorus.1
  B.i iM jM hcomp ζ hj hjc B.isConnectedReductive B.isMaximalSplitTorus B.apartment

omit [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType M.X.hom]
  [Mono iM.hom.hom.left] in
/-- The real cocharacter `1 ⊗ ζ` pairs to zero with a character exactly when `ζ` does. -/
theorem eval_one_tmul_eq_zero_iff (a : characterLattice B.S) :
    eval B.S a ((1 : ℝ) ⊗ₜ[ℤ] ζ) = 0 ↔ latticePairing B.S a ζ = 0 := by
  rw [eval_tmul, one_mul, Int.cast_eq_zero]

include hj hcomp in
omit [ConnectedSpace H.X.left] [Mono iM.hom.hom.left] in
/-- The roots of the Levi are the roots of `H` annihilating `ζ`. -/
theorem relativeRoots_levi_eq_zeroPairingRoots :
    relativeRoots iM = B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ) := by
  rw [relativeRoots_centralizer_factor dynamicLie B.i iM jM hcomp ζ hj]
  ext a
  exact and_congr Iff.rfl (B.eval_one_tmul_eq_zero_iff ζ a).symm

include hj in
omit [IsAffineHom M.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
  [LocallyOfFiniteType M.X.hom] [Mono iM.hom.hom.left] in
/-- Every point of `M(K)` lies in `M_ν(K)`, `ν = 1 ⊗ ζ`. -/
theorem map_mem_pairingLeviSpan (m : rationalPoints M) :
    rationalPoints.map jM m ∈ B.pairingLeviSpan ((1 : ℝ) ⊗ₜ[ℤ] ζ) := by
  apply dynamicCentralizer_rationalPoints_le_of_zeroRootGroups B.i B.isConnectedReductive
    B.isMaximalSplitTorus ζ (B.pairingLeviSpan ((1 : ℝ) ⊗ₜ[ℤ] ζ))
  · intro g hg
    apply Subgroup.mem_sup_left
    rw [← torusCentralizer_carrier_base, ← B.centralizer.isRepresentedBy.2] at hg
    exact hg
  · intro α hα hzero g hg
    apply Subgroup.mem_sup_right
    have hαzero : α ∈ B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ) :=
      ⟨hα, (B.eval_one_tmul_eq_zero_iff ζ α).2 hzero⟩
    exact (show B.rootGroup α ≤ B.rootGroupSpan (B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ)) from
      le_iSup_of_le α (le_iSup_of_le hαzero le_rfl)) hg
  · rw [← hj.2]
    exact SubgroupFunctor.mem_range.2 ⟨m, rfl⟩

/-- **Image of the Levi groups.** For every torus filtration `Zf` of `Z`, the image in
`H(K)` of `moyPrasadWith Zf` of the Levi building data at the projected point is
`j(Zf r) ⊔ U_{Φ⁰(ν),x,r}`, `ν = 1 ⊗ ζ`. -/
theorem map_leviBuildingData_moyPrasadWith
    (Zf : ℝ≥0 → Subgroup (rationalPoints B.centralizer.Z)) (x : B.Apartment) (r : ℝ≥0) :
    ((BM).moyPrasadWith Zf (π x) r).map (rationalPoints.map jM) =
      B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ)) r := by
  have hroots := B.relativeRoots_levi_eq_zeroPairingRoots ζ jM hj iM hcomp
  unfold moyPrasadWith
  rw [Subgroup.map_sup, Subgroup.map_map, (BM).apartment.sharpFiltration_eq_iSup,
    Subgroup.map_iSup]
  congr 1
  · unfold torusImageWith
    congr 1
    exact MonoidHom.ext fun z => B.leviCentralizerFactor_map ζ jM hj z
  · apply le_antisymm
    · refine iSup_le fun a => ?_
      refine (map_leviApartmentFiltration B.isMaximalSplitTorus.isSplitSubtorus.1 B.i iM jM
        hcomp ζ hj hjc B.isConnectedReductive B.isMaximalSplitTorus B.apartment x a r).trans_le ?_
      exact le_iSup₂_of_le (show characterLattice B.S from a.1)
        (by rw [← hroots]; exact a.2) le_rfl
    · refine iSup₂_le fun b hb => ?_
      have hb' : b ∈ relativeRoots iM := hroots ▸ hb
      calc B.filtration x b r
          = ((BM).apartment.filtration (π x) b (r : ℝ)).map (rationalPoints.map jM) :=
            (map_leviApartmentFiltration B.isMaximalSplitTorus.isSplitSubtorus.1 B.i iM jM
              hcomp ζ hj hjc B.isConnectedReductive B.isMaximalSplitTorus B.apartment x
              ⟨b, hb'⟩ r).symm
        _ ≤ _ := le_iSup (fun a : relativeRoots (BM).i =>
            ((BM).apartment.filtration (π x) a (r : ℝ)).map (rationalPoints.map jM)) ⟨b, hb'⟩

/-- **Levi restriction of Moy–Prasad groups.** If `moyPrasadWith Zf` of `H` satisfies the
Levi intersection at `ν = 1 ⊗ ζ` (KP Lemma 8.5.19), its preimage in `M(K)` is
`moyPrasadWith Zf` of the Levi building data at the projected point. -/
theorem comap_moyPrasadWith_eq_leviBuildingData
    (Zf : ℝ≥0 → Subgroup (rationalPoints B.centralizer.Z)) (x : B.Apartment) (r : ℝ≥0)
    (hLevi : B.pairingLeviSpan ((1 : ℝ) ⊗ₜ[ℤ] ζ) ⊓ B.moyPrasadWith Zf x r =
      B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ)) r) :
    (B.moyPrasadWith Zf x r).comap (rationalPoints.map jM) =
      (BM).moyPrasadWith Zf (π x) r := by
  have : Mono jM.hom.hom := hj.1
  ext m
  constructor
  · intro hm
    have h : rationalPoints.map jM m ∈
        ((BM).moyPrasadWith Zf (π x) r).map (rationalPoints.map jM) := by
      rw [B.map_leviBuildingData_moyPrasadWith ζ jM hj iM hcomp hjc hM hiM, ← hLevi]
      exact ⟨B.map_mem_pairingLeviSpan ζ jM hj m, hm⟩
    obtain ⟨m', hm', heq⟩ := h
    have hmm : m' = m := (cancel_mono jM.hom.hom).1 heq
    rwa [← hmm]
  · intro hm
    have h := Subgroup.mem_map_of_mem (rationalPoints.map jM) hm
    rw [B.map_leviBuildingData_moyPrasadWith ζ jM hj iM hcomp hjc hM hiM, ← hLevi] at h
    exact h.2

/-- The same restriction, at any point of the Levi apartment whose root functions are the
Levi restrictions of those of `x`. -/
theorem comap_moyPrasadWith_eq_leviBuildingData_of_val
    (Zf : ℝ≥0 → Subgroup (rationalPoints B.centralizer.Z)) (x : B.Apartment)
    (x' : (BM).Apartment) (hx : x'.val = leviRestrictedRootFunctionFamily iM jM x.val)
    (r : ℝ≥0)
    (hLevi : B.pairingLeviSpan ((1 : ℝ) ⊗ₜ[ℤ] ζ) ⊓ B.moyPrasadWith Zf x r =
      B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ((1 : ℝ) ⊗ₜ[ℤ] ζ)) r) :
    (B.moyPrasadWith Zf x r).comap (rationalPoints.map jM) = (BM).moyPrasadWith Zf x' r := by
  obtain rfl : x' = π x := KPApartmentData.Apartment.ext hx
  exact B.comap_moyPrasadWith_eq_leviBuildingData ζ jM hj iM hcomp hjc hM hiM Zf x r hLevi

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
