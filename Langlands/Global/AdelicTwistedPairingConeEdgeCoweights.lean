import Langlands.Global.AdelicTwistedPairingConeTerm
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement

/-! # The Weyl-chamber coweights among the edges of a twisted pairing cone -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  Langlands.Analysis.ConeIntegral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δf" => simpleFinset ν hG hi
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

variable {SR SQ : Finset (characterLattice T)} (hSR : SR ⊆ simpleFinset ν hG hi)

local notation "v" => ArthurRelative.splitCoordinateVector hG hi ν D SR Δf
  (coe_simpleFinset_subset hG hi)
local notation "edge" => coneEdge hG hi hν D SR hSR SQ
local notation "projQ" => ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The mixed coordinates of the cone edge indexed by `j` are `−e_j`. -/
theorem coneEdge_mixed_coordinate (j α : (Δf \ SR : Finset Roots)) :
    (if α.1 ∈ SQ then eval T α.1 (v (edge j)) else edge j α) = -bvec j α := by
  have h := congrFun (mixed_coneEquiv
    (ArthurRelative.mixed_bijective hG hi D hν hSR (coe_simpleFinset_subset hG hi))
    (ArthurRelative.coneRootSet SR Δf SQ) (bvec j)) α
  have hmem := ArthurRelative.mem_coneRootSet (J := SR) (K := Δf) (P := SQ) α
  by_cases hα : α.1 ∈ SQ
  · rw [mixed_apply, ite_eq_left (hmem.mpr hα)] at h
    rw [ite_eq_left hα]
    exact h
  · rw [mixed_apply, ite_eq_right (hα ∘ hmem.mp)] at h
    rw [ite_eq_right hα]
    exact h

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- For `j ∈ Δ₀^Q ∖ Δ₀^R`, the negative of the edge vector is the fundamental coweight in
`𝔞_R^Q` dual to `j`. -/
theorem neg_splitCoordinateVector_coneEdge_coweight (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf)
    (j : (Δf \ SR : Finset Roots)) (hj : j.1 ∈ SQ) :
    (∀ β ∈ SR, eval T β (-v (edge j)) = 0) ∧
      projQ (-v (edge j)) = 0 ∧
      ∀ β ∈ SQ, β ∉ SR → eval T β (-v (edge j)) = if β = j.1 then 1 else 0 := by
  have hspan : v (edge j) ∈ Submodule.span ℝ (D.realCorootsOf (SQ : Set Roots)) := by
    rw [ArthurRelative.splitCoordinateVector_apply]
    refine Submodule.sum_mem _ fun α _ => ?_
    by_cases hα : α.1 ∈ SQ
    · let c := D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
        (coe_simpleFinset_subset hG hi (Finset.mem_sdiff.mp α.2).1)⟩
      have hc : c ∈ Submodule.span ℝ (D.realCorootsOf (SQ : Set Roots)) :=
        Submodule.subset_span ⟨_, hα, rfl⟩
      have hd : c - ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) c ∈
          Submodule.span ℝ (D.realCorootsOf (SQ : Set Roots)) := by
        refine Submodule.span_mono ?_ (ArthurRelative.sub_levelProjection_mem_span hG hi D _ c)
        rintro _ ⟨β, hβ, rfl⟩
        exact ⟨β, hRQ hβ, rfl⟩
      exact Submodule.smul_mem _ _ (by simpa only [sub_sub_cancel] using Submodule.sub_mem _ hc hd)
    · have hne : j ≠ α := fun h => hα (congrArg Subtype.val h ▸ hj)
      have h := coneEdge_mixed_coordinate hG hi hν D (SQ := SQ) hSR j α
      rw [ite_eq_right hα, bvec, ite_eq_right hne, neg_zero] at h
      rw [h, zero_smul]
      exact Submodule.zero_mem _
  refine ⟨fun β hβ => ?_, ?_, fun β hβ hβR => ?_⟩
  · rw [map_neg, (mem_rootAnnihilator _ _).mp
      (ArthurRelative.splitCoordinateVector_mem_rootAnnihilator hG hi D hν hSR
        (coe_simpleFinset_subset hG hi) (edge j)) β hβ, neg_zero]
  · have hQΔ := (Finset.coe_subset.mpr hSQ).trans (coe_simpleFinset_subset hG hi)
    rw [← ArthurRelative.levelProjection_eq_projectionOnto hG hi hν D hQΔ,
      Submodule.projectionOnto_apply_of_mem_right _ (Submodule.neg_mem _ hspan),
      ZeroMemClass.coe_zero]
  · let α : (Δf \ SR : Finset Roots) := ⟨β, Finset.mem_sdiff.mpr ⟨hSQ hβ, hβR⟩⟩
    have h := coneEdge_mixed_coordinate hG hi hν D (SQ := SQ) hSR j α
    rw [ite_eq_left (show α.1 ∈ SQ from hβ)] at h
    change eval T β (v (edge j)) = _ at h
    rw [map_neg, h, neg_neg, bvec]
    congr 1
    exact propext ⟨fun he => (congrArg Subtype.val he).symm,
      fun he => Subtype.ext he.symm⟩

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- An edge indexed by a root outside `Δ₀^Q` lies in `𝔞_Q`. -/
theorem levelProjection_splitCoordinateVector_coneEdge_eq_self (hSQ : SQ ⊆ Δf)
    (j : (Δf \ SR : Finset Roots)) (hj : j.1 ∉ SQ) :
    projQ (v (edge j)) = v (edge j) := by
  refine ArthurRelative.levelProjection_eq_self hG hi D hν
    ((Finset.coe_subset.mpr hSQ).trans (coe_simpleFinset_subset hG hi))
    ((mem_rootAnnihilator _ _).mpr fun β hβ => ?_)
  by_cases hβR : β ∈ SR
  · exact (mem_rootAnnihilator _ _).mp
      (ArthurRelative.splitCoordinateVector_mem_rootAnnihilator hG hi D hν hSR
        (coe_simpleFinset_subset hG hi) (edge j)) β hβR
  · let α : (Δf \ SR : Finset Roots) := ⟨β, Finset.mem_sdiff.mpr ⟨hSQ hβ, hβR⟩⟩
    have hne : j ≠ α := fun h => hj ((congrArg Subtype.val h).symm ▸ hβ)
    have h := coneEdge_mixed_coordinate hG hi hν D (SQ := SQ) hSR j α
    rw [ite_eq_left (show α.1 ∈ SQ from hβ), bvec, ite_eq_right hne, neg_zero] at h
    exact h

include hSR in
/-- On a cone direction with zero `𝔞_Q` projection, the exponent at twist zero is the paired
relative exponent at `R`. -/
theorem twistedPairingConeExponent_zero_eq_relativeTruncatedInnerProductExponent
    (lam lam' : ComplexCharacterParameter F ((𝓕).P Q[SR]))
    (x : (Δf \ SR : Finset Roots) → ℝ) (hx : projQ (v x) = 0) :
    twistedPairingConeExponent hG hi hν D SR 0
      ((𝓕).nestedExponentRestrict (le_refl Q[SR]) lam + parameterConj F ((𝓕).P Q[SR])
        ((𝓕).nestedExponentRestrict (le_refl Q[SR]) lam') -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SR])) x =
      relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) Q[SR] lam lam'
        (v x) := by
  let S := Q[SR]
  let := (𝓕).affineP S
  let := (𝓕).finiteTypeP S
  let Λ := lam + parameterConj F ((𝓕).P S) lam' - (2 : ℂ) • halfModulusParameter F ((𝓕).P S)
  have hlog : splitLog hG hi hν SR (coneIndexLinearEquiv hG hi hν SR x) =
      toCharacterDual F i ν S.1 (v x) :=
    congrArg (toCharacterDual F i ν S.1) (relativeSplitVector_coneIndex hG hi hν D SR hSR x)
  have hR : ArthurRelative.levelProjection hG hi ν D S.1 (v x) = v x :=
    ArthurRelative.levelProjection_eq_self hG hi D hν S.2
      (by
        rw [show S.1 = (SR : Set Roots) from finsetIndex_val_eq hG hi hν hSR]
        exact ArthurRelative.splitCoordinateVector_mem_rootAnnihilator hG hi D hν hSR
          (coe_simpleFinset_subset hG hi) x)
  have hexp : (𝓕).nestedExponentRestrict (le_refl S) Λ =
      (𝓕).nestedExponentRestrict (le_refl S) lam + parameterConj F ((𝓕).P S)
        ((𝓕).nestedExponentRestrict (le_refl S) lam') -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S) := by
    dsimp only [Λ]
    rw [map_sub, map_add, map_smul,
      (nestedExponentPairing F G T i ν hG hi hν D S S (le_refl S) lam').2,
      (𝓕).nestedExponentRestrict_halfModulusParameter (le_refl S)]
  have hpair := LinearMap.congr_fun
    (nestedExponentPairing F G T i ν hG hi hν D S S (le_refl S) Λ).1 (v x)
  change complexParameterPairing F ((𝓕).P S) Λ
      (toCharacterDual F i ν S.1 (ArthurRelative.levelProjection hG hi ν D S.1 (v x))) =
    complexParameterPairing F ((𝓕).P S) ((𝓕).nestedExponentRestrict (le_refl S) Λ)
      (toCharacterDual F i ν S.1 (v x)) at hpair
  rw [hR] at hpair
  rw [twistedPairingConeExponent_apply, LinearMap.zero_apply, zero_add, hlog]
  change complexParameterPairing F ((𝓕).P S) _ (toCharacterDual F i ν S.1 (v x)) =
    complexParameterPairing F ((𝓕).P S) Λ (toCharacterDual F i ν S.1 (v x - projQ (v x)))
  rw [hx, sub_zero, hpair, hexp]

end Langlands.Global.ArthurTruncation
