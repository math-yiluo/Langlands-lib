import Langlands.Geometry.Building.MultipliableRootBlockCentralSplitting
import Langlands.Geometry.Building.RootGroupPointLie
import Langlands.GroupScheme.Rational.RootHeisenbergCocycleLie
import Langlands.Geometry.Building.ValuationDerivativeAffineRoots

/-! # Point-to-Lie maps of a multipliable root group

For a relative root `a` of `P` with `2a` a relative root, this module defines two maps
`G(F) → Lie(G)`:

* `doubleRootPointLie`: on `U_{2a}(F)` the point-to-Lie identification of the vector group
  `U_{2a}` (the map `rootPointLie` of the relative root `2a`);
* `rootQuotientPointLie`: on `U_a(F)` the image in `U_a(F)/U_{2a}(F)` followed by the
  identification `rootQuotientPointLieEquiv` of the rational points of the quotient with the
  weight space `𝔤_a`.

It proves the properties used by `multipliableRootBlock_hasMoyPrasadQuotientIso`:
`rootQuotientPointLie` is additive on `U_a(F)` with kernel `U_{2a}(F)`; `doubleRootPointLie` is
additive and injective on `U_{2a}(F)`; and their values are disjoint (a value of
`rootQuotientPointLie` lies in `𝔤_a`, a value of `doubleRootPointLie` in the span of the weight
spaces of the positive multiples of `2a`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- No multiple `n • a` with `n ≥ 3` of a relative root is a relative root. -/
theorem nsmul_not_mem_relativeRoots_of_three_le (hP : P.SatisfiesApartmentAxioms)
    (α : relativeRoots P.i) {n : ℕ} (hn : 3 ≤ n) : n • α.1 ∉ relativeRoots P.i := by
  intro hroot
  have hm := P.apartment.root_multiple_eq_one_or_two hP.isAffineRootSystem_extendedAffineRoots
    hP.derivativeRoots_extendedAffineRoots α.2 (by omega) hroot
  omega

/-- The double `2a` of a relative root, as a relative root. -/
def doubleRelativeRoot (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i) :
    relativeRoots P.i :=
  ⟨2 • α.1, h2a⟩

/-- The double of a relative root has no higher multiples among the relative roots. -/
theorem hasNoHigherRoots_doubleRelativeRoot (hP : P.SatisfiesApartmentAxioms)
    (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i) :
    RelativeRoot.HasNoHigherRoots P.i (P.doubleRelativeRoot α h2a).1 :=
  RelativeRoot.hasNoHigherRoots_two_nsmul
    (fun _ hn => P.nsmul_not_mem_relativeRoots_of_three_le hP α hn)

/-- The point-to-Lie map of the doubled root `2a`: on `U_{2a}(F)` it is the point-to-Lie
identification of the vector group `U_{2a}` followed by the differential of `U_{2a} → G`. -/
def doubleRootPointLie (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) : rationalPoints G → GenericLie 𝒪[F] G :=
  P.rootPointLie (P.doubleRelativeRoot α h2a) (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a)

/-- The quotient `U_a / U_{2a}` and its commutator pairing, chosen from
`RelativeRoot.doubleRootCommutatorPairing` for the chosen root group representatives. -/
def rootQuotientDatum (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) :
    RelativeRoot.DoubleRootCommutatorPairing P.i α.1 (P.rootGroupInclusion_isRepresentedBy α)
      (P.rootGroupInclusion_isRepresentedBy (P.doubleRelativeRoot α h2a)) :=
  letI : Smooth G.X.hom := P.isConnectedReductive.smooth
  RelativeRoot.doubleRootCommutatorPairing P.isMaximalSplitTorus.isSplitSubtorus.1 P.i
    (P.relativeRoot_ne_zero α) (fun _ hn => P.nsmul_not_mem_relativeRoots_of_three_le hP α hn)
    (P.rootGroupInclusion_isRepresentedBy α)
    (P.rootGroupInclusion_isRepresentedBy (P.doubleRelativeRoot α h2a))

section Quotient

variable (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
  (h2a : 2 • α.1 ∈ relativeRoots P.i)

instance rootQuotientDatum_isAffineHom_V : IsAffineHom (P.rootQuotientDatum hP α h2a).V.X.hom :=
  (P.rootQuotientDatum hP α h2a).isAffineHom_V

/-- The identification of the rational points of `U_a / U_{2a}` with the weight space `𝔤_a`
(`rootQuotientPointLieEquiv` of the chosen quotient datum). -/
def rootQuotientPointLieEquiv :
    Additive (rationalPoints (P.rootQuotientDatum hP α h2a).V) ≃+ weightSpace P.i α.1 :=
  letI : Smooth G.X.hom := P.isConnectedReductive.smooth
  (P.rootQuotientDatum hP α h2a).rootQuotientPointLieEquiv P.isMaximalSplitTorus.isSplitSubtorus.1
    (P.relativeRoot_ne_zero α) (fun _ hn => P.nsmul_not_mem_relativeRoots_of_three_le hP α hn)

open Classical in
/-- The point-to-Lie map of the quotient `U_a/U_{2a}`: on `U_a(F)` it is the image in the
rational points of `U_a/U_{2a}` followed by `rootQuotientPointLieEquiv`, read in `Lie(G)`; it is
`0` off `U_a(F)`. -/
def rootQuotientPointLie (g : rationalPoints G) : GenericLie 𝒪[F] G :=
  if h : ∃ u : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u = g then
    (GenericLie.equiv 𝒪[F] G).symm
      (P.rootQuotientPointLieEquiv hP α h2a
        (Additive.ofMul (rationalPoints.map (P.rootQuotientDatum hP α h2a).q h.choose)) :
          Additive (lieKernel G F))
  else 0

theorem rootQuotientPointLie_map (u : rationalPoints (P.rootGroupScheme α)) :
    P.rootQuotientPointLie hP α h2a (rationalPoints.map (P.rootGroupInclusion α) u) =
      (GenericLie.equiv 𝒪[F] G).symm
        (P.rootQuotientPointLieEquiv hP α h2a
          (Additive.ofMul (rationalPoints.map (P.rootQuotientDatum hP α h2a).q u)) :
            Additive (lieKernel G F)) := by
  have h : ∃ u' : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u' =
        rationalPoints.map (P.rootGroupInclusion α) u := ⟨u, rfl⟩
  rw [rootQuotientPointLie, dite_eq_left h,
    P.rationalPoints_map_rootGroupInclusion_injective α h.choose_spec]

theorem rootQuotientPointLie_mul {g h : rationalPoints G} (hg : g ∈ rootGroupPoints P.i α.1)
    (hh : h ∈ rootGroupPoints P.i α.1) :
    P.rootQuotientPointLie hP α h2a (g * h) =
      P.rootQuotientPointLie hP α h2a g + P.rootQuotientPointLie hP α h2a h := by
  obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
  obtain ⟨v, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α h).1 hh
  rw [← map_mul, P.rootQuotientPointLie_map, P.rootQuotientPointLie_map,
    P.rootQuotientPointLie_map, map_mul, ofMul_mul, map_add, Submodule.coe_add, map_add]

/-- A rational point of `U_a` lies over the identity of `U_a/U_{2a}` exactly when its image in
`G(F)` lies in `U_{2a}(F)`. -/
theorem rationalPoints_map_q_eq_one_iff (u : rationalPoints (P.rootGroupScheme α)) :
    rationalPoints.map (P.rootQuotientDatum hP α h2a).q u = 1 ↔
      rationalPoints.map (P.rootGroupInclusion α) u ∈ rootGroupPoints P.i (2 • α.1) := by
  rw [rationalPoints.map_apply, ← mem_range_kernelι_iff,
    (P.rootQuotientDatum hP α h2a).isFppfQuotient.2.2.2]
  rfl

theorem rootQuotientPointLie_eq_zero_iff {g : rationalPoints G}
    (hg : g ∈ rootGroupPoints P.i α.1) :
    P.rootQuotientPointLie hP α h2a g = 0 ↔ g ∈ rootGroupPoints P.i (2 • α.1) := by
  obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
  rw [P.rootQuotientPointLie_map, ← P.rationalPoints_map_q_eq_one_iff hP α h2a,
    LinearEquiv.map_eq_zero_iff, ZeroMemClass.coe_eq_zero, AddEquiv.map_eq_zero_iff]
  exact ofMul_eq_zero

theorem rootQuotientPointLie_mem_weightSpace (g : rationalPoints G) :
    GenericLie.equiv 𝒪[F] G (P.rootQuotientPointLie hP α h2a g) ∈ weightSpace P.i α.1 := by
  classical
  unfold rootQuotientPointLie
  split_ifs with h
  · rw [LinearEquiv.apply_symm_apply]
    exact Submodule.coe_mem _
  · rw [LinearEquiv.map_zero]
    exact Submodule.zero_mem _

end Quotient

section Double

variable (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
  (h2a : 2 • α.1 ∈ relativeRoots P.i)

theorem doubleRootPointLie_mem_positiveWeightSpan (g : rationalPoints G) :
    GenericLie.equiv 𝒪[F] G (P.doubleRootPointLie hP α h2a g) ∈
      RelativeRoot.positiveWeightSpan P.i (2 • α.1) := by
  classical
  unfold doubleRootPointLie rootPointLie
  split_ifs with h
  · exact RelativeRoot.map_mem_of_hasLieImage 𝒪[F]
      (P.rootGroupInclusion_isRepresentedBy (P.doubleRelativeRoot α h2a))
      (P.rootGroupInclusion_hasLieImage (P.doubleRelativeRoot α h2a)) _
  · rw [LinearEquiv.map_zero]
    exact Submodule.zero_mem _

/-- The values of the two point-to-Lie maps lie in independent weight spaces: a sum of a value
of `rootQuotientPointLie` and a value of `doubleRootPointLie` vanishes only if both do. -/
theorem doubleRootPointLie_eq_zero_of_add_eq_zero {g w : rationalPoints G}
    (h : P.rootQuotientPointLie hP α h2a g + P.doubleRootPointLie hP α h2a w = 0) :
    P.doubleRootPointLie hP α h2a w = 0 := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hX := P.rootQuotientPointLie_mem_weightSpace hP α h2a g
  have hY := P.doubleRootPointLie_mem_positiveWeightSpan hP α h2a w
  have hXY : GenericLie.equiv 𝒪[F] G (P.rootQuotientPointLie hP α h2a g) =
      -GenericLie.equiv 𝒪[F] G (P.doubleRootPointLie hP α h2a w) := by
    have h' := congrArg (GenericLie.equiv 𝒪[F] G) h
    rw [LinearEquiv.map_add, LinearEquiv.map_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hX2 : GenericLie.equiv 𝒪[F] G (P.rootQuotientPointLie hP α h2a g) ∈
      RelativeRoot.positiveWeightSpan P.i (2 • α.1) := by
    rw [hXY]
    exact Submodule.neg_mem _ hY
  have h0 := RelativeRoot.eq_zero_of_mem_weightSpace_of_mem_positiveWeightSpan_two_smul
    P.isMaximalSplitTorus.isSplitSubtorus.1 P.i (P.relativeRoot_ne_zero α) hX hX2
  rw [LinearEquiv.map_eq_zero_iff] at h0
  rw [h0, zero_add] at h
  exact h

end Double

end Langlands.Geometry.Building.ParahoricBuildingData
