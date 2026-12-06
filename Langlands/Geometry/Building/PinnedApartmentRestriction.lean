import Langlands.Geometry.Building.PinnedGaloisBuildingExtension
import Langlands.Geometry.Building.TorusRestrictedDepthTransport

/-! # Restriction of the normalized pinned apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K] [FiniteDimensional k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "hs" => torusCentralizerFactor_comp B.i hj
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "c" => (henselianRamificationIndex hv hH K : ℝ)
local notation "o" => B.chevalleyPoint hv hH P hj hjc
local notation "D" => henselianChevalleyApartment hv hH P
local notation "E" => normalizedSplitChevalleyApartment hv hH P
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P
local notation "o_K'" => normalizedSplitChevalleyOrigin hv hH P

private instance affineUpper : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance monoUpper : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

set_option maxHeartbeats 800000 in
/-- Torus and field restriction of the normalized pinned chart multiplies
every lower root value by the ramification index. -/
theorem pinnedApartmentExtension_restrict_value
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K)
    (x : B.Apartment) (a : characterLattice B.S) (g : rationalPoints G) :
    torusRestrictedRootFunctionFamily (B.isMaximalSplitTorus.isSplitSubtorus.1.baseChange b)
      P.isSplitTorus_baseChange hOpp (B.pinnedApartmentExtension hv hH P hj hjc x).isValuation
      s_K (characterLattice.baseChange b B.S a) (rationalExtend k K G g) =
        scaleTop c (x.val a g) := by
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  have hc : 0 < c := by
    exact_mod_cast (henselianRamificationIndex_spec hv hH K).1
  let y := B.splitApartmentExtension P.inclusion s hs P.isSplitTorus_baseChange D o o_K 1 x
  let z := B.pinnedApartmentExtension hv hH P hj hjc x
  have hnorm : z = KPApartmentData.scaleEquiv o_K o_K' hc y := by
    change (c • B.splitReducedDirection P.inclusion s hs P.isSplitTorus_baseChange
      (x -ᵥ o)) +ᵥ o_K' = _
    rw [KPApartmentData.scaleEquiv_apply]
    change _ = (c •
      (((1 : ℝ) • B.splitReducedDirection P.inclusion s hs P.isSplitTorus_baseChange
        (x -ᵥ o) +ᵥ o_K) -ᵥ o_K)) +ᵥ o_K'
    rw [vadd_vsub, one_smul]
  have hscale : ∀ a g, z.val a g = scaleTop c (y.val a g) := by
    rw [hnorm]
    exact KPApartmentData.scaleEquiv_value o_K o_K' hc
      (normalizedSplitChevalleyOrigin_scale hv hH P) y
  have hrestrict : B.splitTorusFieldRestriction P.inclusion s D P.isSplitTorus_baseChange hOpp y =
      x.val :=
    B.splitApartmentExtension_restrict P.inclusion s hs P.isSplitTorus_baseChange D o o_K
      hOpp rfl x
  rw [torusRestrictedRootFunctionFamily_scale _ _ hOpp y.isValuation z.isValuation hc hscale]
  exact congrArg (fun φ : RootFunctionFamily B.S G => scaleTop c (φ a g)) hrestrict

end Langlands.Geometry.Building.IntegerValuationBuildingData
