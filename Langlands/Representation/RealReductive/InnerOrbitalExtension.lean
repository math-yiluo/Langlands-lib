import Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionProof
import Langlands.Representation.RealReductive.SemiregularOrbitalDescentReduction
import Langlands.Representation.RealReductive.RankOneOrbitalProfileProof
import Langlands.Representation.RealReductive.SchwartzCompactApproximation
import Langlands.Representation.RealReductive.CartanCentralizerDescentProof
import Langlands.Representation.RealReductive.RankOneCentralizerMeasure
import Langlands.Representation.RealReductive.CayleySignedDenominatorProof
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralOfConstant
import Langlands.Representation.RealReductive.CompactCartanTestReductionProof
import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionProof
import Langlands.Representation.RealReductive.CompactCartanTestL1Proof
import Langlands.Representation.RealReductive.CompactCartanTestRadialProof
import Langlands.Representation.RealReductive.CompactCartanTestExtensionProof
import Langlands.Representation.RealReductive.ConstantTermContinuity
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionProof
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.HullTorusCentralizerProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalConstantTermProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightProof

/-! # Invariant integrals for connected groups of inner type -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open Module NormedSpace Langlands.LinearLieGroup Langlands.Shimura TorusCentralizer
open scoped Pointwise
open private IdentityComponentZariskiDense centralizerIn mem_centralizerIn dense_centralizer_finset
  from Langlands.Representation.RealReductive.HullTorusCentralizerProof
open private polynomial_comp_linear from
  Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

universe u v

namespace InnerOrbital

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Inner type with the identity component Zariski dense in the represented group. -/
def DenseInner : Prop := R.IsInnerType ∧ IdentityComponentZariskiDense R.toUnits.range

theorem of_connected (h : R.IsInnerType) [ConnectedSpace G] : DenseInner R := by
  have := R.rangeEquiv.surjective.connectedSpace R.rangeEquiv.continuous
  exact ⟨h, fun _ _ hzero u hu => hzero ⟨u, hu⟩
    (isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ _))⟩

private theorem inner :
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), DenseInner R → R.IsInnerType :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- Translate the polynomial by a representative of the given component. -/
private theorem polynomial_zero (hR : DenseInner R)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (g : G)
    (hzero : ∀ x ∈ connectedComponent g, p (R.toUnits x) = 0) :
    ∀ x : G, p (R.toUnits x) = 0 := by
  let e := R.rangeEquiv.toHomeomorph
  have he (x : G) : (e x : Aˣ) = R.toUnits x := rfl
  have he1 : e 1 = 1 := Subtype.ext ((he 1).trans (map_one _))
  have he1inv : e.symm 1 = 1 := by rw [← he1, e.symm_apply_apply]
  let q (x : A) := p ((R.toUnits g : A) * x)
  have hq : q ∈ polynomialFunctions A :=
    polynomial_comp_linear (LinearMap.mulLeft ℝ (R.toUnits g : A)) hp
  have hqzero (u : R.toUnits.range) (hu : u ∈ connectedComponent (1 : R.toUnits.range)) :
      q (u : Aˣ) = 0 := by
    have hx : e.symm u ∈ connectedComponent (1 : G) := by
      rw [← he1inv]
      exact e.symm.continuous.image_connectedComponent_subset 1 ⟨u, hu, rfl⟩
    have hgx : g * e.symm u ∈ connectedComponent g := by
      have heq : g • connectedComponent (1 : G) = connectedComponent g := by
        simpa only [mul_one] using smul_connectedComponent g (1 : G)
      rw [← heq]
      exact ⟨e.symm u, hx, rfl⟩
    have h := hzero _ hgx
    rw [map_mul, Units.val_mul, ← he (e.symm u), e.apply_symm_apply] at h
    exact h
  intro x
  have h := hR.2 q hq hqzero (R.toUnits (g⁻¹ * x)) ⟨_, rfl⟩
  change p ((R.toUnits g : A) * (R.toUnits (g⁻¹ * x) : A)) = 0 at h
  rwa [← Units.val_mul, ← map_mul, mul_inv_cancel_left] at h

/-- In the represented group the Levi is exactly the centralizer of the split part.
Use the torus centralizer argument inside that range. -/
private theorem levi {R : RealReductiveGroup A G} (P : ParabolicPair R)
    (hR : DenseInner R) : DenseInner P.leviGroup := by
  refine ⟨P.leviGroup_isInnerType adjointTorusCentralizerStatement hR.1, ?_⟩
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  let S : Set A := P.splitPart
  have hL : P.leviGroup.toUnits.range = centralizerIn R.toUnits.range S := by
    ext u
    rw [mem_centralizerIn]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.val, rfl⟩, (P.mem_leviHull.mp (P.leviGroup.toUnits_mem_hull g)).2⟩
    · rintro ⟨⟨g, rfl⟩, h⟩
      have hg := ((centralizerRealReductive A G R P).1.2.2.2.1 g).mpr
        (P.mem_leviHull.mpr ⟨R.toUnits_mem_hull _, h⟩)
      exact ⟨⟨g, hg⟩, rfl⟩
  have hfg : (Submodule.span ℝ S).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have hC : centralizerIn R.toUnits.range S = centralizerIn R.toUnits.range (s : Set A) := by
    ext u
    rw [mem_centralizerIn, mem_centralizerIn]
    refine and_congr_right fun _ => ⟨fun h X hX => h X (hs hX), fun h X hX => ?_⟩
    have hle : Submodule.span ℝ (s : Set A) ≤ (commutator (u : A)).eigenspace 0 :=
      Submodule.span_le.mpr fun Y hY => (mem_eigenspace_zero_iff _ _).mpr (h Y hY).symm
    exact ((mem_eigenspace_zero_iff _ _).mp (hle (hspan ▸ Submodule.subset_span hX))).symm
  rw [hL, hC]
  refine dense_centralizer_finset R.dagger R.dagger_isPositive R.isClosed_range hR.2 s ?_ ?_
  · intro X hX
    have hXlie := P.splitPart_le (hs hX)
    have hXdagger := P.dagger_eq X (hs hX)
    refine ⟨hXdagger, fun t => ?_⟩
    obtain ⟨g, hg⟩ := R.mem_lieAlgebra.mp hXlie t
    have he : R.toUnits g = expUnit A (t • X) := Units.ext (hg.trans (coe_expUnit A _).symm)
    exact ⟨g, he⟩
  · exact fun X hX Y hY => P.commute X (hs hX) Y (hs hY)

open Filter _root_.Topology
private theorem compactApproximationInSubmodule :
    SchwartzSubmoduleCompactApproximationStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR d f
  obtain ⟨g, hg, hlim⟩ :=
    schwartzCompactApproximation A G R hR d f.val (mem_schwartzSubmodule_iff.mp f.2)
  let a : ℕ → schwartzSubmodule d := fun j =>
    ⟨g j, mem_schwartzSubmodule_iff.mpr (hg j).1⟩
  refine ⟨a, fun j => (hg j).2, ?_⟩
  rintro ⟨left, right, r⟩
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim left right r.val)
  rw [ENNReal.toReal_zero] at ht
  have hs : Tendsto (fun j => schwartzSeminormFamily d (left, right, r) (f - a j))
      atTop (𝓝 0) := ht
  refine hs.congr' (Eventually.of_forall fun j => ?_)
  rw [← neg_sub (a j) f, map_neg_eq_map]

/-- Assemble the reductions before changing the group hypothesis. -/
private theorem extension_of_weight
    (hw : ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
      RegularOrbitalWeightIntegrableStatement R) :
    InvariantIntegralExtensionStatement.{u,v} := by
  have compact := compactCartanTestReduction hw compactApproximationInSubmodule
    (compactCartanTestEstimateReduction compactCartanTestL1 compactCartanTestRadial)
    compactCartanTestExtension
  have parametric := parametricCompactCartanInvariantIntegralOfConstant compact
  have reg := invariantIntegralRegularityReduction hw compact parametric constantTermContinuity
    invariantIntegralLeviReduction
  have descent := semiregularOrbitalDescentReduction.{u,v} cartanCentralizerDescent
    rankOneCentralizerMeasure cayleySignedDenominator
  have jump := invariantIntegralJumpRelationReduction reg (invariantIntegralJumpIdentityReduction
    descent rankOneOrbitalProfile reg schwartzCompactApproximation)
  exact invariantIntegralExtensionReduction hw compact parametric constantTermContinuity
    invariantIntegralLeviReduction jump

open Lean Meta Elab Tactic

/- Each changed constant is represented at its original universe parameters. For
unchanged constants a cached `none` avoids traversing their dependencies again. -/
private abbrev Substitutions := NameMap (Option (List Name × Expr))

private def substConstants (s : Substitutions) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      let some (ls, e') ← s.find? n | none
      return e'.instantiateLevelParams ls us
    | _ => none

/-- The hypothesis and the three places where its mathematical content is needed. -/
private def baseChange : Name → Option Name
  | ``IsConnectedRealPoints => some ``DenseInner
  | ``connectedRealPointsInnerType => some ``inner
  | ``polynomial_eq_zero_of_eq_zero_on_connectedComponent => some ``polynomial_zero
  | ``ParabolicPair.leviGroup_isConnectedRealPoints_of_connectedRealPoints => some ``levi
  | _ => none

/-- Replay the affected declarations under the four substitutions above. Unchanged
lemma statements can use the original proof. Definitions may change even if their
type is unaffected, so traverse their bodies as well. -/
private partial def replay (n : Name) : StateT Substitutions MetaM Bool := do
  unless (`Langlands.RealReductive).isPrefixOf (privateToUserName n) do return false
  if let some b := (← get).find? n then return b.isSome
  modify (·.insert n none)
  let ci ← getConstInfo n
  let ls := ci.levelParams
  if let some n' := baseChange n then
    modify (·.insert n (some (ls, mkConst n' (ls.map Level.param))))
    return true
  let mut changed := false
  for a in ci.type.getUsedConstants do
    if ← replay a then changed := true
  unless changed || ci.isDefinition do return false
  let some val := ci.value? true | throwError "Missing body for {n}"
  for a in val.getUsedConstants do
    if ← replay a then changed := true
  unless changed do return false
  let type := substConstants (← get) ci.type
  let value := substConstants (← get) val
  let e ← try
    if ci.isDefinition then
      let name ← mkAuxDeclName `_adapted
      mkAuxDefinition name type value (compile := false)
    else
      let name ← mkAuxLemma ls type value (cache := false)
      pure (mkConst name (ls.map Level.param))
  catch err => throwError "While adapting {n}\n{err.toMessageData}"
  modify (·.insert n (some (ls, e)))
  return true

local elab "replay_extension" : tactic => withMainContext do
  let (_, s) ← (replay ``extension_of_weight).run {}
  let result := substConstants s (mkConst ``extension_of_weight [.param `u, .param `v])
  closeMainGoalUsing `replay_extension fun _ _ => pure result

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem dense_extension :
    (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
      RegularOrbitalWeightIntegrableStatement R) →
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    DenseInner R →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
          R.splitRank 𝔥 < R.splitRank 𝔥' →
          ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
            [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
            IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
            ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
              cartanOrbitalIntegral 𝔥' ν' (h : R.zeroGroup) f = 0) →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P Set.univ E ∧
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
          (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
            R.rhoCoverSchwartzSeminorm 𝔥 P Set.univ word r E < ⊤) ∧
          (HasCompactSupport f → HasCompactSupport E) := by replay_extension

/-- Extension on the rho cover for connected groups of inner type, assuming vanishing of
all regular orbital integrals on Cartans of strictly larger split rank. -/
theorem extension :
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType → ConnectedSpace G →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
        (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
          R.splitRank 𝔥 < R.splitRank 𝔥' →
          ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
            [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
            IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
            ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
              cartanOrbitalIntegral 𝔥' ν' (h : R.zeroGroup) f = 0) →
        ∃ E : R.rhoCover 𝔥 P → ℂ,
          R.IsRhoCoverSmoothOn 𝔥 P Set.univ E ∧
          (∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x) ∧
          (∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r →
            R.rhoCoverSchwartzSeminorm 𝔥 P Set.univ word r E < ⊤) ∧
          (HasCompactSupport f → HasCompactSupport E) := by
  intro A _ _ _ _ _ G _ _ _ R hI hG
  refine dense_extension ?_ A G R (of_connected R hI)
  intro B _ _ _ _ _ H _ _ _ S
  exact regularOrbitalWeightIntegrableReduction S (regularOrbitalIntegralTemperedReduction S
    (regularOrbitalConstantTerm S) constantTermContinuity
    (fun P => ellipticOrbitalWeight P.leviGroup))

end InnerOrbital

end Langlands.RealReductive
