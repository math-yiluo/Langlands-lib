import Langlands.Covering.BrylinskiDeligne.SplitAdelicCover
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverExistence
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverFieldChangeProof
import Langlands.GroupScheme.Reductive.SplitPinningBaseChangeProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChangeProof
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel
import Langlands.Covering.BrylinskiDeligne.NumberFieldIntegralLiftProof
import Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCoverIntegralLift

/-! # Local data of a presented cover over every field extension

For a cover `S` of `G(k)` by `K₂(k)` presented by generators and relations, and a field
extension `K / k`, local data of `S` over `K` (`SplitAdelicCover.LocalData`) consist of base
changes of the pinnings, a Chevalley model over `K`, a presented cover of `G(K)` and a change of
field from `S` to it. This file shows that they exist and uses a choice of them at every place
to attach an adelic cover to `S` with no further input.

* `SplitAdelicCover.LocalDatum`: local data together with the group carrying the cover over `K`.
* `SplitAdelicCover.nonempty_localDatum`: local data exist over every extension when `k`
  satisfies Steinberg's condition; `nonempty_localDatum_of_infinite` for infinite `k`.
* `SplitAdelicCover.localDatum`: a choice of local data.
* `NumberFieldSplitAdelicCover.localData`, `canonicalCover`: over a number field, the chosen
  local data at all places and the adelic cover they define;
  `canonicalCover_central_and_rationalLift_injective`.
* `FunctionFieldSplitAdelicCover.infinite_of_ratFuncAlgebra`, `localData`, `canonicalCover`,
  `canonicalCover_central_and_rationalLift_injective`: the same over a function field of a curve
  over a finite field.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RestrictedProduct

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitAdelicCover

open SplitK2Cover

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E]

/-- Local data of `S` over `K` together with the group carrying the cover over `K`. -/
structure LocalDatum (S : SteinbergTorusCover q M δ E) (K : Type u) [Field K] [Algebra k K] where
  /-- The group carrying the cover of `G(K)`. -/
  carrier : Type u
  /-- Its group structure. -/
  [group : Group carrier]
  /-- The local data. -/
  data : LocalData S K carrier

attribute [instance] LocalDatum.group

/-- **Existence of local data.** If `k` satisfies Steinberg's condition for the root system of
the cover, every cover `S` of `G(k)` by `K₂(k)` has local data over every field extension. -/
theorem nonempty_localDatum (S : SteinbergTorusCover q M δ E) (K : Type u) [Field K]
    [Algebra k K] (hk : SteinbergFieldCondition q) : Nonempty (LocalDatum S K) := by
  obtain ⟨pK⟩ := SplitPinning.baseChangeExists k K G p
  obtain ⟨qK⟩ := SplitPinning.DerivedCoverPinning.baseChangeExists k K G D C p d π h q pK
  obtain ⟨EK, _, ⟨SK⟩⟩ := nonempty_steinbergTorusCover qK.toDerivedCoverPinning
    qK.toDerivedCoverPinning.pinning.chevalleyGroup (δ.baseChange pK)
  obtain ⟨φ⟩ := SteinbergTorusCover.fieldChangeExists S SK hk
  let L : LocalData S K EK :=
    { pK := pK, qK := qK, CDK := _, MK := _, cover := SK, change := φ }
  exact ⟨{ carrier := EK, data := L }⟩

/-- A choice of local data of `S` over `K`, for `k` satisfying Steinberg's condition. -/
def localDatum (S : SteinbergTorusCover q M δ E) (K : Type u) [Field K] [Algebra k K]
    (hk : SteinbergFieldCondition q) : LocalDatum S K :=
  Classical.choice (nonempty_localDatum S K hk)

/-- Over an infinite field, every cover has local data over every field extension. -/
theorem nonempty_localDatum_of_infinite [Infinite k] (S : SteinbergTorusCover q M δ E)
    (K : Type u) [Field K] [Algebra k K] : Nonempty (LocalDatum S K) :=
  nonempty_localDatum S K (Or.inl inferInstance)

end Langlands.Covering.BrylinskiDeligne.SplitAdelicCover

namespace Langlands.Covering.BrylinskiDeligne.NumberFieldSplitAdelicCover

open SplitK2Cover SplitAdelicCover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup K} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The chosen local data of `S` at the place `v` of the number field `K`. -/
def localDatum (v : NumberFieldPlace K) : LocalDatum S (placeCompletion K v) :=
  SplitAdelicCover.localDatum S (placeCompletion K v) (Or.inl inferInstance)

/-- The family of the chosen local data of `S` at the places of `K`. -/
def localData (v : NumberFieldPlace K) :
    LocalData S (placeCompletion K v) (localDatum S v).carrier :=
  (localDatum S v).data

/-- **The adelic cover attached to `S`**, for the chosen local data. -/
abbrev canonicalCover : Type _ :=
  Cover hζ (localData S) integralLiftStatement

/-- The adelic cover attached to `S` is a central extension of the adelic points by `μ_n(K)`, and
its splitting over `G(K)` is injective. -/
theorem canonicalCover_central_and_rationalLift_injective :
    (extension hζ (localData S) integralLiftStatement).inl.range ≤
        Subgroup.center (canonicalCover hζ S) ∧
      Function.Injective (rationalLift hζ (localData S) integralLiftStatement) :=
  ⟨central hζ (localData S) integralLiftStatement,
    rationalLift_injective hζ (localData S) integralLiftStatement⟩

end Langlands.Covering.BrylinskiDeligne.NumberFieldSplitAdelicCover

attribute [local instance 2000] Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionField
  Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionAlgebra

namespace Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover

open SplitK2Cover SplitAdelicCover Langlands.Global

/-- A field receiving a ring map from the rational function field `k(t)` is infinite; in
particular, so is every function field over a finite field `k`. -/
theorem infinite_of_ratFuncAlgebra (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] : Infinite F :=
  Infinite.of_injective
    (fun x : Polynomial k => algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) x))
    ((algebraMap (RatFunc k) F).injective.comp (RatFunc.algebraMap_injective k))

variable (k : Type u) {F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The chosen local data of `S` at the place `v` of the function field `F`. -/
def localDatum (v : AlgebraicCurve.Place k F) : LocalDatum S (curvePlaceCompletion v) :=
  SplitAdelicCover.localDatum S (curvePlaceCompletion v)
    (Or.inl (infinite_of_ratFuncAlgebra k (F := F)))

/-- The family of the chosen local data of `S` at the places of `F`. -/
def localData (v : AlgebraicCurve.Place k F) :
    LocalData S (curvePlaceCompletion v) (localDatum k S v).carrier :=
  (localDatum k S v).data

/-- **The adelic cover attached to `S`**, for the chosen local data. -/
abbrev canonicalCover : Type _ :=
  Cover k hζ (localData k S) integralLiftStatement

/-- The adelic cover attached to `S` is a central extension of the adelic points by `μ_n(F)`, and
its splitting over `G(F)` is injective. -/
theorem canonicalCover_central_and_rationalLift_injective :
    (extension k hζ (localData k S) integralLiftStatement).inl.range ≤
        Subgroup.center (canonicalCover k hζ S) ∧
      Function.Injective (rationalLift k hζ (localData k S) integralLiftStatement) :=
  ⟨central k hζ (localData k S) integralLiftStatement,
    rationalLift_injective k hζ (localData k S) integralLiftStatement⟩

end Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover
