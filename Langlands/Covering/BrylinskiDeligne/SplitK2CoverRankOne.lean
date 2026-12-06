import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout
import Langlands.GroupScheme.SimplyConnected.CentralReductiveSection
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.SpecialLinearTorus

/-! # Covers by `K₂` of simply connected groups of rank one, and of `SL₂`

* `IsSimplyConnected.isSimplyConnectedDerivedCover_id`: a simply connected semisimple group `G`
  is its own simply connected derived cover, `𝟙 G` and `𝟙 G` satisfying
  `IsSimplyConnectedDerivedCover`; `SpecialLinear.isSimplyConnectedDerivedCover_id` is the case
  of `SL_n`.
* `RankOneRootSL2HomBijectiveStatement` (stated, not proved here): if `π ≫ d` is an isomorphism
  and the root system of `C` has exactly two roots, then `rootSL2Hom q M α` is bijective for
  each root `α`.
* `SpecialLinearTwoKubotaEquivStatement` and `SpecialLinearTwoKubotaPushoutEquivStatement`
  (stated, not proved here): for `G = SL₂` with `d = π = 𝟙`, every pinning and every cover
  `S : SteinbergTorusCover q M δ E`, the extension `E` is isomorphic to Kubota's cover of
  `SL(2, k)` for `{a, b}^{−Q(α^∨)}`, and its push-out along a Steinberg symbol `s` to Kubota's
  cover for `s(a, b)^{−Q(α^∨)}`, by isomorphisms lying over `rootSL2Hom q M α`, equal to the
  identity on the coefficients and sending the unitriangular sections to the root lifts.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false

namespace Langlands.GroupScheme

/-- A simply connected semisimple group is its own simply connected derived cover: the identity
of `G` is the inclusion of the derived subgroup and the simply connected cover. -/
theorem IsSimplyConnected.isSimplyConnectedDerivedCover_id {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsSimplyConnected G) :
    IsSimplyConnectedDerivedCover (𝟙 G) (𝟙 G) where
  isConnectedReductive := hG.isSemisimple.isConnectedReductive
  isDerivedSubgroup :=
    ⟨(derivedSubgroup_total_admissible G).1,
      (SubgroupFunctor.range_id G).trans (semisimplePerfect k G hG.isSemisimple).symm⟩
  isSimplyConnectedCover :=
    { isSemisimple := hG.isSemisimple
      isSimplyConnected := hG
      isCentralIsogeny := isCentralIsogeny_of_isIso _
      universal := by
        intro H f hH hf
        have : IsIso f := hG.central_isogeny_isIso H f hH hf
        refine ⟨inv f, IsIso.inv_hom_id f, fun a ha => ?_⟩
        rw [← cancel_mono f, ha, IsIso.inv_hom_id] }

/-- `SL_n` is its own simply connected derived cover. -/
theorem SpecialLinear.isSimplyConnectedDerivedCover_id (n : Type) [Fintype n] [DecidableEq n]
    [Nonempty n] (k : Type u) [Field k] :
    IsSimplyConnectedDerivedCover (𝟙 (SpecialLinear.groupScheme n (CommRingCat.of k)))
      (𝟙 (SpecialLinear.groupScheme n (CommRingCat.of k))) :=
  (SpecialLinear.isSimplyConnected n k).isSimplyConnectedDerivedCover_id

end Langlands.GroupScheme

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

attribute [local instance] Langlands.trivialCoefficientAction

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-- **The `SL₂` of a root of a simply connected group of rank one is the whole group.** For
every field `k` and all data of a split pinning with simply connected derived cover such that
`π ≫ d : C → G` is an isomorphism (so `G` is semisimple and simply connected) and the root
system of `C` has exactly two roots, the homomorphism `rootSL2Hom q M α : SL(2, k) → G(k)` is
bijective for every root `α`. -/
def RankOneRootSL2HomBijectiveStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    (M : CD.toChevalleyData.ChevGroup k),
    IsIso (π ≫ d) → Nat.card q.pinning.rootIndex = 2 →
      ∀ α : q.pinning.rootIndex, Function.Bijective (rootSL2Hom q M α)

/-- **Covers of `SL₂` by `K₂` are Kubota's covers.** Let `G = SL₂` over a field `k`, with
`d = π = 𝟙 G`. For every split pinning `p` of `G`, every compatible pinning `q`, all Chevalley
data `CD`, `M`, every Weyl-invariant quadratic form `Q` with bisector datum `δ`, every cover
`S : SteinbergTorusCover q M δ E` and every root `α`, there is an isomorphism of groups from
Kubota's cover of `SL(2, k)` for `{a, b}^{−Q(α^∨)}` onto `E`, lying over `rootSL2Hom q M α`,
equal to the identity on `K₂(k)`, and sending the sections at the upper and lower unitriangular
matrices to the root lifts of `α` and `−α`. -/
def SpecialLinearTwoKubotaEquivStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {p : SplitPinning (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k))}
    {q : p.DerivedCoverPinning (𝟙 _) (𝟙 _) (SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) k)}
    {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    (α : q.pinning.rootIndex),
    ∃ f : KubotaCover (rootKubotaSymbol Q α) ≃* E,
      (∀ x, S.extension.rightHom (f x) =
        rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x)) ∧
      (∀ b, f (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) = S.extension.inl b) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
          (SplitExistence.sl2Upper t)) = S.rootLift α t) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
          (SplitExistence.sl2Lower t)) =
        S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t)

/-- **Push-outs of covers of `SL₂` are Kubota's covers.** In the setting of
`SpecialLinearTwoKubotaEquivStatement`, for every Steinberg symbol `s : SteinbergSymbol k A`
there is an isomorphism of groups from Kubota's cover of `SL(2, k)` for `s(a, b)^{−Q(α^∨)}`
onto the push-out `SplitK2CoverPushout.Cover S s`, lying over `rootSL2Hom q M α`, equal to the
identity on `A`, and sending the sections at the upper and lower unitriangular matrices to the
pushed-out root lifts of `α` and `−α`. For a local field and the Hilbert symbol this identifies
the local cover of `SL₂(k)` with Kubota's. -/
def SpecialLinearTwoKubotaPushoutEquivStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {p : SplitPinning (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k))}
    {q : p.DerivedCoverPinning (𝟙 _) (𝟙 _) (SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) k)}
    {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) (α : q.pinning.rootIndex),
    ∃ f : KubotaCover (rootKubotaPushoutSymbol Q α s) ≃* SplitK2CoverPushout.Cover S s,
      (∀ x, (SplitK2CoverPushout.extension S s).rightHom (f x) =
        rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) x)) ∧
      (∀ a, f (inl (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) a) =
        (SplitK2CoverPushout.extension S s).inl a) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaPushoutSymbol Q α s))
          (SplitExistence.sl2Upper t)) = SplitK2CoverPushout.rootLift S s α t) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaPushoutSymbol Q α s))
          (SplitExistence.sl2Lower t)) =
        SplitK2CoverPushout.rootLift S s ((chevalleySteinbergData CD .atLeastTwo).opposite α) t)

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
