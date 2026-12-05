import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout
import Langlands.KTheory.MooreSymbol.SymbolApproximation

/-! # Restriction of a pushed-out cover to the `SL₂` of a root

Let `S : SteinbergTorusCover q M δ E` be a central extension of `G(k)` by `K₂(k)` and
`s : SteinbergSymbol k A` a Steinberg symbol, for instance the Hilbert symbol of a local field.
`SplitK2CoverPushout.Cover S s` is the push-out of `S` along `MilnorK2.lift s : K₂(k) → A`. For a
root `α` of the simply connected cover `C`:

* `rootKubotaPushoutSymbol Q α s`: the symbol `(a, b) ↦ s(a, b)^{−Q(α^∨)}`, the image of
  `rootKubotaSymbol Q α` under `MilnorK2.lift s` (`rootKubotaPushoutSymbol_apply`).
* `RootKubotaPushoutStatement` (stated, not proved here): there is a homomorphism from Kubota's
  cover `KubotaCover (rootKubotaPushoutSymbol Q α s)` to the push-out lying over
  `rootSL2Hom q M α`, equal to the identity on `A` and sending the sections at the upper and
  lower unitriangular matrices to the pushed-out root lifts of `α` and `−α`. In other words the
  pullback of the push-out along `rootSL2Hom q M α` is isomorphic to Kubota's cover of
  `SL(2, k)` for `s(a, b)^{−Q(α^∨)}` (Brylinski–Deligne §11.1; Kubota 1967, formula (2)).
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

attribute [local instance] Langlands.trivialCoefficientAction

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

section PushoutSymbol

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h}

/-- The symbol `(a, b) ↦ s(a, b)^{−Q(α^∨)}`: the image of `rootKubotaSymbol Q α` under
`MilnorK2.lift s`. -/
def rootKubotaPushoutSymbol (Q : WeylInvariantQuadraticForm p) (α : q.pinning.rootIndex)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) : SteinbergSymbol k A :=
  MooreSymbol.symbolMap (rootKubotaSymbol Q α) (MilnorK2.lift s)

theorem rootKubotaPushoutSymbol_apply (Q : WeylInvariantQuadraticForm p)
    (α : q.pinning.rootIndex) {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) (a b : kˣ) :
    rootKubotaPushoutSymbol Q α s a b =
      s a b ^ (-Q.form (p.rootDatum.coroot (q.indexEquiv α))) := by
  rw [rootKubotaPushoutSymbol, MooreSymbol.symbolMap_apply, rootKubotaSymbol,
    milnorSymbolZPow_apply, map_zpow, MilnorK2.lift_symbol]

end PushoutSymbol

/-- **Restriction of a pushed-out cover to the `SL₂` of a root** (Brylinski–Deligne §11.1;
Kubota 1967). For every field `k`, all data of a cover `S : SteinbergTorusCover q M δ E` of
`G(k)` by `K₂(k)`, every Steinberg symbol `s : SteinbergSymbol k A` and every root `α` of `C`,
there is a homomorphism `f` from Kubota's cover of `SL(2, k)` for the symbol
`s(a, b)^{−Q(α^∨)}` to the push-out `SplitK2CoverPushout.Cover S s` of `S` along
`MilnorK2.lift s`, such that `f` lies over `rootSL2Hom q M α`, is the identity on `A`, and sends
the sections at the upper and lower unitriangular matrices of parameter `t` to the pushed-out
root lifts of `α` and `−α`. -/
def RootKubotaPushoutStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) (α : q.pinning.rootIndex),
    ∃ f : KubotaCover (rootKubotaPushoutSymbol Q α s) →* SplitK2CoverPushout.Cover S s,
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
