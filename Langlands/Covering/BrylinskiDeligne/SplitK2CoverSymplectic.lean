import Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout
import Langlands.Covering.BrylinskiDeligne.KubotaCover
import Langlands.GroupScheme.SymplecticMatrix.TypeCPinning

/-! # Covers of `Sp₂ᵣ`: the quadratic forms of type `C` and splitting of push-outs

* `TypeCQuadraticFormStatement` (stated, not proved here): for a reduced root datum whose
  coroots span the cocharacter lattice and whose Cartan matrix on a base is `C_{r+1}`, every
  integer `m` is the value at the coroot of the long simple root of exactly one integral
  quadratic form invariant under the coreflections; and every such form takes the value
  `m = Q(α_{last}^∨)` at the coroot of every long root and the value `2 m` at the coroot of every
  short root.
* `KubotaCoverSplitIffStatement` (stated, not proved here): Kubota's cover of `SL(2, F)` for a
  Steinberg symbol `s` has a homomorphic section if and only if `s` is trivial.
* `PushoutSplittingSymbolStatement` (stated, not proved here): if the push-out of a cover
  `S : SteinbergTorusCover q M δ E` along a Steinberg symbol `s` has a homomorphic section, then
  `s(a, b)^{Q(α^∨)} = 1` for every root `α` and all `a`, `b`.
* `PushoutSplitIffOfCorootValueOneStatement` (stated, not proved here): if `Q(α^∨) = 1` for some
  root `α`, the push-out along `s` has a homomorphic section if and only if `s` is trivial.
* `symplecticPushout_split_iff` (proved from `TypeCQuadraticFormStatement` and
  `PushoutSplitIffOfCorootValueOneStatement`): `Sp_{2(r+1)}` over every field has a split
  pinning with a Weyl-invariant form `Q` of type `C_{r+1}` taking the value `1` at the coroot
  of the long simple root, and for this `Q` the push-out of every cover along `s` has a
  homomorphic section if and only if `s` is trivial.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

/-- **Weyl-invariant quadratic forms in type `C_{r+1}`.** Let `P` be a reduced root datum whose
coroots span the cocharacter lattice `Y`, with a base `b` whose simple roots are numbered by
`e : b.support ≃ Fin (r + 1)` so that `P.pairing i j = ⟨α_i, α_j^∨⟩` is the entry of
`CartanMatrix.C (r + 1)` at `(e i, e j)`. That matrix has the entry `-2` at `(r, r - 1)` for
`r ≥ 1`, so the last simple root, numbered `Fin.last r`, is the long one. Then

1. for every integer `m` there is exactly one integral quadratic form on `Y` invariant under
   all coreflections whose value at the coroot of the last simple root is `m`;
2. every such invariant form `Q` takes the value `Q(α_{last}^∨)` at the coroot of each root `i`
   whose pairings `⟨i, j^∨⟩` with all coroots are even (the long roots), and the value
   `2 Q(α_{last}^∨)` at the coroot of each root having an odd pairing with some coroot (the short
   roots). -/
def TypeCQuadraticFormStatement : Prop :=
  ∀ (I X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite I]
    (P : RootDatum I X Y) [P.IsReduced] (b : P.Base) (r : ℕ) (e : b.support ≃ Fin (r + 1)),
    P.corootSpan ℤ = ⊤ →
    (∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)) →
    (∀ m : ℤ, ∃! Q : QuadraticForm ℤ Y,
        (∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) ∧
          Q (P.coroot (e.symm (Fin.last r))) = m) ∧
    ∀ Q : QuadraticForm ℤ Y, (∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) →
      ∀ i : I,
        ((∀ j : I, Even (P.pairing i j)) →
            Q (P.coroot i) = Q (P.coroot (e.symm (Fin.last r)))) ∧
        ((∃ j : I, Odd (P.pairing i j)) →
            Q (P.coroot i) = 2 * Q (P.coroot (e.symm (Fin.last r))))

attribute [local instance] Langlands.trivialCoefficientAction in
/-- **Kubota's cover splits only for the trivial symbol.** For every field `F` and every
Steinberg symbol `s` with values in a commutative group `A`, Kubota's cover of `SL(2, F)` for
`s` has a homomorphic section of its projection if and only if `s(a, b) = 1` for all `a`, `b`. -/
def KubotaCoverSplitIffStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (s : SteinbergSymbol F A),
    (∃ σ : SL(2, F) →* KubotaCover s, ∀ g, projection (kubotaCocycle s) (σ g) = g) ↔
      ∀ a b : Fˣ, s a b = 1

end Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

attribute [local instance] Langlands.trivialCoefficientAction

/-- **A split push-out kills the symbol to the powers `Q(α^∨)`.** For every field `k`, all data
of a split pinning with simply connected derived cover, every cover
`S : SteinbergTorusCover q M δ E` and every Steinberg symbol `s` with values in a commutative
group `A`: if the push-out `SplitK2CoverPushout.extension S s` of `G(k)` by `A` has a
homomorphic section, then `s(a, b)^{Q(α^∨)} = 1` for every root `α` of `C`, with `α^∨` the
coroot of `G` matched with `α`, and all `a`, `b` in `kˣ`. -/
def PushoutSplittingSymbolStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A)
    (σ : rationalPoints G →* SplitK2CoverPushout.Cover S s),
    (∀ g, (SplitK2CoverPushout.extension S s).rightHom (σ g) = g) →
      ∀ (α : q.pinning.rootIndex) (a b : kˣ),
        s a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α)) = 1

/-- **Push-outs when `Q(α^∨) = 1` at some root.** In the setting of
`PushoutSplittingSymbolStatement`, if `Q(α^∨) = 1` for some root `α`, then the push-out
`SplitK2CoverPushout.extension S s` has a homomorphic section if and only if `s(a, b) = 1` for
all `a`, `b` in `kˣ`. -/
def PushoutSplitIffOfCorootValueOneStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A),
    (∃ α : q.pinning.rootIndex, Q.form (p.rootDatum.coroot (q.indexEquiv α)) = 1) →
      ((∃ σ : rationalPoints G →* SplitK2CoverPushout.Cover S s,
          ∀ g, (SplitK2CoverPushout.extension S s).rightHom (σ g) = g) ↔
        ∀ a b : kˣ, s a b = 1)

attribute [local instance] SplitPinning.isReduced in
/-- **The symplectic instance.** Assume `TypeCQuadraticFormStatement` and
`PushoutSplitIffOfCorootValueOneStatement`. For every field `k` and every `r`, the split
symplectic group `Sp_{2(r+1)}` over `k` has a split pinning `p` whose coroots span the
cocharacter lattice, with a numbering `e` of the simple roots giving the Cartan matrix
`C_{r+1}`, and a Weyl-invariant quadratic form `Q` with `Q(α_{last}^∨) = 1` at the coroot of the
long simple root, such that for all derived cover data over `p`, every cover
`S : SteinbergTorusCover q M δ E` and every Steinberg symbol `s`, the push-out along `s` has a
homomorphic section if and only if `s` is trivial. -/
theorem symplecticPushout_split_iff (hC : TypeCQuadraticFormStatement.{u})
    (hS : PushoutSplitIffOfCorootValueOneStatement.{u, v, w}) (k : Type u) [Field k] (r : ℕ) :
    ∃ (p : SplitPinning (SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)))
      (e : p.base.support ≃ Fin (r + 1)) (Q : WeylInvariantQuadraticForm p),
      p.rootDatum.corootSpan ℤ = ⊤ ∧
      (∀ a b : p.base.support, p.rootDatum.pairing a b = CartanMatrix.C (r + 1) (e a) (e b)) ∧
      Q.form (p.rootDatum.coroot (e.symm (Fin.last r))) = 1 ∧
      ∀ {D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom]
        {d : D ⟶ SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)} {π : C ⟶ D}
        {h : IsSimplyConnectedDerivedCover d π} {q : p.DerivedCoverPinning d π h}
        {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
        {M : CD.toChevalleyData.ChevGroup k} {δ : BisectorDatum p Q} {E : Type v} [Group E]
        (S : SteinbergTorusCover q M δ E) {A : Type w} [CommGroup A] (s : SteinbergSymbol k A),
        (∃ σ : rationalPoints (SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)) →*
            SplitK2CoverPushout.Cover S s,
            ∀ g, (SplitK2CoverPushout.extension S s).rightHom (σ g) = g) ↔
          ∀ a b : kˣ, s a b = 1 := by
  obtain ⟨p, hspan, e, hcartan⟩ := SymplecticMatrix.TypeCPinning.exists_splitPinning (r + 1) k
  obtain ⟨Q₀, ⟨hQ₀, hQ₀last⟩, -⟩ :=
    (hC _ _ _ p.rootDatum p.base r e hspan hcartan).1 1
  let Q : WeylInvariantQuadraticForm p :=
    { form := Q₀, weyl_invariant := (isWeylInvariant_iff_coreflection p Q₀).2 hQ₀ }
  refine ⟨p, e, Q, hspan, hcartan, hQ₀last, ?_⟩
  intro D C _ d π h q CD M δ E _ S A _ s
  exact hS S s ⟨q.indexEquiv.symm (e.symm (Fin.last r)), by simpa using hQ₀last⟩

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
