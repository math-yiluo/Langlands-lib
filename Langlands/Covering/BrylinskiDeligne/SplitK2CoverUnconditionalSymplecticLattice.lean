import Langlands.Covering.BrylinskiDeligne.TypeCQuadraticFormProof
import Langlands.Covering.BrylinskiDeligne.PushoutSplitIffOfCorootValueOneProof
import Langlands.Covering.BrylinskiDeligne.IncarnationEssSurjProof

/-!
# Splitting symplectic cover push-outs and realizing lattice data

The splitting criterion for `Sp_{2(r+1)}` follows from `typeCQuadraticForm` and
`SplitK2Cover.pushoutSplitIffOfCorootValueOne`. Existence of a presented cover for every
lattice datum follows from `incarnationEssSurj` and `SplitK2Cover.exists_cover_of_latticeDatum`.

## Main results

* `SplitK2Cover.exists_symplecticPinning_pushout_split_iff`: for every field `k` and every `r`,
  the split symplectic group `Sp_{2(r+1)}` over `k` has a split pinning with Cartan matrix
  `C_{r+1}` and a Weyl-invariant quadratic form `Q` with `Q(α_{last}^∨) = 1`, such that the
  push-out of every presented cover for `Q` along a Steinberg symbol `s` has a homomorphic
  section if and only if `s` is trivial.
* `SplitK2Cover.exists_presentedCover_of_latticeDatum`: every lattice datum `(Q, 𝓔, φ)` is
  isomorphic to the incarnation of a bisector datum `δ` for which a presented cover exists.
-/

set_option autoImplicit false

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

attribute [local instance] SplitPinning.isReduced in
/-- **Push-out splitting criterion for `Sp_{2(r+1)}`.** The split symplectic group over `k`
has a split pinning `p` whose coroots span the
cocharacter lattice, a numbering `e` of the simple roots giving the Cartan matrix `C_{r+1}`, and a
Weyl-invariant quadratic form `Q` with `Q(α_{last}^∨) = 1` at the coroot of the long simple root,
such that for all derived cover data over `p`, every cover `S : SteinbergTorusCover q M δ E` and
every Steinberg symbol `s`, the push-out along `s` has a homomorphic section if and only if `s`
is trivial. -/
abbrev SymplecticPushoutSplitCriterion (k : Type u) [Field k] (r : ℕ) : Prop :=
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
          ∀ a b : kˣ, s a b = 1

/-- The symplectic push-out criterion follows from the type C quadratic form and the splitting
criterion at a coroot of quadratic value one. -/
theorem exists_symplecticPinning_pushout_split_iff (k : Type u) [Field k] (r : ℕ) :
    SymplecticPushoutSplitCriterion.{u, v, w} k r :=
  symplecticPushout_split_iff typeCQuadraticForm.{u} pushoutSplitIffOfCorootValueOne.{u, v, w}
    k r

section LatticeDatum

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k) {Q : WeylInvariantQuadraticForm p}

/-- **Every lattice datum has a presented cover.** Every lattice datum `(𝓔, φ)` for `Q`, on a
group in any universe, is isomorphic to the incarnation of a bisector datum `δ` for `Q` for which
a presented cover `SteinbergTorusCover q M δ E'` exists. This is `exists_cover_of_latticeDatum`
with its hypothesis supplied by `incarnationEssSurj`. -/
theorem exists_presentedCover_of_latticeDatum {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E) :
    ∃ δ : BisectorDatum p Q, Nonempty (LatticeDatum.Iso δ.incarnation 𝔈) ∧
      ∃ (E' : Type u) (_ : Group E'), Nonempty (SteinbergTorusCover q M δ E') :=
  exists_cover_of_latticeDatum q M incarnationEssSurj.{u, v} 𝔈

end LatticeDatum

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
