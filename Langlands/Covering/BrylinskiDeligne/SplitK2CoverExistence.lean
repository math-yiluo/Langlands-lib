import Langlands.Covering.BrylinskiDeligne.SplitK2Cover
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessProof
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

/-! # Existence of the presented K₂ cover of split reductive points, and incarnation

For a split reductive group `G` over a field `k` with a pinning `p`, a simply connected derived
cover `C → D → G` with a compatible pinning `q`, a Chevalley model `M` of the pinned root datum
of `C` and a bisector datum `δ = (D, η)` for a Weyl-invariant quadratic form `Q`, the structure
`SplitK2Cover.SteinbergTorusCover q M δ E` is a central extension of `G(k)` by `K₂(k)` on the
group `E` with its maps from the full Steinberg group of `C(k)` and from the bisector cover of
`T(k)`.

* `SplitK2Cover.nonempty_steinbergTorusCover`: such a cover exists over every field, with no
  hypothesis: the four statements taken as hypotheses by
  `SplitK2Cover.exists_steinbergTorusCover` are supplied by their proofs.
* `SplitK2Cover.existsUnique_steinbergTorusCover`: existence together with uniqueness up to an
  isomorphism compatible with both maps.
* `SplitK2Cover.presentedCoverGroup`, `SplitK2Cover.presentedCover`: a chosen cover.
* `IncarnationEssSurjStatement`: every lattice datum `(Q, 𝓔, φ)` is isomorphic to the incarnation
  of a bisector datum (Gan–Gao 2018, §2.6, after Weissman).
* `IncarnationFullyFaithfulStatement`: the morphisms of bisector data correspond bijectively to
  the isomorphisms of their incarnations (Gan–Gao 2018, §2.6).
* `SplitK2Cover.exists_cover_of_latticeDatum`: given the first statement, every lattice datum is
  incarnated by a bisector datum that has a presented cover.

The module states the two incarnation properties and proves neither.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

/-- **Essential surjectivity of the incarnation.** For a split pinning `p` over a field `F` and a
Weyl-invariant quadratic form `Q`, every lattice datum `(𝓔, φ)` for `Q`, on a group in any
universe, is isomorphic to the incarnation of some bisector datum `(D, η)` for `Q`. -/
def IncarnationEssSurjStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (Q : WeylInvariantQuadraticForm p) (E : Type v) [Group E]
    (𝔈 : LatticeDatum p Q E),
    ∃ δ : BisectorDatum p Q, Nonempty (LatticeDatum.Iso δ.incarnation 𝔈)

/-- **Full faithfulness of the incarnation.** For two bisector data `δ₁, δ₂` for the same `Q`,
sending a morphism `ξ : δ₁ ⟶ δ₂` to the isomorphism `ξ.incarnation` of the incarnations is a
bijection onto the isomorphisms of lattice data. -/
def IncarnationFullyFaithfulStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (Q : WeylInvariantQuadraticForm p) (δ₁ δ₂ : BisectorDatum p Q),
    Function.Bijective fun ξ : BisectorDatum.Hom δ₁ δ₂ => ξ.incarnation

namespace SplitK2Cover

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k) {Q : WeylInvariantQuadraticForm p}

/-- **Existence of the presented cover.** Over every field, for every simply connected derived
cover with a compatible pinning, every Chevalley model and every bisector datum, there is a
central extension of `G(k)` by `K₂(k)` with the maps and relations of `SteinbergTorusCover`. -/
theorem nonempty_steinbergTorusCover (δ : BisectorDatum p Q) :
    ∃ (E : Type u) (_ : Group E), Nonempty (SteinbergTorusCover q M δ E) :=
  exists_steinbergTorusCover q M δ pinnedFullSteinbergPresentation.{u}
    pinnedFullSteinbergUniversal.{u, u} pinnedFullSteinbergKernelSymbol.{u}
    SplitPinning.derivedCoverRootEquivariance.{u}

/-- **Existence and uniqueness of the presented cover.** A cover exists, and any two covers, on
groups in any universes, are isomorphic by an isomorphism compatible with the maps from the full
Steinberg group and from the bisector cover of the torus. -/
theorem existsUnique_steinbergTorusCover (δ : BisectorDatum p Q) :
    (∃ (E : Type u) (_ : Group E), Nonempty (SteinbergTorusCover q M δ E)) ∧
      ∀ {E : Type v} [Group E] {E' : Type w} [Group E'] (S : SteinbergTorusCover q M δ E)
        (S' : SteinbergTorusCover q M δ E'),
        ∃ f : E ≃* E', (∀ g, f (S.steinbergHom g) = S'.steinbergHom g) ∧
          ∀ e, f (S.torusHom e) = S'.torusHom e :=
  ⟨nonempty_steinbergTorusCover q M δ, fun S S' => steinbergTorusCoverUnique.{u, v, w} q M δ S S'⟩

/-- The group of a chosen presented cover. -/
def presentedCoverGroup (δ : BisectorDatum p Q) : Type u :=
  Classical.choose (nonempty_steinbergTorusCover q M δ)

/-- The group structure of `presentedCoverGroup`. -/
instance instGroupPresentedCoverGroup (δ : BisectorDatum p Q) :
    Group (presentedCoverGroup q M δ) :=
  Classical.choose (Classical.choose_spec (nonempty_steinbergTorusCover q M δ))

/-- A chosen presented cover of `G(k)` by `K₂(k)` for the bisector datum `δ`. -/
def presentedCover (δ : BisectorDatum p Q) :
    SteinbergTorusCover q M δ (presentedCoverGroup q M δ) :=
  Classical.choice (Classical.choose_spec (Classical.choose_spec
    (nonempty_steinbergTorusCover q M δ)))

/-- Given essential surjectivity of the incarnation, every lattice datum `(𝓔, φ)` for `Q` is
isomorphic to the incarnation of a bisector datum which has a presented cover. -/
theorem exists_cover_of_latticeDatum (hI : IncarnationEssSurjStatement.{u, v}) {E : Type v}
    [Group E] (𝔈 : LatticeDatum p Q E) :
    ∃ δ : BisectorDatum p Q, Nonempty (LatticeDatum.Iso δ.incarnation 𝔈) ∧
      ∃ (E' : Type u) (_ : Group E'), Nonempty (SteinbergTorusCover q M δ E') := by
  obtain ⟨δ, hδ⟩ := hI k G p Q E 𝔈
  exact ⟨δ, hδ, nonempty_steinbergTorusCover q M δ⟩

end SplitK2Cover

end Langlands.Covering.BrylinskiDeligne
