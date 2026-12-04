import Langlands.GroupScheme.Reductive.SplitPinningBaseChange
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # Base change of a pinning of the simply connected derived cover

Let `G` be a connected reductive group over a field `k` with a split pinning `p`, a simply
connected cover `π : C → D` of its derived subgroup `d : D → G`, and a split pinning `q` of `C`
on the preimage of the pinned torus with the same based roots (`DerivedCoverPinning`). For a field
extension `K / k` the base changes `d_K`, `π_K` form a simply connected derived cover of `G_K`
(`IsSimplyConnectedDerivedCover.fieldBaseChange`). Given a base change `p_K` of `p`, a base change
of `q` relative to `p_K` is a base change of the pinning of `C` that is, at the same time, a
derived-cover pinning of `C_K` for `p_K`, with root indices matched through those of `p`. The
module states that such base changes exist. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.GroupScheme.SplitPinning

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}

set_option hygiene false in
local notation "dK" => (GroupScheme.baseChange (baseMap k K)).map d
set_option hygiene false in
local notation "πK" => (GroupScheme.baseChange (baseMap k K)).map π

set_option hygiene false in
local notation "aK" => pK.pinning.derivedCoverChoice dK πK (h.fieldBaseChange K)

namespace DerivedCoverPinning

/-- A base change of the derived-cover pinning `q` relative to a base change `p_K` of `p`: a base
change `coverPinning` of the split pinning of `C`, an isomorphism of its torus with the preimage
of the torus of `p_K` in `C_K` over the inclusions, under which every root and coroot of
`coverPinning` corresponds to the root or coroot of `p_K` with the index obtained through
`coverPinning`, `q` and `p_K`. -/
structure BaseChange (q : p.DerivedCoverPinning d π h) (pK : p.BaseChange K) where
  /-- The base change of the split pinning of the simply connected cover. -/
  coverPinning : q.pinning.BaseChange K
  /-- Its torus is the preimage of the torus of `p_K`. -/
  torusIso : coverPinning.pinning.torus ≅ (aK).scTorus
  inclusion_eq : CommGroupScheme.groupHom torusIso.hom ≫ (aK).scInclusion =
    coverPinning.pinning.inclusion
  root_eq : ∀ i, (torusIso.hom ≫ (aK).scToTorus) ≫
      pK.pinning.rootDatum.root (pK.indexEquiv.symm (q.indexEquiv (coverPinning.indexEquiv i))) =
    coverPinning.pinning.rootDatum.root i
  coroot_eq : ∀ i, coverPinning.pinning.rootDatum.coroot i ≫
      (torusIso.hom ≫ (aK).scToTorus) =
    pK.pinning.rootDatum.coroot (pK.indexEquiv.symm (q.indexEquiv (coverPinning.indexEquiv i)))

namespace BaseChange

variable {K} {q : p.DerivedCoverPinning d π h} {pK : p.BaseChange K} (Q : q.BaseChange K pK)

/-- The correspondence of root indices of the base-changed cover pinning with those of `p_K`. -/
def indexEquiv : Q.coverPinning.pinning.rootIndex ≃ pK.pinning.rootIndex :=
  Q.coverPinning.indexEquiv.trans (q.indexEquiv.trans pK.indexEquiv.symm)

@[simp] theorem indexEquiv_apply (i : Q.coverPinning.pinning.rootIndex) :
    Q.indexEquiv i = pK.indexEquiv.symm (q.indexEquiv (Q.coverPinning.indexEquiv i)) :=
  rfl

theorem simple_iff (i : Q.coverPinning.pinning.rootIndex) :
    i ∈ Q.coverPinning.pinning.base.support ↔ Q.indexEquiv i ∈ pK.pinning.base.support := by
  rw [Q.coverPinning.simple_iff, q.simple_iff, pK.simple_iff, indexEquiv_apply,
    Equiv.apply_symm_apply]

/-- The derived-cover pinning of `C_K` for `p_K` whose split pinning is the base change of that
of `q`. -/
def toDerivedCoverPinning :
    pK.pinning.DerivedCoverPinning dK πK (h.fieldBaseChange K) where
  pinning := Q.coverPinning.pinning
  torusIso := Q.torusIso
  inclusion_eq := Q.inclusion_eq
  indexEquiv := Q.indexEquiv
  simple_iff := Q.simple_iff
  root_eq := Q.root_eq
  coroot_eq := Q.coroot_eq

@[simp] theorem toDerivedCoverPinning_pinning :
    Q.toDerivedCoverPinning.pinning = Q.coverPinning.pinning :=
  rfl

end BaseChange

end DerivedCoverPinning

omit [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] in
/-- Scalar extension of rational points commutes with the composite `C → D → G` of the derived
cover. -/
theorem rationalExtend_derivedMap (c : rationalPoints C) :
    rationalExtend k K G (rationalPoints.map (π ≫ d) c) =
      rationalPoints.map (πK ≫ dK) (rationalExtend k K C c) := by
  rw [rationalExtend_map, Functor.map_comp]

/-- **Existence of base changes of derived-cover pinnings.** For every field extension `K / k`,
every derived-cover pinning `q` of a split pinning `p` has a base change relative to every base
change `p_K` of `p`. -/
def DerivedCoverPinning.BaseChangeExistsStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G D C : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    (p : SplitPinning G) (d : D ⟶ G) (π : C ⟶ D) (h : IsSimplyConnectedDerivedCover d π)
    (q : p.DerivedCoverPinning d π h) (pK : p.BaseChange K),
    Nonempty (q.BaseChange K pK)

end Langlands.GroupScheme.SplitPinning
