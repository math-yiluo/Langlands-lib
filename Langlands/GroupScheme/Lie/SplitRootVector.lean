import Langlands.GroupScheme.Lie.CommonSplitRootTorus
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumFieldComparison
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus

/-! # Vectors in root lines of split maximal tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- Any two split maximal tori in a connected reductive group yield equivalent
reduced root data. The new datum is on the supplied actual torus. -/
theorem SplitPinning.exists_rootDatum_equiv_of_splitMaximalTorus (p : SplitPinning G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)
    (ht : IsMaximalTorus t) (hT : IsSplitTorus T.toGrp) :
    ∃ (J : Type u) (_ : Finite J) (P : RootDatum J (characterLattice T) (cocharacterLattice T)),
      IsRootDatumOf t P ∧ P.IsReduced ∧ Nonempty (RootPairing.Equiv p.rootDatum P) := by
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence k G p.isConnectedReductive T hT t ht
  exact ⟨J, hJ, P, hP, hred, nonempty_rootDatumEquiv_of_iso p.isConnectedReductive
    p.isConnectedReductive p.isSplitTorus hT p.isMaximalTorus ht (Iso.refl G) p.isRootDatum hP⟩

namespace Lie

/-- A vector lies in a root space of some split maximal torus. The zero vector is
included whenever there is such a root space. -/
def InSplitRootLine (x : Additive (lieKernel G k)) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G),
    IsSplitTorus T.toGrp ∧ IsMaximalTorus t ∧ ∃ a ∈ roots t, x ∈ weightSpace t a

/-- A root vector of the supplied pinning lies in a split root line. -/
theorem _root_.Langlands.GroupScheme.SplitPinning.inSplitRootLine (p : SplitPinning G) (a : p.rootIndex)
    {x : Additive (lieKernel G k)} (h : x ∈ weightSpace p.inclusion (p.rootDatum.root a)) :
    InSplitRootLine x :=
  ⟨p.torus, p.inclusion, p.isSplitTorus, p.isMaximalTorus, p.rootDatum.root a,
    p.isRootDatum.2.1 ▸ Set.mem_range_self a, h⟩

/-- A vector in a split root line admits a pinning with the Cartan matrix of
any given pinning and with that vector on one of its root lines. -/
theorem InSplitRootLine.exists_pinning (p : SplitPinning G) {x : Additive (lieKernel G k)}
    (hx : InSplitRootLine x) :
    ∃ (q : SplitPinning G) (e : p.base.support ≃ q.base.support) (a : q.rootIndex),
      (∀ i j, q.rootDatum.pairing (e i).val (e j).val = p.rootDatum.pairing i.val j.val) ∧
      x ∈ weightSpace q.inclusion (q.rootDatum.root a) := by
  classical
  obtain ⟨T, t, hT, ht, χ, hχ, hx⟩ := hx
  obtain ⟨J, hJ, P, hP, hred, ⟨E⟩⟩ := p.exists_rootDatum_equiv_of_splitMaximalTorus t ht hT
  obtain ⟨a, ha⟩ := hP.2.1.symm ▸ hχ
  let b := p.base.map E
  let q : SplitPinning G :=
    { isConnectedReductive := p.isConnectedReductive
      torus := T
      inclusion := t
      isSplitTorus := hT
      isMaximalTorus := ht
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := b
      pinning := RootPinning.ofSplitMaximalTorus p.isConnectedReductive hT t ht P hP b }
  refine ⟨q, p.base.supportMapEquiv E, a, ?_, ha.symm ▸ hx⟩
  intro i j
  change P.pairing (E.indexEquiv i.val) (E.indexEquiv j.val) = _
  exact RootPairing.Hom.pairing E.toHom

variable [CharZero k] [LocallyOfFiniteType G.X.hom]

/-- In a group admitting a symmetric Cartan pinning, each nonzero vector in
any split root line is extremal. -/
theorem InSplitRootLine.isExtremal (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    {x : Additive (lieKernel G k)} (hx : InSplitRootLine x) (hx0 : x ≠ 0) :
    Langlands.Lie.IsExtremal k x := by
  obtain ⟨q, e, a, he, hq⟩ := hx.exists_pinning p
  apply isExtremal_of_rootVector q _ a hx0 hq
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [he, he, hsym]

/-- Two nonzero vectors in split root lines can be placed in the root spaces
of one split maximal torus. -/
theorem InSplitRootLine.exists_commonTorus (hG : IsSemisimple G) (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    {x y : Additive (lieKernel G k)} (hx : InSplitRootLine x) (hy : InSplitRootLine y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G),
      IsSplitTorus T.toGrp ∧ IsMaximalTorus t ∧ ∃ α β : characterLattice T,
        α ∈ roots t ∧ β ∈ roots t ∧ x ∈ weightSpace t α ∧ y ∈ weightSpace t β := by
  obtain ⟨q, e, a, he, hx⟩ := hx.exists_pinning p
  obtain ⟨q', e', b, he', hy⟩ := hy.exists_pinning p
  have hq : ∀ i j : q.base.support, q.rootDatum.pairing i.val j.val =
      q.rootDatum.pairing j.val i.val := by
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [he, he, hsym]
  have hq' : ∀ i j : q'.base.support, q'.rootDatum.pairing i.val j.val =
      q'.rootDatum.pairing j.val i.val := by
    intro i j
    obtain ⟨i, rfl⟩ := e'.surjective i
    obtain ⟨j, rfl⟩ := e'.surjective j
    rw [he', he', hsym]
  obtain ⟨t, α, β, ht, hα, hβ, hX, hY⟩ :=
    exists_commonSplitRootTorus hG q q' hq hq' a b hx0 hy0 hx hy
  exact ⟨q.torus, t, q.isSplitTorus, ht, α, β, hα, hβ, hX, hY⟩

/-- The nonzero bracket of Killing-orthogonal vectors in split root lines
lies in a split root line. -/
theorem InSplitRootLine.lie_of_killingOrthogonal (hG : IsSemisimple G) (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    {x y : Additive (lieKernel G k)} (hx : InSplitRootLine x) (hy : InSplitRootLine y)
    (hxy : ⁅x, y⁆ ≠ 0) (hK : killingForm k (Additive (lieKernel G k)) x y = 0) :
    InSplitRootLine ⁅x, y⁆ := by
  have hx0 : x ≠ 0 := fun h => hxy (h.symm ▸ zero_lie y)
  have hy0 : y ≠ 0 := fun h => hxy (h.symm ▸ lie_zero x)
  obtain ⟨T, t, hT, ht, α, β, _, hβ, hX, hY⟩ := hx.exists_commonTorus hG p hsym hy hx0 hy0
  obtain ⟨hr, he⟩ := rootVector_lie_of_killingForm_eq_zero hG t hT ht hX hY hβ hx0 hy0 hxy hK
  exact ⟨T, t, hT, ht, α + β, hr, he⟩

/-- The split root-line predicate is extremal on nonzero vectors and closed
under nonzero brackets of Killing-orthogonal pairs for symmetric Cartan type. -/
def SplitRootLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsSemisimple G →
    ∀ (p : SplitPinning G),
      (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
        p.rootDatum.pairing b.val a.val) →
      ∀ (x y : Additive (lieKernel G k)), InSplitRootLine x → InSplitRootLine y →
        (x ≠ 0 → Langlands.Lie.IsExtremal k x) ∧
        (⁅x, y⁆ ≠ 0 → killingForm k (Additive (lieKernel G k)) x y = 0 → InSplitRootLine ⁅x, y⁆)

theorem splitRootLine : SplitRootLineStatement.{u} := by
  intro k _ _ G _ _ hG p hsym x y hx hy
  exact ⟨hx.isExtremal p hsym, hx.lie_of_killingOrthogonal hG p hsym hy⟩

end Lie
end Langlands.GroupScheme
