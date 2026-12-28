import Langlands.Ngo.Hitchin.KernelGluingNatural
import Langlands.Ngo.Hitchin.KernelGluingDisc
import Langlands.Ngo.Hitchin.DiscDirect

/-! # The marked points, their complement and the discs at the marks -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}

section Marks
variable (S : Finset (Over.mk t ⟶ X))

/-- The marked points of the geometric curve. -/
def markSet : Finset (family X (Over.mk t)).left := by
  classical exact S.image (markPoint X t)

omit [IsAlgClosed Ω] [LocallyOfFiniteType X.hom] in
theorem mem_markSet (x : Over.mk t ⟶ X) (hx : x ∈ S) : markPoint X t x ∈ markSet S := by
  classical exact Finset.mem_image_of_mem _ hx

omit [IsAlgClosed Ω] [LocallyOfFiniteType X.hom] in
theorem exists_of_mem_markSet (p : markSet S) : ∃ x ∈ S, markPoint X t x = p.val := by
  classical exact Finset.mem_image.mp p.2

theorem markSet_closed : ∀ p : markSet S, IsClosed ({p.val} : Set (family X (Over.mk t)).left) := by
  intro p
  obtain ⟨x, -, hx⟩ := exists_of_mem_markSet S p
  rw [← hx]
  exact isClosed_mark X t x

/-- The point of `S` marking a marked point. -/
def markOf (p : markSet S) : S :=
  ⟨(exists_of_mem_markSet S p).choose, (exists_of_mem_markSet S p).choose_spec.1⟩

omit [IsAlgClosed Ω] [LocallyOfFiniteType X.hom] in
theorem markPoint_markOf (p : markSet S) : markPoint X t (markOf S p).val = p.val :=
  (exists_of_mem_markSet S p).choose_spec.2

theorem markOf_mark (x : S) : markOf S ⟨markPoint X t x.val, mem_markSet S x.val x.2⟩ = x :=
  Subtype.ext (mark_injective X t (markPoint_markOf S ⟨markPoint X t x.val, mem_markSet S x.val x.2⟩))

end Marks

section Away
variable {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)
  (V : (family X (Over.mk t)).left.Opens) (S : Finset (Over.mk t ⟶ X))
  (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) (A : CommAlgCat.{u} Ω)

include hS in
/-- The complement of the marks lies in the open where `j` is an isomorphism. -/
theorem compl_le : (FamilyDisc.marks (Over.mk (projection X (Over.mk t))) (markSet S)
    (markSet_closed S)).compl ≤ V := by
  intro p hp
  by_contra hpV
  obtain ⟨x, hx, rfl⟩ := exists_mark_of_not_mem X t V S hS p hpV
  exact hp (mem_markSet S x hx)

include hS in
/-- Away from the marks the comparison homomorphism is an isomorphism. -/
theorem isIso_away (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j)) :
    IsIso ((Over.pullback ((FamilyDisc.away (Over.mk (projection X (Over.mk t))) A (markSet S)
      (markSet_closed S)).hom ≫ famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom) := by
  have hle := compl_le V S hS
  have e : (FamilyDisc.away (Over.mk (projection X (Over.mk t))) A (markSet S)
      (markSet_closed S)).hom ≫ famMap X t A =
      ((famMap X t A ∣_ (FamilyDisc.marks (Over.mk (projection X (Over.mk t))) (markSet S)
        (markSet_closed S)).compl) ≫ (family X (Over.mk t)).left.homOfLE hle) ≫ V.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    rfl
  have h0 := isIso_pullback_map (Over.mk (projection X (Over.mk t))) j V.ι hV
  have h1 := isIso_pullback_map_comp (Over.mk (projection X (Over.mk t))) V.ι
    ((famMap X t A ∣_ (FamilyDisc.marks (Over.mk (projection X (Over.mk t))) (markSet S)
        (markSet_closed S)).compl) ≫ (family X (Over.mk t)).left.homOfLE hle) _ h0
  exact isIso_pullback_of_eq _ e.symm _ h1

omit [LocallyOfFiniteType X.hom] [IsAlgClosed Ω] in
theorem isIso_orbit_of {T : Scheme.{u}} (w : T ⟶ (family (Over.mk (projection X (Over.mk t))) (discTest A)).left)
    (h : IsIso ((Over.pullback (w ≫ famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom)) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    IsIso ((Over.pullback w).map
      (orbit (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
        (Z := (Over.pullback (famMap X t A)).obj H.X)
        (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X))) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  rw [orbit_one (Over.mk (projection X (Over.mk t))) j (famMap X t A)]
  exact (NatIso.isIso_map_iff (Over.pullbackComp w (famMap X t A)) _).mp h

open FamilyDisc

variable (d : S → FormalDisc X t) (hd : ∀ x, (d x).point = x.val.left)

/-- Use at each mark the specified formal disc, with residue field coefficients. -/
def coords (p : markSet S) : Coordinate (Over.mk (projection X (Over.mk t))) p.val :=
  (markPoint_markOf S p) ▸ coordinate X t (markOf S p).val (d (markOf S p)) (hd _)

theorem compare_at (x : S) (q : (family X (Over.mk t)).left) (h : markPoint X t x.val = q) :
    ∃ (w : whole (Over.mk (projection X (Over.mk t))) q A ≅
          (discSpec (k := CommRingCat.of Ω) A).left)
      (pq : punctured (Over.mk (projection X (Over.mk t))) q A ≅
          (puncturedSpec (k := CommRingCat.of Ω) A).left),
      discMap (Over.mk (projection X (Over.mk t))) q A
        (h ▸ coordinate X t x.val (d x) (hd x)) = w.hom ≫ (d x).familyMap A ∧
      (Loop.puncture (atPoint (Over.mk (projection X (Over.mk t))) q A)).left ≫ w.hom =
        pq.hom ≫ (Loop.puncture (k := CommRingCat.of Ω) A).left := by
  subst q
  exact ⟨wholeIso X t x.val A, puncturedIso X t x.val A,
    discMap_eq X t x.val A (d x) (hd x), puncture_comm X t x.val A⟩

/-- Comparison of discs over the family. -/
def atIso (p : markSet S) :
    discAt (Over.mk (projection X (Over.mk t))) A (markSet S) (coords S d hd) p ≅
      Over.mk ((d (markOf S p)).familyMap A) := by
  let h := compare_at S A d hd (markOf S p) _ (markPoint_markOf S p)
  exact Over.isoMk h.choose h.choose_spec.choose_spec.1.symm

variable [SmoothOfRelativeDimension 1 (Over.mk (projection X (Over.mk t))).hom]
  [IsSeparated (Over.mk (projection X (Over.mk t))).hom]

include hS in
theorem isIso_at (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j)) (p : markSet S) :
    IsIso ((Over.pullback ((punctureAt (Over.mk (projection X (Over.mk t))) A (markSet S)
      (coords S d hd) p).hom ≫ famMap X t A)).map (CommGroupScheme.groupHom j).hom.hom) := by
  let C := Over.mk (projection X (Over.mk t))
  let a := DiscProduct.punctureOpen C A (markSet S) (coords S d hd) (markSet_closed S) p
  have e := Over.w a
  exact isIso_pullback_of_eq _ ((Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ famMap X t A) e)) _
    (isIso_pullback_map_comp C _ a.left _ (isIso_away j V S hS A hV))

include hS in
include hd in
theorem puncturedIso_mark (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j)) (p : markSet S) :
    PuncturedIso (d (markOf S p)) A j := by
  obtain ⟨w, pq, e, r⟩ := compare_at S A d hd (markOf S p) _ (markPoint_markOf S p)
  have eq : pq.inv ≫ (punctureAt (Over.mk (projection X (Over.mk t))) A (markSet S)
      (coords S d hd) p).hom ≫ famMap X t A =
      (Loop.puncture (k := CommRingCat.of Ω) A).left ≫
        (discSpec (k := CommRingCat.of Ω) A).hom ≫ (d (markOf S p)).map := by
    change pq.inv ≫ ((Loop.puncture (atPoint (Over.mk (projection X (Over.mk t))) p.val A)).left ≫
      discMap _ _ _ _) ≫ _ = _
    unfold coords
    rw [e, ← Category.assoc _ w.hom, r]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, famMap, FormalDisc.familyMap_snd]
  exact isIso_pullback_of_eq _ eq _ (isIso_pullback_map_comp (Over.mk (projection X (Over.mk t)))
    _ pq.inv _ (isIso_at j V S hS A d hd hV p))

include hS in
include hd in
theorem puncturedIso_all (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j)) (x : S) :
    PuncturedIso (d x) A j := by
  have h := puncturedIso_mark j V S hS A d hd hV ⟨markPoint X t x.val, mem_markSet S x.val x.2⟩
  rwa [markOf_mark] at h

end Away

section OrbitPair
variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (z : 𝟙_ (Over S) ⟶ Z)

/-- The trivial torsor with its orbit map through a point. -/
def orbitPair : QuotientObject G Z :=
  letI := (trivial G).action
  { P := trivial G
    a := { hom := orbit (G := G) z
           equivariant := fun g x => by
             change (g * (show _ ⟶ G.X from x)) ≫ orbit z = g • (x ≫ orbit z)
             rw [comp_orbit, comp_orbit, mul_smul] } }

end OrbitPair

section Gluing
open FamilyDisc
variable {K : Type u} [Field K] [PerfectField K] (C : Over (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 C.hom] [IsSeparated C.hom]
  (R : CommAlgCat.{u} K) (s : Finset C.left) (δ : ∀ x : s, Coordinate C x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set C.left))
  {G : GroupScheme (curve C R)} [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] {Z : Over (curve C R)} [ModObj G.X Z] [IsAffineHom Z.hom]
  (z : 𝟙_ (Over (curve C R)) ⟶ Z)
  (hU : IsIso ((Over.pullback (away C R s hs).hom).map (orbit (G := G) z)))
  (hK : ∀ x, IsIso ((Over.pullback (punctureAt C R s δ x).hom).map (orbit (G := G) z)))

/-- Restriction of pairs from the complement of the marks to one puncture. -/
abbrev openPairs (x : s) : QuotientObject.Fiber G Z (away C R s hs) ⥤
    QuotientObject.Fiber G Z (punctureAt C R s δ x) :=
  QuotientObject.reindex G Z (DiscProduct.punctureOpen C R s δ hs x)

/-- Restriction of pairs from one disc to its puncture. -/
abbrev discPairs (x : s) : QuotientObject.Fiber G Z (discAt C R s δ x) ⥤
    QuotientObject.Fiber G Z (punctureAt C R s δ x) :=
  QuotientObject.reindex G Z (punctureIn C R s δ x)

/-- The indexed gluing of pairs, written with the restriction functors. -/
def pairPatches : QuotientObject G Z ≌
    DiscFrames.Patches (openPairs C R s δ hs (G := G) (Z := Z)) (discPairs C R s δ (G := G) (Z := Z)) := by
  have e := indexedPairGluing C R s δ hs G Z cartierDiagramStatement
  dsimp +instances only [IndexedPairs, Langlands.AlgebraicGeometry.Stacks.Coproduct.IndexedPatch,
    QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc,
    Functor.toCatHom, Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at e
  exact e

/-- The disc component of the indexed gluing of a pair is its restriction to the disc. -/
def discRight (Q : QuotientObject G Z) (x : s) :
    ((pairPatches C R s δ hs (G := G) (Z := Z)).functor.obj Q).right x ≅
      (QuotientObject.pullbackFunctor G Z (discAt C R s δ x).hom).obj Q := by
  have i := (StructuredArrow.proj _ _).mapIso (DiscProduct.pairDisc C R s δ hs Q (𝟙 _) x)
  dsimp only [DiscFrames.onDisc, DiscFrames.directPair, StructuredArrow.proj_obj,
    StructuredArrow.mk_right] at i
  dsimp +instances only [IndexedPairs, Langlands.AlgebraicGeometry.Stacks.Coproduct.IndexedPatch,
    QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc,
    Functor.toCatHom, Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at i
  exact i

include hU hK in
/-- When the orbit map is invertible off the marks, maps between the restrictions of two
pairs to the discs give a map between the pairs. -/
theorem nonempty_hom_of_discs (F F' : QuotientObject G Z)
    (φ : ∀ x, (QuotientObject.pullbackFunctor G Z (discAt C R s δ x).hom).obj F ⟶
      (QuotientObject.pullbackFunctor G Z (discAt C R s δ x).hom).obj F') :
    Nonempty (F ⟶ F') := by
  let e := pairPatches C R s δ hs (G := G) (Z := Z)
  let l : (e.functor.obj F).left ⟶ (e.functor.obj F').left :=
    (fiberIso z (away C R s hs) hU (e.functor.obj F).left (e.functor.obj F').left).hom
  let r : (e.functor.obj F).right ⟶ (e.functor.obj F').right := fun x =>
    (discRight C R s δ hs F x).hom ≫ φ x ≫ (discRight C R s δ hs F' x).inv
  refine ⟨e.fullyFaithfulFunctor.preimage ⟨l, r, ?_⟩⟩
  funext x
  exact (fiber_subsingleton z (punctureAt C R s δ x) (hK x) _ _).elim _ _

include hs hK in
/-- When the orbit map is invertible off the marks, pairs on the discs glue to a pair. -/
theorem exists_of_discs (M : ∀ x, QuotientObject.Fiber G Z (discAt C R s δ x)) :
    ∃ F : QuotientObject G Z, ∀ x,
      Nonempty ((QuotientObject.pullbackFunctor G Z (discAt C R s δ x).hom).obj F ≅ M x) := by
  let e := pairPatches C R s δ hs (G := G) (Z := Z)
  let A₀ : QuotientObject.Fiber G Z (away C R s hs) :=
    (QuotientObject.pullbackFunctor G Z (away C R s hs).hom).obj (orbitPair z)
  let N : DiscFrames.Modifications (openPairs C R s δ hs (G := G) (Z := Z))
      (discPairs C R s δ (G := G) (Z := Z)) A₀ := fun x =>
    StructuredArrow.mk (Y := M x) (fiberIso z (punctureAt C R s δ x) (hK x)
      ((openPairs C R s δ hs x).obj A₀) ((discPairs C R s δ x).obj (M x))).hom
  refine ⟨(DiscFrames.glue e A₀).obj N, fun x => ⟨?_⟩⟩
  have i₁ : M x ≅ (e.functor.obj ((DiscFrames.glue e A₀).obj N)).right x :=
    (StructuredArrow.proj _ _).mapIso (DiscFrames.glueDisc e N x)
  exact (i₁ ≪≫ discRight C R s δ hs _ x).symm

variable {W : s → Over (curve C R)} (w : ∀ x, discAt C R s δ x ≅ W x)

include hU hK w in
theorem hom_of_restrictions (F F' : QuotientObject G Z)
    (φ : ∀ x, Nonempty ((QuotientObject.pullbackFunctor G Z (W x).hom).obj F ≅
      (QuotientObject.pullbackFunctor G Z (W x).hom).obj F')) :
    Nonempty (F ⟶ F') := by
  refine nonempty_hom_of_discs C R s δ hs z hU hK F F' (fun x => ?_)
  exact (DiscFrames.pairComparison (w x).hom F).inv ≫
    (QuotientObject.reindex G Z (w x).hom).map (φ x).some.hom ≫
    (DiscFrames.pairComparison (w x).hom F').hom

include hs hK w in
theorem exists_of_restrictions (M : ∀ x, QuotientObject.Fiber G Z (W x)) :
    ∃ F : QuotientObject G Z, ∀ x,
      Nonempty ((QuotientObject.pullbackFunctor G Z (W x).hom).obj F ≅ M x) := by
  obtain ⟨F, hF⟩ := exists_of_discs C R s δ hs z hK
    (fun x => (QuotientObject.reindex G Z (w x).hom).obj (M x))
  refine ⟨F, fun x => ⟨(DiscFrames.pairComparison (w x).inv F).symm ≪≫
    (QuotientObject.reindex G Z (w x).inv).mapIso (hF x).some ≪≫
    (QuotientObject.reindexComp G Z (w x).inv (w x).hom).app (M x) ≪≫ ?_⟩⟩
  rw [Iso.inv_hom_id]
  exact (QuotientObject.reindexId G Z (W x)).app (M x)

end Gluing

end Langlands.Ngo.Hitchin.KernelGluing
