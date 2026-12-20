import Langlands.Endoscopy.Weighted.DiagramStandardTorus
import Langlands.Endoscopy.Weighted.LiePinnedDifferential
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Standard Levi faces in a pinned adjoint quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A central isogeny to the adjoint group with compatible tori and simple systems. -/
structure DiagramAdjointMap (P N : DiagramPinned F K) where
  semisimple : IsSemisimple P.group
  adjoint : IsAdjoint N.group
  π : P.group ⟶ N.group
  isogeny : IsCentralIsogeny π
  torus : P.pin.torus ⟶ N.pin.torus
  square : P.pin.inclusion ≫ π = CommGroupScheme.groupHom torus ≫ N.pin.inclusion
  simple : P.datum.base.support ≃ N.datum.base.support
  restrict : ∀ i, (CommGroupScheme.baseChange (algebraBaseMap F K)).map torus ≫
    N.datum.datum.root (simple i) = P.datum.datum.root i

namespace DiagramAdjointMap

variable {P M N : DiagramPinned F K} {ν : P.datum.Y} (A : DiagramAdjointMap P N)
    (D : DiagramStandardFace P M ν)

/-- Pushforward of the cocharacter defining the standard Levi. -/
def push (y : P.datum.Y) : N.datum.Y :=
  y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map A.torus

theorem root_push (i : P.datum.base.support) (y : P.datum.Y) :
    N.datum.datum.root' (A.simple i) (A.push y) = P.datum.datum.root' i y := by
  change N.pin.rootDatum.toLinearMap (N.datum.datum.root _) _ =
    P.pin.rootDatum.toLinearMap (P.datum.datum.root _) _
  rw [N.pin.isRootDatum.1, P.pin.isRootDatum.1, ← A.restrict i]
  exact (characterLattice.pairing_precompose _ _ _).symm

/-- The simple root inclusion in the adjoint group. -/
def index : M.datum.base.support ↪ N.datum.base.support where
  toFun i := A.simple ⟨D.index i, (D.simple i).mp i.property⟩
  inj' _ _ e := Subtype.ext (D.index.injective (congrArg Subtype.val (A.simple.injective e)))

theorem index_iff (j : N.datum.base.support) :
    N.datum.datum.root' j (A.push ν) = 0 ↔ j ∈ Set.range (A.index D) := by
  obtain ⟨i, rfl⟩ := A.simple.surjective j
  rw [A.root_push]
  change i.val ∈ {k | P.datum.datum.root' k ν = 0} ↔ _
  rw [← D.image]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, (D.simple k).mpr (hk.symm ▸ i.property)⟩, ?_⟩
    exact congrArg A.simple (Subtype.ext hk)
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val (A.simple.injective hk)⟩

include D in
theorem fixed (σ : K ≃ₐ[F] K) :
    cocharacterLattice.galoisRepresentation F K N.pin.torus σ (A.push ν) = A.push ν := by
  have hν : cocharacterLattice.galoisRepresentation F K P.pin.torus σ ν = ν := by
    rw [← D.lift, cocharacterLattice.galoisRepresentation_baseChange]
  exact (cocharacterLattice.galoisRepresentation_postcompose F K A.torus σ ν).trans
    (congrArg (fun y : P.datum.Y => A.push y) hν)

variable (hc : N.RationalChamber)

include hc in
theorem stable (σ : K ≃ₐ[F] K) (i : M.datum.base.support) :
    ∃ k, characterLattice.galoisRepresentation F K N.pin.torus σ
        (N.datum.datum.root (A.index D i)) = N.datum.datum.root (A.index D k) := by
  let j := A.index D i
  let t := pinningStar N.pin σ
  let j' : N.datum.base.support := ⟨t.val.indexEquiv j, (t.property j).mp j.property⟩
  have e : characterLattice.galoisRepresentation F K N.pin.torus σ
      (N.datum.datum.root j) = N.datum.datum.root j' := by
    change (N.pin.galoisAction σ).weightMap (N.datum.datum.root j) = _
    rw [hc σ]
    exact t.val.toHom.root_weightMap_apply _ _ _
  have h := latticePairing_galoisRepresentation F K N.pin.torus σ
    (N.datum.datum.root j) (A.push ν)
  rw [A.fixed D σ, e, ← N.pin.isRootDatum.1] at h
  obtain ⟨k, hk⟩ := (A.index_iff D j').mp (h.trans ((A.index_iff D j).mpr ⟨i, rfl⟩))
  exact ⟨k, e.trans (congrArg (fun b : N.datum.base.support => N.datum.datum.root b) hk.symm)⟩

/-- The covering Levi with its actual inclusion and torus morphism. -/
def cover : LiePinnedCover M N where
  ambient := P.group
  semisimple := A.semisimple
  i := D.incl
  closed := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ D.centralizer
  π := A.π
  isogeny := A.isogeny
  adjoint := A.adjoint
  torus := D.torusHom ≫ A.torus
  square := by
    have h : M.pin.inclusion ≫ D.incl ≫ A.π =
        CommGroupScheme.groupHom (D.torusHom ≫ A.torus) ≫ N.pin.inclusion := by
      rw [← Category.assoc, ← D.torusHom_comp, Category.assoc, A.square, ← Category.assoc]
      rfl
    have e := congrArg ((GroupScheme.baseChange (algebraBaseMap F K)).map) h
    simp only [Functor.map_comp] at e
    rw [Functor.map_comp]
    exact e
  simple := A.index D
  restrict := by
    intro i
    let k : P.datum.base.support := ⟨D.index i, (D.simple i).mp i.property⟩
    rw [Functor.map_comp]
    let b := CommGroupScheme.baseChange (algebraBaseMap F K)
    refine (Category.assoc (b.map D.torusHom) (b.map A.torus)
      (N.datum.datum.root (A.simple k))).trans ?_
    exact (congrArg (fun χ : P.datum.X => b.map D.torusHom ≫ χ) (A.restrict k)).trans
      ((D.torusHom_pull _).trans (D.roots i))
  stable := A.stable D hc

theorem push_comp (y : P.datum.Y) :
    CommGroupScheme.groupHom (A.push y) ≫ N.pin.toSplitPinning.inclusion =
      (CommGroupScheme.groupHom y ≫ P.pin.toSplitPinning.inclusion) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map A.π := by
  have e := congrArg ((GroupScheme.baseChange (algebraBaseMap F K)).map) A.square
  rw [Functor.map_comp, Functor.map_comp] at e
  let b := GroupScheme.baseChange (algebraBaseMap F K)
  exact (Category.assoc (CommGroupScheme.groupHom y) (b.map (CommGroupScheme.groupHom A.torus))
    (b.map N.pin.inclusion)).trans ((congrArg (fun f => CommGroupScheme.groupHom y ≫ f) e.symm).trans
      (Category.assoc _ _ _).symm)

/-- The cocharacter centralizer upstairs is the entire preimage, on all test schemes. -/
theorem preimage :
    SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map D.incl) =
      (Dynamic.centralizer (CommGroupScheme.groupHom (A.push ν) ≫
        N.pin.toSplitPinning.inclusion)).comap ((GroupScheme.baseChange (algebraBaseMap F K)).map A.π) := by
  let b := algebraBaseMap F K
  have h := (Dynamic.isRepresentedBy_centralizer_baseChange b _ D.centralizer).2
  have e : Dynamic.baseChangeCocharacter b (CommGroupScheme.groupHom D.cochar ≫ P.pin.inclusion) =
      CommGroupScheme.groupHom ν ≫ P.pin.toSplitPinning.inclusion := by
    refine Eq.trans ?_ (congrArg (fun y : P.datum.Y =>
      CommGroupScheme.groupHom y ≫ P.pin.toSplitPinning.inclusion) D.lift)
    rw [cocharacterLattice.groupHom_baseChange, Dynamic.baseChangeCocharacter,
      Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  rw [e] at h
  rw [A.push_comp, ← torusCentralizer_gm_eq_dynamicCentralizer,
    (A.isogeny.baseChange b).torusCentralizer_comap isSplitTorus_gm.isTorus,
    torusCentralizer_gm_eq_dynamicCentralizer]
  exact h

/-- The standard face in the adjoint group and its preimage in the cover. -/
def face (hd : ∀ i ∈ P.datum.simple, 0 ≤ P.datum.datum.root' i ν) : (A.cover D hc).Face where
  ν := A.push ν
  face := by
    intro j
    refine ⟨?_, A.index_iff D j⟩
    obtain ⟨i, rfl⟩ := A.simple.surjective j
    rw [A.root_push]
    exact hd i i.property
  preimage := A.preimage D

end DiagramAdjointMap
end Langlands.Endoscopy.Weighted
