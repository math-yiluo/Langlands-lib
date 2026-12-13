import Langlands.GroupScheme.RelativeLevi.BlockCenterDescent
import Langlands.GroupScheme.RelativeLevi.BlockFactorProduct
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof

/-! # Induced centres of products detected on test points -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.GroupScheme.BlockPointModel.IsPointProduct

variable {S : Scheme.{u}} {J : Type} {G H : GroupScheme S}
  {F : J → GroupScheme S} {π : ∀ j, G ⟶ F j}

/-- Assemble homomorphisms to the factors using the product property on all tests. -/
theorem exists_lift (h : IsPointProduct π) (f : ∀ j, H ⟶ F j) :
    ∃ g : H ⟶ G, ∀ j, g ≫ π j = f j := by
  let p (V : Over S) : (V ⟶ H.X) →* (V ⟶ G.X) :=
    (h.pointsEquiv V).symm.toMonoidHom.comp
      { toFun := fun x j => x ≫ (f j).hom.hom
        map_one' := funext fun _ => MonObj.one_comp _
        map_mul' := fun x y => funext fun _ => MonObj.mul_comp x y _ }
  have hp (V : Over S) (x : V ⟶ H.X) (j : J) : p V x ≫ (π j).hom.hom = x ≫ (f j).hom.hom :=
    congrFun ((h.pointsEquiv V).apply_symm_apply (fun i => x ≫ (f i).hom.hom)) j
  have hn {V V' : Over S} (a : V' ⟶ V) (x : V ⟶ H.X) : p V' (a ≫ x) = a ≫ p V x := by
    apply (h V').1
    funext j
    dsimp only
    rw [hp, Category.assoc, Category.assoc, hp]
  refine ⟨homOfPoints p hn, fun j => hom_ext_points fun V x => ?_⟩
  change x ≫ (homOfPoints p hn).hom.hom ≫ (π j).hom.hom = _
  rw [← Category.assoc, comp_homOfPoints, hp]

variable {k : Type u} [Field k]
local notation "K" => Spec (CommRingCat.of k)

private theorem induced_product (n : ℕ) (T : Fin (n+1) → CommGroupScheme K)
    (ht : ∀ i, IsInducedTorus (T i)) :
    ∃ (P : CommGroupScheme K) (ρ : ∀ i, P.toGrp ⟶ (T i).toGrp),
      IsInducedTorus P ∧ IsPointProduct (F := fun i => (T i).toGrp) ρ := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0+1)) := ⟨fun i j => Fin.ext (by omega)⟩
    refine ⟨T 0, fun i => eqToHom (by rw [Subsingleton.elim i 0]), ht 0, fun V => ?_⟩
    constructor
    · intro x y he
      simpa using congrFun he 0
    · intro x
      refine ⟨x 0, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      simp
  | succ n ih =>
    obtain ⟨P, ρ, hP, hρ⟩ := ih (fun i => T i.succ) (fun i => ht i.succ)
    let L := (T 0).toGrp
    let R := P.toGrp
    let q : ∀ i, ((T 0).prod P).toGrp ⟶ (T i).toGrp :=
      Fin.cases (fst L R) (fun i => snd L R ≫ ρ i)
    refine ⟨(T 0).prod P, q, (ht 0).prod hP, fun V => ?_⟩
    let e := productPointsEquiv L R V
    constructor
    · intro x y he
      apply e.injective
      refine Prod.ext (congrFun he 0) ((hρ V).1 (funext fun i => ?_))
      have hi := congrFun he i.succ
      change x ≫ (snd L R).hom.hom ≫ (ρ i).hom.hom = y ≫ (snd L R).hom.hom ≫ (ρ i).hom.hom at hi
      exact (Category.assoc x (snd L R).hom.hom (ρ i).hom.hom).trans
        (hi.trans (Category.assoc y (snd L R).hom.hom (ρ i).hom.hom).symm)
    · intro x
      obtain ⟨y,hy⟩ := (hρ V).2 (fun i => x i.succ)
      obtain ⟨z,hz⟩ := e.surjective (x 0,y)
      refine ⟨z, funext fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact congrArg Prod.fst hz
      | succ i =>
        change z ≫ (snd L R).hom.hom ≫ (ρ i).hom.hom = x i.succ
        have hs : z ≫ (snd L R).hom.hom = y := congrArg Prod.snd hz
        rw [← Category.assoc, hs]
        exact congrFun hy i

/-- Reindex the components by an equivalent type. -/
theorem reindex (h : IsPointProduct π) {I : Type} (e : I ≃ J) :
    IsPointProduct (F := fun i => F (e i)) (fun i => π (e i)) := by
  intro V
  exact ((h.pointsEquiv V).toEquiv.trans
    (Equiv.piCongrLeft' (fun j => V ⟶ (F j).X) e.symm)).bijective

/-- The full centre of a nonempty finite product is induced when all the
centres are represented by induced tori. -/
theorem induced_center [Finite J] [Nonempty J] {G : GroupScheme K} {F : J → GroupScheme K}
    {π : ∀ j, G ⟶ F j} (h : IsPointProduct π) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : J → CommGroupScheme K) (z : ∀ j, (T j).toGrp ⟶ F j)
    (ht : ∀ j, IsInducedTorus (T j)) (hz : ∀ j, (center (F j)).IsRepresentedBy (z j)) :
    ∃ (P : CommGroupScheme K) (inc : P.toGrp ⟶ G), IsInducedTorus P ∧ IsSchemeTheoreticCenter inc := by
  obtain ⟨n, e⟩ : ∃ n, Nonempty (Fin (n+1) ≃ J) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := J)).ne'
    exact ⟨n, ⟨(finCongr hn.symm).trans (Finite.equivFin J).symm⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨P, ρ, hP, hρ⟩ := induced_product n (fun i => T (e i)) (fun i => ht (e i))
  obtain ⟨inc, hinc⟩ := (h.reindex e).exists_lift (fun i => ρ i ≫ z (e i))
  have : IsAffine P.toGrp.X.left := hP.isAffine
  have : IsAffineHom P.toGrp.X.hom := isAffineHom_of_isAffine _
  exact ⟨P, inc, hP, hP.center_of_represented
    ((h.reindex e).center_represented hρ (g := fun i => z (e i)) hinc (fun i => hz (e i)))⟩

/-- It suffices to represent the individual centres before passing to the field fibre. -/
theorem induced_center_baseChange [Finite J] [Nonempty J] (h : IsPointProduct π)
    (b : K ⟶ S) [IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom]
    [LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom]
    (T : J → CommGroupScheme S) (z : ∀ j, (T j).toGrp ⟶ F j)
    (ht : ∀ j, IsInducedTorus ((CommGroupScheme.baseChange b).obj (T j)))
    (hz : ∀ j, (center (F j)).IsRepresentedBy (z j)) :
    ∃ (P : CommGroupScheme K) (inc : P.toGrp ⟶ (GroupScheme.baseChange b).obj G),
      IsInducedTorus P ∧ IsSchemeTheoreticCenter inc := by
  refine (h.baseChange b).induced_center (fun j => (CommGroupScheme.baseChange b).obj (T j))
    (fun j => (GroupScheme.baseChange b).map (z j)) ht (fun j => ?_)
  rw [center_baseChange]
  exact (hz j).baseChange b

end Langlands.GroupScheme.BlockPointModel.IsPointProduct
