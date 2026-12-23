import Langlands.Endoscopy.SimultaneousTransfer.TorusNorm
import Langlands.GroupScheme.Torus.ExponentHomomorphisms

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus.Restriction
open Langlands.GroupScheme LocalDuality

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} {m : RegularModel α p} {E : m.EnclosingTorus}
  (R : E.Restriction)

local notation "B" => Spec (CommRingCat.of F)
local notation "toGrpHom" => CommGroupScheme.groupHom

/-- Product coordinates on the enclosing torus which are carried to product
coordinates by the restricted twisted adjoint action. -/
def PreservesFactors : Prop :=
  ∃ (I : Type u) (_ : Finite I) (A : CommGroupScheme B) (π : I → (E.T ⟶ A)),
    (∀ X : CommGroupScheme B, Function.Bijective (fun f : X ⟶ E.T => fun i => f ≫ π i)) ∧
      ∀ i, ∃ k, R.f ≫ π i = π k

theorem preservesFactors_of_split {I : Type u} [Finite I]
    (e : E.T ≅ splitTorus.commGroupScheme B I)
    (h : ∀ i, ∃ k, R.f ≫ e.hom ≫ splitTorus.proj B I i = e.hom ≫ splitTorus.proj B I k) :
    R.PreservesFactors := by
  classical
  let := Fintype.ofFinite I
  refine ⟨I, inferInstance, Gm B, fun i => e.hom ≫ splitTorus.proj B I i, ?_, h⟩
  intro X
  constructor
  · intro f g he
    apply (cancel_mono e.hom).mp
    apply splitTorus.hom_ext_projections
    intro i
    rw [Category.assoc, Category.assoc]
    exact congrFun he i
  · intro g
    refine ⟨(∑ i, g i ≫ splitTorus.single B I i) ≫ e.inv, ?_⟩
    funext i
    dsimp only
    rw [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, splitTorus.single_comp_proj, ite_eq_left rfl, Category.comp_id]
    · intro k _ hk
      rw [Category.assoc, splitTorus.single_comp_proj, ite_eq_right hk, Limits.comp_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim

variable {R}

/-- Choose one coordinate for each distinct restriction to the centralizer.
Copy it into every place with that restriction. -/
theorem PreservesFactors.project (h : R.PreservesFactors) :
    ∃ d : E.T ⟶ E.T, d ≫ R.f = d ∧ E.j ≫ d = E.j := by
  obtain ⟨I, _, A, π, hu, hp⟩ := h
  let a (i : I) := E.j ≫ π i
  let r (i : I) : Set.range a := ⟨a i, i, rfl⟩
  let c (v : Set.range a) : I := v.property.choose
  have hc (v : Set.range a) : a (c v) = v.val := v.property.choose_spec
  obtain ⟨d, hd⟩ := (hu E.T).surjective (fun i => π (c (r i)))
  have hd' (i : I) : d ≫ π i = π (c (r i)) := congrFun hd i
  have hf : E.j ≫ R.f = E.j := by
    simpa only [iter, Category.id_comp] using R.fixed 1
  refine ⟨d, (hu E.T).injective ?_, (hu m.full).injective ?_⟩
  · funext i
    obtain ⟨k, hk⟩ := hp i
    have he : r k = r i := by
      apply Subtype.ext
      change E.j ≫ π k = E.j ≫ π i
      rw [← hk, ← Category.assoc, hf]
    change (d ≫ R.f) ≫ π i = d ≫ π i
    rw [Category.assoc, hk, hd', hd', he]
  · funext i
    rw [Category.assoc, hd']
    exact hc (r i)

/-- The projected endomorphism factors through the representing group scheme
of the full twisted centralizer. -/
theorem retract_of_project (R : E.Restriction) (d : E.T ⟶ E.T)
    (hd : d ≫ R.f = d) (hj : E.j ≫ d = E.j) : ∃ l : E.T ⟶ m.full, E.j ≫ l = 𝟙 _ := by
  have hr : SubgroupFunctor.range (toGrpHom d ≫ E.t) ≤
      endomorphismFixedSubgroup (adjointAt α p).hom := by
    apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
    rw [Category.assoc, ← R.fac, ← Category.assoc]
    exact congrArg (fun f : E.T ⟶ E.T => toGrpHom f ≫ E.t) hd
  let l : E.T ⟶ m.full := Additive.ofMul (m.represents.liftOfLE _ hr)
  have hl : toGrpHom l ≫ m.i = toGrpHom d ≫ E.t := m.represents.liftOfLE_comp _ hr
  refine ⟨l, ?_⟩
  suffices he : toGrpHom E.j ≫ toGrpHom l = 𝟙 m.Z from congrArg Additive.ofMul he
  apply FiniteOrderStableTorusReduction.cancel_of_mono m.i m.represents.1
  refine Eq.trans ?_ (Category.id_comp m.i).symm
  rw [Category.assoc, hl, ← Category.assoc]
  exact (congrArg (fun f : m.full ⟶ E.T => toGrpHom f ≫ E.t) hj).trans E.fac

/-- No kernel on locally constant first Galois cohomology. -/
theorem PreservesFactors.injective (h : R.PreservesFactors) :
    Function.Injective (torusH1Map F (AlgebraicClosure F) E.j) := by
  obtain ⟨d, hd, hj⟩ := h.project
  obtain ⟨l, hl⟩ := R.retract_of_project d hd hj
  apply Function.LeftInverse.injective (g := torusH1Map F (AlgebraicClosure F) l)
  intro y
  refine (schemeH1Map_comp F (AlgebraicClosure F) (toGrpHom E.j) (toGrpHom l) y).trans ?_
  change torusH1Map F (AlgebraicClosure F) (E.j ≫ l) y = y
  rw [hl]
  exact schemeH1Map_id F (AlgebraicClosure F) y

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus.Restriction
