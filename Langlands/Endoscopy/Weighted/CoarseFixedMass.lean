import Langlands.CategoryTheory.FixedGroupoidMassProof
import Langlands.Ngo.Nonstandard.StableBaseChange

/-! # Fixed groupoid mass over a discrete set of isomorphism classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.CategoryTheory.Endofunctor
open GroupoidCardinality Ngo.Nonstandard
open scoped Classical
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A geometric groupoid with finite automorphisms and a given set of coarse points. -/
structure CoarseClasses (C : Type u) [Category.{v} C] (M : Type w) where
  point : C → M
  onto : Function.Surjective point
  same (x y : C) : point x = point y ↔ Nonempty (x ≅ y)
  finite (x : C) : Finite (x ⟶ x)

namespace CoarseClasses
variable {M : Type w} (τ : M → M)

private def shift : Discrete M ⥤ Discrete M := Discrete.functor (Discrete.mk ∘ τ)

private def rep (x : {m : M // τ m = m}) : IsoAlgebra (shift τ) :=
  IsoAlgebra.mk (Discrete.mk x.val) (eqToIso (congrArg Discrete.mk x.property))

private abbrev uniqueArrow (i : {m : M // τ m = m}) :
    Unique (ArrowsTo (rep τ) (rep τ i)) where
  default := ⟨i, 𝟙 _⟩
  uniq a := by
    obtain ⟨j, f⟩ := a
    have h : i = j := Subtype.ext (Discrete.eq_of_hom f.hom.f)
    subst j
    exact congrArg (Sigma.mk i) (ObjectProperty.hom_ext _ (Algebra.Hom.ext (Subsingleton.elim _ _)))

private theorem discreteMass [Finite {m : M // τ m = m}] :
    ∃ h : IsFinite (IsoAlgebra (shift τ)), stableCard h = Nat.card {m : M // τ m = m} := by
  let I := {m : M // τ m = m}
  let : Fintype I := Fintype.ofFinite _
  let : IsGroupoid (IsoAlgebra (shift τ)) := by
    have := isGroupoid_of_reflects_iso (Algebra.forget (shift τ))
    constructor
    intro X Y f
    exact (ObjectProperty.isIso_hom_iff f).mp (by infer_instance)
  have hc (x : IsoAlgebra (shift τ)) : ∃ i, Nonempty (x ≅ rep τ i) := by
    let i : I := ⟨x.carrier.as, Discrete.eq_of_hom x.obj.str⟩
    let f : x ⟶ rep τ i := ObjectProperty.homMk { f := 𝟙 x.carrier, h := Subsingleton.elim _ _ }
    exact ⟨i, ⟨asIso f⟩⟩
  let (i : I) : Unique (ArrowsTo (rep τ) (rep τ i)) := uniqueArrow τ i
  obtain ⟨h, he⟩ := presentation.{w,w,w,0,0}.1 _ I (rep τ) hc (fun _ => inferInstance)
  refine ⟨h, ?_⟩
  unfold stableCard
  rw [he]
  simp [Nat.card_eq_fintype_card, I]

variable {C : Type u} [Category.{v} C] [IsGroupoid C] (P : CoarseClasses C M)

/-- Coarse point projection, regarded as a functor. -/
def projection : C ⥤ Discrete M where
  obj x := Discrete.mk (P.point x)
  map {x y} f := eqToHom (congrArg Discrete.mk ((P.same x y).mpr ⟨asIso f⟩))

instance : P.projection.Full where
  map_surjective {x y} f := by
    obtain ⟨i⟩ := (P.same x y).mp (Discrete.eq_of_hom f)
    exact ⟨i.hom, Subsingleton.elim _ _⟩

instance : P.projection.EssSurj where
  mem_essImage m := by
    obtain ⟨x, hx⟩ := P.onto m.as
    exact ⟨x, ⟨eqToIso (congrArg Discrete.mk hx)⟩⟩

theorem fixedMass (F : C ⥤ C) (hF : ∀ x, P.point (F.obj x) = τ (P.point x))
    [Finite {m : M // τ m = m}] :
    ∃ h : IsFinite (IsoAlgebra F), stableCard h = Nat.card {m : M // τ m = m} := by
  let e : P.projection ⋙ shift τ ≅ F ⋙ P.projection :=
    NatIso.ofComponents (fun x => eqToIso (congrArg Discrete.mk (hF x).symm))
      (fun _ => Subsingleton.elim _ _)
  have hπ (x : C) : Finite (InertiaKernel P.projection x) := by
    let := P.finite x
    exact Subtype.finite
  obtain ⟨h, hc⟩ := discreteMass τ
  obtain ⟨h', he⟩ := fixedGroupoidMass C _ P.projection hπ F _ e h
  exact ⟨h', (he ℂ ⟨fun _ => 1, fun _ => rfl⟩).trans hc⟩

end CoarseClasses
end Langlands.Endoscopy.Weighted
