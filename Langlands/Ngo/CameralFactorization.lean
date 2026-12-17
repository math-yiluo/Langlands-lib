import Langlands.Ngo.CameralComparison

/-! # Factorization through the cameral root conditions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {H : Test k P ⥤ GrpCat.{u}} (j : H ⟶ fixed k P)

theorem inclusion_cancel {f g : H ⟶ rootFunctor k P}
    (h : f ≫ inclusion k P = g ≫ inclusion k P) : f = g := by
  apply NatTrans.ext
  funext A
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro a
  exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h A) a)

/-- Restrict the codomain of a natural family of homomorphisms landing in $J'$. -/
def factor (h : ∀ A a, j.app A a ∈ rootPoints k P A) : H ⟶ rootFunctor k P where
  app A := GrpCat.ofHom ((j.app A).hom.codRestrict _ (h A))
  naturality A B f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact Subtype.ext (ConcreteCategory.congr_hom (j.naturality f) a)

@[simp] theorem factor_inclusion (h : ∀ A a, j.app A a ∈ rootPoints k P A) :
    factor j h ≫ inclusion k P = j := by
  apply NatTrans.ext
  funext A
  rfl

/-- A criterion on all affine tests for identifying a group functor with $J'$. -/
theorem factor_iso_iff :
    (∃ e : H ≅ rootFunctor k P, e.hom ≫ inclusion k P = j) ↔
      ∀ A, Function.Injective (j.app A) ∧
        ∀ t : fixedPoints k P A, t ∈ rootPoints k P A ↔ ∃ a, j.app A a = t := by
  constructor
  · rintro ⟨e, rfl⟩ A
    have he := (ConcreteCategory.isIso_iff_bijective (e.hom.app A)).mp (by infer_instance)
    refine ⟨fun _ _ h => he.1 (Subtype.ext h), fun t => ⟨fun ht => ?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := he.2 (⟨t, ht⟩ : rootPoints k P A)
      exact ⟨a, congrArg Subtype.val ha⟩
    · rintro ⟨a, rfl⟩
      exact (e.hom.app A a).property
  · intro h
    have hm : ∀ A a, j.app A a ∈ rootPoints k P A :=
      fun A a => ((h A).2 _).mpr ⟨a, rfl⟩
    have (A : Test k P) : IsIso ((factor j hm).app A) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun _ _ ha => (h A).1 (congrArg Subtype.val ha), fun t => ?_⟩
      obtain ⟨a, ha⟩ := ((h A).2 _).mp t.property
      exact ⟨a, Subtype.ext ha⟩
    have := NatIso.isIso_of_isIso_app (factor j hm)
    exact ⟨asIso (factor j hm), factor_inclusion j hm⟩

end Cameral

/-- The normalized comparison identifies the regular centralizer with the
subfunctor of the fixed Weil restriction cut out by the root conditions. -/
def CameralFactorizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed k p.rootDatum,
      Cameral.IsComparison p b ε j →
        ∃ e : affinePointFunctor (regularCentralizer b ε) ≅ Cameral.rootFunctor k p.rootDatum,
          e.hom ≫ Cameral.inclusion k p.rootDatum = j

end Langlands.Ngo
