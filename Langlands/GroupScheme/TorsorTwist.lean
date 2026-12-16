import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.CocycleTorsor

/-! # Twisting schemes and torsors by an fppf torsor -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S}

/-- A diagonal quotient which becomes the given scheme over the torsor. -/
structure IsTwist (P : FppfTorsor H) {Y Z : Over S} [ModObj H.X Y]
    (q : P.X ⊗ Y ⟶ Z) : Prop where
  invariant : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (y : T ⟶ Y),
    lift (h • p) (h • y) ≫ q = lift p y ≫ q
  isIso_pair : IsIso (lift (fst P.X Y) q)

namespace IsTwist

variable {P : FppfTorsor H} {Y Z : Over S} [ModObj H.X Y] {q : P.X ⊗ Y ⟶ Z}
  (D : IsTwist P q)

include D

theorem fppf : Flat q.left ∧ LocallyOfFinitePresentation q.left ∧ Surjective q.left := by
  let e := lift (fst P.X Y) q
  have : IsIso e := D.isIso_pair
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget S).map e))
  have eq : e.left ≫ Limits.pullback.snd P.X.hom Z.hom = q.left :=
    congrArg CommaMorphism.left (lift_snd (fst P.X Y) q)
  rw [← eq]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem effectiveEpi : EffectiveEpi q.left := by
  obtain ⟨_, _, _⟩ := D.fppf
  infer_instance

/-- A point of the torsor identifies the twisted scheme with the original one on that test. -/
def pointEquiv {T : Over S} (p : T ⟶ P.X) : (T ⟶ Y) ≃ (T ⟶ Z) := by
  let e := lift (fst P.X Y) q
  have : IsIso e := D.isIso_pair
  refine ⟨fun y => lift p y ≫ q, fun z => lift p z ≫ inv e ≫ snd _ _, ?_, ?_⟩
  · intro y
    dsimp only
    have he : lift p y ≫ e = lift p (lift p y ≫ q) := by
      unfold e
      rw [comp_lift, lift_fst]
    rw [← he, Category.assoc, IsIso.hom_inv_id_assoc, lift_snd]
  · intro z
    dsimp only
    have he : inv e ≫ fst P.X Y = fst P.X Z := by
      rw [← cancel_epi e, IsIso.hom_inv_id_assoc]
      exact (lift_fst _ _).symm
    have hp : lift p (lift p z ≫ inv e ≫ snd _ _) = lift p z ≫ inv e := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, he, lift_fst]
      · rw [lift_snd, Category.assoc]
    rw [hp, ← show e ≫ snd P.X Z = q from lift_snd _ _, Category.assoc,
      IsIso.inv_hom_id_assoc, lift_snd]

@[simp] lemma pointEquiv_apply {T : Over S} (p : T ⟶ P.X) (y : T ⟶ Y) :
    D.pointEquiv p y = lift p y ≫ q := rfl

/-- Equality of two representatives is precisely translation by a unique diagonal element. -/
theorem fiber_iff {T : Over S} (p p' : T ⟶ P.X) (y y' : T ⟶ Y) :
    lift p y ≫ q = lift p' y' ≫ q ↔ ∃! h : T ⟶ H.X, h • p = p' ∧ h • y = y' := by
  constructor
  · intro he
    obtain ⟨h, hp, hu⟩ := P.simplyTransitive p p'
    refine ⟨h, ⟨hp, (D.pointEquiv p').injective ?_⟩, fun k hk => hu k hk.1⟩
    rw [pointEquiv_apply, pointEquiv_apply, ← hp, D.invariant, hp]
    exact he
  · rintro ⟨h, ⟨hp, hy⟩, _⟩
    rw [← hp, ← hy, D.invariant]

theorem hom_ext {V : Over S} {a b : Z ⟶ V}
    (h : ∀ {T : Over S} (p : T ⟶ P.X) (y : T ⟶ Y),
      lift p y ≫ q ≫ a = lift p y ≫ q ≫ b) : a = b := by
  have := D.effectiveEpi
  apply CocycleTorsor.hom_ext_of_effectiveEpi q
  simpa only [lift_fst_snd, Category.id_comp] using h (fst _ _) (snd _ _)

/-- Every diagonal-invariant map factors uniquely through the quotient. -/
theorem existsUnique_desc {V : Over S} (a : P.X ⊗ Y ⟶ V)
    (ha : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (y : T ⟶ Y),
      lift (h • p) (h • y) ≫ a = lift p y ≫ a) :
    ∃! b : Z ⟶ V, q ≫ b = a := by
  have := D.effectiveEpi
  have hc {T : Over S} (u v : T ⟶ P.X ⊗ Y) (huv : u ≫ q = v ≫ q) : u ≫ a = v ≫ a := by
    have eta (w : T ⟶ P.X ⊗ Y) : lift (w ≫ fst _ _) (w ≫ snd _ _) = w := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    obtain ⟨h, ⟨hp, hy⟩, _⟩ := (D.fiber_iff (u ≫ fst _ _) (v ≫ fst _ _)
      (u ≫ snd _ _) (v ≫ snd _ _)).mp (by rw [eta, eta, huv])
    simpa only [hp, hy, eta] using (ha h (u ≫ fst _ _) (u ≫ snd _ _)).symm
  obtain ⟨b, hb⟩ := CocycleTorsor.exists_desc q a hc
  exact ⟨b, hb, fun _ hc' => CocycleTorsor.hom_ext_of_effectiveEpi q (hc'.trans hb.symm)⟩

end IsTwist

/-- Contracting with a torsor on which the twisting group acts by automorphisms. -/
structure TwistedTorsor (P : FppfTorsor H) (R : FppfTorsor G) [ModObj H.X R.X] where
  Q : FppfTorsor G
  q : P.X ⊗ R.X ⟶ Q.X
  invariant : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
    lift (h • p) (h • r) ≫ q = lift p r ≫ q
  isIso_pair : IsIso (lift (fst P.X R.X) q)
  equivariant : ∀ {T : Over S} (g : T ⟶ G.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
    lift p (g • r) ≫ q = g • (lift p r ≫ q)

theorem TwistedTorsor.isTwist {P : FppfTorsor H} {R : FppfTorsor G} [ModObj H.X R.X]
    (D : TwistedTorsor P R) : IsTwist P D.q := ⟨D.invariant, D.isIso_pair⟩

/-- Existence of contracted products of torsors with commuting actions. -/
def TwistedTorsorStatement : Prop :=
  ∀ {S : Scheme.{u}} {H G : GroupScheme S} [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (P : FppfTorsor H) (R : FppfTorsor G) [ModObj H.X R.X],
    (∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (r : T ⟶ R.X),
      h • (g • r) = g • (h • r)) → Nonempty (TwistedTorsor P R)

end Langlands.GroupScheme.FppfTorsor
