import Langlands.GroupScheme.TorsorTwistDescent

/-! # Associativity of the action of commutative torsors by twisting -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor.TwistedTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} [IsCommMonObj H.X]
  {P P' : FppfTorsor H} {R : FppfTorsor G} [ModObj H.X R.X]
  (A : ContractedProduct P P') (W : TwistedTorsor A.Q R)

/-- A map out of a twist by a product is determined on triple representatives. -/
theorem triple_ext {Y : Over S} {a b : W.Q.X ⟶ Y}
    (e : ∀ {T : Over S} (p : T ⟶ P.X) (p' : T ⟶ P'.X) (r : T ⟶ R.X),
      lift (lift p p' ≫ A.q) r ≫ W.q ≫ a = lift (lift p p' ≫ A.q) r ≫ W.q ≫ b) :
    a = b := by
  apply W.isTwist.hom_ext
  intro T z r
  apply A.local_lift_ext z
  intro U t p p' he
  rw [comp_lift_assoc, comp_lift_assoc, ← he, e]

attribute [local instance] residualAction

variable (U : TwistedTorsor P' R) (V : TwistedTorsor P U.Q)

private theorem lift_balanced {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (p' : T ⟶ P'.X)
    (r : T ⟶ R.X) :
    lift (h • p) (lift p' r ≫ U.q) ≫ V.q = lift p (lift (h • p') r ≫ U.q) ≫ V.q := by
  have e := V.invariant h p (lift (h • p') r ≫ U.q)
  rw [U.residual_smul, U.invariant] at e
  exact e

private theorem exists_associator :
    ∃ f : W.Q.EquivariantMap V.Q.X, ∀ {T : Over S}
      (p : T ⟶ P.X) (p' : T ⟶ P'.X) (r : T ⟶ R.X),
      lift (lift p p' ≫ A.q) r ≫ W.q ≫ f.hom = lift p (lift p' r ≫ U.q) ≫ V.q := by
  obtain ⟨b, hb⟩ := A.exists_param R.X V.Q.X
    (fun r p p' => lift p (lift p' r ≫ U.q) ≫ V.q)
    (by intro T Z t r p p'; rw [comp_lift_assoc, comp_lift_assoc])
    (by intro T r h p p'; exact lift_balanced U V h p p' r)
  let c := lift (snd A.Q.X R.X) (fst A.Q.X R.X) ≫ b
  have hc {T : Over S} (z : T ⟶ A.Q.X) (r : T ⟶ R.X) :
      lift z r ≫ c = lift r z ≫ b := by
    unfold c
    rw [comp_lift_assoc, lift_fst, lift_snd]
  have hi {T : Over S} (h : T ⟶ H.X) (z : T ⟶ A.Q.X) (r : T ⟶ R.X) :
      lift (h • z) (h • r) ≫ c = lift z r ≫ c := by
    rw [hc, hc]
    apply A.local_lift_ext z
    intro Z t p p' he
    rw [comp_lift_assoc, comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, ← he,
      ← A.smul_right, hb, hb, U.invariant]
  have hg {T : Over S} (g : T ⟶ G.X) (z : T ⟶ A.Q.X) (r : T ⟶ R.X) :
      lift z (g • r) ≫ c = g • (lift z r ≫ c) := by
    rw [hc, hc]
    apply A.local_lift_ext z
    intro Z t p p' he
    rw [comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, comp_lift_assoc, ← he,
      hb, hb, U.equivariant, V.equivariant]
  obtain ⟨f, hf, _⟩ := W.existsUnique_equivariant c hi hg
  refine ⟨f, ?_⟩
  intro T p p' r
  rw [hf, hc, hb]

/-- Twisting by a product is canonically isomorphic to twisting successively. -/
def associator : W.Q ⟶ V.Q :=
  (exists_associator A W U V).choose.toHom

@[reassoc] lemma lift_associator {T : Over S} (p : T ⟶ P.X) (p' : T ⟶ P'.X) (r : T ⟶ R.X) :
    lift (lift p p' ≫ A.q) r ≫ W.q ≫ (associator A W U V).iso.hom =
      lift p (lift p' r ≫ U.q) ≫ V.q :=
  (exists_associator A W U V).choose_spec p p' r

theorem associator_unique (f : W.Q ⟶ V.Q)
    (hf : ∀ {T : Over S} (p : T ⟶ P.X) (p' : T ⟶ P'.X) (r : T ⟶ R.X),
      lift (lift p p' ≫ A.q) r ≫ W.q ≫ f.iso.hom = lift p (lift p' r ≫ U.q) ≫ V.q) :
    f = associator A W U V := by
  apply Hom.ext
  apply Iso.ext
  apply triple_ext A W
  intro T p p' r
  rw [hf, lift_associator]

/-- The two residual actions agree under the associator. -/
theorem associator_compatible : Compatible H (associator A W U V) := by
  intro T h z
  apply W.isTwist.local_lift_ext z
  intro Z t x r hx
  rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc,
    ← hx, W.residual_smul, Category.assoc, Category.assoc]
  apply A.local_lift_ext x
  intro Y y p p' he
  rw [comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, comp_lift_assoc, ← he,
    lift_associator, lift_associator, V.residual_smul, U.residual_smul]

/-- The associator preserves every section descended from an invariant map. -/
theorem associator_descend {Y : Over S} [ModObj G.X Y] (a : R.EquivariantMap Y)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom) :
    (associator A W U V).iso.hom ≫ (V.descend (U.descend a hi) (U.residual_fixed a hi)).hom =
      (W.descend a hi).hom := by
  apply triple_ext A W
  intro T p p' r
  rw [lift_associator_assoc, q_descend, q_descend, lift_snd_assoc, lift_snd_assoc,
    lift_descend]

end Langlands.GroupScheme.FppfTorsor.TwistedTorsor
