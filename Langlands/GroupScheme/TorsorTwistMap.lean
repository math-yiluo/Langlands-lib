import Langlands.GroupScheme.TorsorTwist

/-! # Descent of equivariant maps and comparison of twists -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S}
  {P P' P'' : FppfTorsor H} {R R' R'' : FppfTorsor G}
  [ModObj H.X R.X] [ModObj H.X R'.X] [ModObj H.X R''.X]

/-- To check equality of maps out of a test, one can first lift a point of the twist. -/
theorem IsTwist.local_lift_ext {Y Z : Over S} [ModObj H.X Y] {q : P.X ⊗ Y ⟶ Z}
    (D : IsTwist P q) {T V : Over S} (z : T ⟶ Z) {a b : T ⟶ V}
    (h : ∀ {W : Over S} (t : W ⟶ T) (p : W ⟶ P.X) (y : W ⟶ Y),
      lift p y ≫ q = t ≫ z → t ≫ a = t ≫ b) : a = b := by
  have : EffectiveEpi (fst T P.X).left := by
    change EffectiveEpi (Limits.pullback.fst T.hom P.X.hom)
    infer_instance
  obtain ⟨y, hy⟩ := (D.pointEquiv (snd T P.X)).surjective (fst T P.X ≫ z)
  exact CocycleTorsor.hom_ext_of_effectiveEpi (fst T P.X) (h _ _ y hy)

namespace TwistedTorsor

variable (D : TwistedTorsor P R) {V : Over S} [ModObj G.X V]

/-- Equivariance can be checked on representatives of the twisted torsor. -/
theorem equivariant_of_lift (b : D.Q.X ⟶ V)
    (hb : ∀ {T : Over S} (g : T ⟶ G.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift p (g • r) ≫ D.q ≫ b = g • (lift p r ≫ D.q ≫ b))
    {T : Over S} (g : T ⟶ G.X) (z : T ⟶ D.Q.X) :
    (g • z) ≫ b = g • (z ≫ b) := by
  apply D.isTwist.local_lift_ext z
  intro W t p r he
  rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc,
    ← he, ← D.equivariant, Category.assoc, Category.assoc, hb]

/-- Descent for maps which are invariant under the diagonal action and equivariant
for the action on the second factor. -/
theorem existsUnique_equivariant (a : P.X ⊗ R.X ⟶ V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift (h • p) (h • r) ≫ a = lift p r ≫ a)
    (he : ∀ {T : Over S} (g : T ⟶ G.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift p (g • r) ≫ a = g • (lift p r ≫ a)) :
    ∃! b : D.Q.EquivariantMap V, D.q ≫ b.hom = a := by
  obtain ⟨b, hb, hu⟩ := D.isTwist.existsUnique_desc a hi
  refine ⟨⟨b, D.equivariant_of_lift b ?_⟩, hb, fun c hc => EquivariantMap.ext (hu c.hom hc)⟩
  intro T g p r
  rw [hb, he]

theorem existsUnique_descend (a : R.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom) :
    ∃! b : D.Q.EquivariantMap V, D.q ≫ b.hom = snd P.X R.X ≫ a.hom :=
  D.existsUnique_equivariant (snd P.X R.X ≫ a.hom)
    (by intro T h p r; rw [lift_snd_assoc, lift_snd_assoc, hi])
    (by intro T g p r; rw [lift_snd_assoc, lift_snd_assoc, a.equivariant])

/-- An invariant equivariant section on the second factor gives one on the twist. -/
def descend (a : R.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom) :
    D.Q.EquivariantMap V :=
  (D.existsUnique_descend a hi).choose

@[reassoc] lemma q_descend (a : R.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom) :
    D.q ≫ (D.descend a hi).hom = snd P.X R.X ≫ a.hom :=
  (D.existsUnique_descend a hi).choose_spec.1

@[simp] lemma lift_descend (a : R.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom)
    {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) :
    (lift p r ≫ D.q) ≫ (D.descend a hi).hom = r ≫ a.hom := by
  rw [Category.assoc, q_descend, lift_snd_assoc]

variable (E : TwistedTorsor P' R') (u : P ⟶ P') (v : R ⟶ R')

/-- The additional equivariance needed to change the representative on the second factor. -/
def Compatible (H : GroupScheme S) {R R' : FppfTorsor G} [ModObj H.X R.X]
    [ModObj H.X R'.X] (v : R ⟶ R') : Prop :=
  ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ v.iso.hom = h • (r ≫ v.iso.hom)

theorem Compatible.symm {v : R ⟶ R'} (hv : Compatible H v) : Compatible H v.symm := by
  intro T h r
  apply (cancel_mono v.iso.hom).mp
  change ((h • r) ≫ v.iso.inv) ≫ v.iso.hom = (h • (r ≫ v.iso.inv)) ≫ v.iso.hom
  rw [hv, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem exists_map (hv : Compatible H v) :
    ∃! a : D.Q.EquivariantMap E.Q.X, D.q ≫ a.hom = (u.iso.hom ⊗ₘ v.iso.hom) ≫ E.q :=
  D.existsUnique_equivariant _ (by
    intro T h p r
    rw [lift_map_assoc, lift_map_assoc, u.equivariant, hv, E.invariant]) (by
    intro T g p r
    rw [lift_map_assoc, lift_map_assoc, v.equivariant, E.equivariant])

private def mapHom (hv : Compatible H v) : D.Q.EquivariantMap E.Q.X :=
  (D.exists_map E u v hv).choose

@[reassoc] private lemma lift_mapHom (hv : Compatible H v) {T : Over S}
    (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift p r ≫ D.q ≫ (D.mapHom E u v hv).hom =
      lift (p ≫ u.iso.hom) (r ≫ v.iso.hom) ≫ E.q := by
  unfold mapHom
  rw [(D.exists_map E u v hv).choose_spec.1, lift_map_assoc]

private theorem mapHom_inv (hv : Compatible H v) :
    (D.mapHom E u v hv).hom ≫ (E.mapHom D u.symm v.symm hv.symm).hom = 𝟙 _ := by
  apply D.isTwist.hom_ext
  intro T p r
  rw [lift_mapHom_assoc, lift_mapHom]
  simp [Hom.symm]

/-- The canonical comparison for equivariantly isomorphic inputs. -/
def map (hv : Compatible H v) : D.Q ⟶ E.Q where
  iso := {
    hom := (D.mapHom E u v hv).hom
    inv := (E.mapHom D u.symm v.symm hv.symm).hom
    hom_inv_id := D.mapHom_inv E u v hv
    inv_hom_id := E.mapHom_inv D u.symm v.symm hv.symm }
  equivariant := (D.mapHom E u v hv).equivariant

@[reassoc] lemma lift_map (hv : Compatible H v) {T : Over S}
    (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift p r ≫ D.q ≫ (D.map E u v hv).iso.hom =
      lift (p ≫ u.iso.hom) (r ≫ v.iso.hom) ≫ E.q :=
  D.lift_mapHom E u v hv p r

theorem Compatible.id (H : GroupScheme S) (R : FppfTorsor G) [ModObj H.X R.X] :
    Compatible H (𝟙 R) := by
  intro T h r
  change (h • r) ≫ 𝟙 R.X = h • (r ≫ 𝟙 R.X)
  simp

theorem map_id :
    D.map D (𝟙 P) (𝟙 R) (Compatible.id H R) = 𝟙 D.Q := by
  apply Hom.ext
  apply Iso.ext
  apply D.isTwist.hom_ext
  intro T p r
  rw [lift_map]
  change lift (p ≫ 𝟙 _) (r ≫ 𝟙 _) ≫ D.q = lift p r ≫ D.q ≫ 𝟙 _
  simp

theorem Compatible.comp {v : R ⟶ R'} {v' : R' ⟶ R''}
    (hv : Compatible H v) (hv' : Compatible H v') : Compatible H (v ≫ v') := by
  intro T h r
  change (h • r) ≫ v.iso.hom ≫ v'.iso.hom = h • (r ≫ v.iso.hom ≫ v'.iso.hom)
  rw [← Category.assoc, hv, hv', Category.assoc]

theorem map_comp (hv : Compatible H v) (F : TwistedTorsor P'' R'')
    (u' : P' ⟶ P'') (v' : R' ⟶ R'') (hv' : Compatible H v') :
    D.map F (u ≫ u') (v ≫ v') (hv.comp hv') = D.map E u v hv ≫ E.map F u' v' hv' := by
  apply Hom.ext
  apply Iso.ext
  apply D.isTwist.hom_ext
  intro T p r
  change _ = lift p r ≫ D.q ≫ (D.map E u v hv).iso.hom ≫ (E.map F u' v' hv').iso.hom
  rw [lift_map, lift_map_assoc, lift_map]
  change lift (p ≫ u.iso.hom ≫ u'.iso.hom) (r ≫ v.iso.hom ≫ v'.iso.hom) ≫ F.q = _
  simp only [Category.assoc]

/-- Changing representatives preserves the descended section. -/
theorem map_descend (hv : Compatible H v)
    (a : R.EquivariantMap V) (a' : R'.EquivariantMap V)
    (hi : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom)
    (hi' : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ R'.X), (h • r) ≫ a'.hom = r ≫ a'.hom)
    (ha : v.iso.hom ≫ a'.hom = a.hom) :
    (D.map E u v hv).iso.hom ≫ (E.descend a' hi').hom = (D.descend a hi).hom := by
  apply D.isTwist.hom_ext
  intro T p r
  rw [lift_map_assoc, q_descend, q_descend, lift_snd_assoc, lift_snd_assoc,
    Category.assoc, ha]

end TwistedTorsor
end Langlands.GroupScheme.FppfTorsor
