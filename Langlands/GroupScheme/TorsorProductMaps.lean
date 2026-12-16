import Langlands.GroupScheme.TorsorTwistDescent

/-! # Equivariant maps, symmetry and associativity of contracted products -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor.ContractedProduct

variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X]
  {P R P' R' P'' R'' : FppfTorsor H} (D : ContractedProduct P R)

/-- A natural rule on representatives, equivariant in each argument, induces
a unique arrow from the contracted product. -/
theorem existsUnique_hom (V : FppfTorsor H)
    (a : ∀ {T : Over S}, (T ⟶ P.X) → (T ⟶ R.X) → (T ⟶ V.X))
    (hn : ∀ {T U : Over S} (t : T ⟶ U) (p : U ⟶ P.X) (r : U ⟶ R.X),
      t ≫ a p r = a (t ≫ p) (t ≫ r))
    (hl : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      a (h • p) r = h • a p r)
    (hr : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X),
      a p (h • r) = h • a p r) :
    ∃! f : D.Q ⟶ V, ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift p r ≫ D.q ≫ f.iso.hom = a p r := by
  let b := a (fst P.X R.X) (snd P.X R.X)
  have hb {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) : lift p r ≫ b = a p r := by
    unfold b
    rw [hn, lift_fst, lift_snd]
  obtain ⟨c, hc, _⟩ := D.existsUnique_desc b (by intro T h p r; rw [hb, hb, hl, hr])
  have he {T : Over S} (h : T ⟶ H.X) (z : T ⟶ D.Q.X) :
      (h • z) ≫ c = h • (z ≫ c) := by
    apply D.local_lift_ext z
    intro U t p r hz
    rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, ← hz,
      ← D.smul_left, Category.assoc, Category.assoc, hc, hb, hb, hl]
  let e : D.Q.EquivariantMap V.X := ⟨c, he⟩
  have hf {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) :
      lift p r ≫ D.q ≫ e.toHom.iso.hom = a p r := by
    change lift p r ≫ D.q ≫ c = _
    rw [hc, hb]
  refine ⟨e.toHom, hf, ?_⟩
  intro f h
  apply Hom.ext
  apply Iso.ext
  exact D.hom_ext fun p r => (h p r).trans (hf p r).symm

section Maps

variable (E : ContractedProduct P' R') (u : P ⟶ P') (v : R ⟶ R')

private theorem exists_map :
    ∃! f : D.Q ⟶ E.Q, ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift p r ≫ D.q ≫ f.iso.hom = lift (p ≫ u.iso.hom) (r ≫ v.iso.hom) ≫ E.q :=
  D.existsUnique_hom E.Q (fun p r => lift (p ≫ u.iso.hom) (r ≫ v.iso.hom) ≫ E.q)
    (by intro T U t p r; rw [comp_lift_assoc, Category.assoc, Category.assoc])
    (by intro T h p r; rw [u.equivariant, E.smul_left])
    (by intro T h p r; rw [v.equivariant, E.smul_right])

/-- Product of arrows for any choices of contracted products. -/
def map : D.Q ⟶ E.Q := (D.exists_map E u v).exists.choose

@[reassoc] lemma lift_map {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift p r ≫ D.q ≫ (D.map E u v).iso.hom =
      lift (p ≫ u.iso.hom) (r ≫ v.iso.hom) ≫ E.q :=
  (D.exists_map E u v).exists.choose_spec p r

theorem map_id : D.map D (𝟙 P) (𝟙 R) = 𝟙 D.Q := by
  apply Hom.ext
  apply Iso.ext
  apply D.hom_ext
  intro T p r
  rw [lift_map]
  change lift (p ≫ 𝟙 _) (r ≫ 𝟙 _) ≫ D.q = lift p r ≫ D.q ≫ 𝟙 _
  simp

theorem map_comp (F : ContractedProduct P'' R'') (u' : P' ⟶ P'') (v' : R' ⟶ R'') :
    D.map F (u ≫ u') (v ≫ v') = D.map E u v ≫ E.map F u' v' := by
  apply Hom.ext
  apply Iso.ext
  apply D.hom_ext
  intro T p r
  change _ = lift p r ≫ D.q ≫ (D.map E u v).iso.hom ≫ (E.map F u' v').iso.hom
  rw [lift_map, lift_map_assoc, lift_map]
  change lift (p ≫ u.iso.hom ≫ u'.iso.hom) (r ≫ v.iso.hom ≫ v'.iso.hom) ≫ F.q = _
  simp only [Category.assoc]

end Maps

section Symmetry

variable (E : ContractedProduct R P)

private theorem exists_braiding :
    ∃! f : D.Q ⟶ E.Q, ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X),
      lift p r ≫ D.q ≫ f.iso.hom = lift r p ≫ E.q :=
  D.existsUnique_hom E.Q (fun p r => lift r p ≫ E.q)
    (by intro T U t p r; rw [comp_lift_assoc])
    (fun h p r => E.smul_right h r p)
    (fun h p r => E.smul_left h r p)

/-- The transposition of factors. -/
def braiding : D.Q ⟶ E.Q := (D.exists_braiding E).exists.choose

@[reassoc] lemma lift_braiding {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift p r ≫ D.q ≫ (D.braiding E).iso.hom = lift r p ≫ E.q :=
  (D.exists_braiding E).exists.choose_spec p r

theorem symmetry : D.braiding E ≫ E.braiding D = 𝟙 D.Q := by
  apply Hom.ext
  apply Iso.ext
  apply D.hom_ext
  intro T p r
  change lift p r ≫ D.q ≫ (D.braiding E).iso.hom ≫ (E.braiding D).iso.hom =
    lift p r ≫ D.q ≫ 𝟙 _
  rw [lift_braiding_assoc, lift_braiding, Category.comp_id]

end Symmetry

section Associativity

variable {L : FppfTorsor H} (W : ContractedProduct D.Q L)
  (U : ContractedProduct R L) (V : ContractedProduct P U.Q)

/-- Triple representatives determine a map from the iterated product. -/
theorem triple_ext {Y : Over S} {a b : W.Q.X ⟶ Y}
    (he : ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) (l : T ⟶ L.X),
      lift (lift p r ≫ D.q) l ≫ W.q ≫ a = lift (lift p r ≫ D.q) l ≫ W.q ≫ b) :
    a = b := by
  apply W.hom_ext
  intro T z l
  apply D.local_lift_ext z
  intro Z t p r e
  rw [comp_lift_assoc, comp_lift_assoc, ← e, he]

private theorem exists_associator :
    ∃ f : W.Q ⟶ V.Q, ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) (l : T ⟶ L.X),
      lift (lift p r ≫ D.q) l ≫ W.q ≫ f.iso.hom = lift p (lift r l ≫ U.q) ≫ V.q := by
  obtain ⟨b, hb⟩ := D.exists_param L.X V.Q.X
    (fun l p r => lift p (lift r l ≫ U.q) ≫ V.q)
    (by intro T Z t l p r; rw [comp_lift_assoc, comp_lift_assoc])
    (by intro T l h p r; rw [V.balanced, U.smul_left])
  obtain ⟨f, hf, _⟩ := W.existsUnique_hom V.Q (fun z l => lift l z ≫ b)
    (by intro T Z t z l; rw [comp_lift_assoc])
    (by
      intro T h z l
      apply D.local_lift_ext z
      intro Z t p r e
      rw [comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, comp_lift_assoc, ← e,
        ← D.smul_left, hb, hb, V.smul_left])
    (by
      intro T h z l
      apply D.local_lift_ext z
      intro Z t p r e
      rw [comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, comp_lift_assoc, ← e,
        hb, hb, U.smul_right, V.smul_right])
  exact ⟨f, fun p r l => (hf _ l).trans (hb l p r)⟩

/-- The isomorphism from the left-associated to the right-associated product. -/
def associator : W.Q ⟶ V.Q := (D.exists_associator W U V).choose

@[reassoc] lemma lift_associator {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) (l : T ⟶ L.X) :
    lift (lift p r ≫ D.q) l ≫ W.q ≫ (D.associator W U V).iso.hom =
      lift p (lift r l ≫ U.q) ≫ V.q :=
  (D.exists_associator W U V).choose_spec p r l

theorem associator_unique (f : W.Q ⟶ V.Q)
    (hf : ∀ {T : Over S} (p : T ⟶ P.X) (r : T ⟶ R.X) (l : T ⟶ L.X),
      lift (lift p r ≫ D.q) l ≫ W.q ≫ f.iso.hom = lift p (lift r l ≫ U.q) ≫ V.q) :
    f = D.associator W U V := by
  apply Hom.ext
  apply Iso.ext
  exact D.triple_ext W fun p r l => (hf p r l).trans (D.lift_associator W U V p r l).symm

end Associativity

end Langlands.GroupScheme.FppfTorsor.ContractedProduct
