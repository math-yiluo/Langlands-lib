import Langlands.Ngo.Counting.LatticeGroupExistence.Etale

/-! # Quotients from equivariant origins in the geometric components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.LatticeQuotient
open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (.of k))}
    {N : GroupScheme (Spec (.of k))} {P C : Over (Spec (.of k))}

/-- A discrete scheme of origins and a finite étale scheme of their orbits
suffice to build the quotient. -/
theorem ofOrigins [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G)
    (i : N ⟶ G.toGrp) [IsOpenImmersion i.hom.hom.left]
    [LocallyOfFiniteType N.X.hom] [QuasiCompact N.X.hom]
    [Etale P.hom] [Etale C.hom] [QuasiCompact C.hom]
    (u : P ⟶ G.X) (v : P ⟶ C)
    (hdec : Function.Bijective (fun p : (Test k ⟶ P) × (Test k ⟶ N.X) =>
      (p.1 ≫ u) * (p.2 ≫ i.hom.hom)))
    (hv : Function.Surjective (fun x : Test k ⟶ P => x ≫ v))
    (hact : ∀ (d : Test k ⟶ L.D.X) (x : Test k ⟶ P),
      ∃ y : Test k ⟶ P, (d ≫ L.incl.hom.hom) * (x ≫ u) = y ≫ u ∧ x ≫ v = y ≫ v)
    (htrans : ∀ (x y : Test k ⟶ P), x ≫ v = y ≫ v →
      ∃ d : Test k ⟶ L.D.X, (d ≫ L.incl.hom.hom) * (x ≫ u) = y ≫ u) :
    ∃ (Q : CommGroupScheme (Spec (.of k))) (π : G.toGrp ⟶ Q.toGrp),
      LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L π := by
  let j := i.hom.hom
  let t := translate u j
  have ht {T : Over (Spec (.of k))} (w : T ⟶ P ⊗ N.X) :
      w ≫ t = (w ≫ fst _ _ ≫ u) * (w ≫ snd _ _ ≫ j) := MonObj.comp_mul _ _ _
  have : Etale t.left := translate_etale u i.hom.hom
  have : IsIso t := by
    apply iso
    constructor
    · intro p p' h
      dsimp only at h
      rw [ht, ht] at h
      have he := hdec.1 (a₁ := (p ≫ fst _ _, p ≫ snd _ _))
        (a₂ := (p' ≫ fst _ _, p' ≫ snd _ _)) (by simpa only [Category.assoc] using h)
      exact CartesianMonoidalCategory.hom_ext p p' (congrArg Prod.fst he) (congrArg Prod.snd he)
    · intro z
      obtain ⟨⟨x, n⟩, he⟩ := hdec.2 z
      exact ⟨lift x n, by dsimp only; rw [ht, lift_fst_assoc, lift_snd_assoc]; exact he⟩
  have : Etale (v.left ≫ C.hom) := by rw [Over.w]; infer_instance
  have : Etale v.left := Etale.of_comp _ C.hom
  have : Etale (Over.Hom.left (𝟙 N.X)) := inferInstanceAs (Etale (𝟙 N.X.left))
  let q := inv t ≫ (v ⊗ₘ 𝟙 N.X)
  have : Etale q.left := by
    have := etaleTensor v (𝟙 N.X)
    have : IsIso (inv t).left := (Over.forget _).map_isIso (inv t)
    unfold q
    rw [Over.comp_left]
    infer_instance
  have : LocallyOfFiniteType (C ⊗ N.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst C.hom N.X.hom ≫ C.hom))
  have : QuasiCompact (C ⊗ N.X).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst C.hom N.X.hom ≫ C.hom))
  have dec {T : Over (Spec (.of k))} (a : T ⟶ G.X) :
      ∃ (x : T ⟶ P) (n : T ⟶ N.X), a = (x ≫ u) * (n ≫ j) := by
    refine ⟨(a ≫ inv t) ≫ fst _ _, (a ≫ inv t) ≫ snd _ _, ?_⟩
    rw [Category.assoc (a ≫ inv t), Category.assoc (a ≫ inv t), ← ht]
    simp
  have ev {T : Over (Spec (.of k))} (x : T ⟶ P) (n : T ⟶ N.X) :
      ((x ≫ u) * (n ≫ j)) ≫ q = lift (x ≫ v) n := by
    have h : lift x n ≫ t = (x ≫ u) * (n ≫ j) := by rw [ht, lift_fst_assoc, lift_snd_assoc]
    rw [← h, Category.assoc, show t ≫ q = v ⊗ₘ 𝟙 N.X by simp [q], lift_map, Category.comp_id]
  have : Surjective q.left := by
    apply surj
    intro w
    obtain ⟨x, hx⟩ := hv (w ≫ fst _ _)
    refine ⟨(x ≫ u) * ((w ≫ snd _ _) ≫ j), ?_⟩
    dsimp only at hx ⊢
    rw [ev, hx, lift_comp_fst_snd]
  have hi {T : Over (Spec (.of k))} (d : T ⟶ L.D.X) (x : T ⟶ P) :
      ((d ≫ L.incl.hom.hom) * (x ≫ u)) ≫ q = lift (x ≫ v) 1 := by
    have := L.étale
    have := etaleProduct L.D.X P
    have e : ((fst L.D.X P ≫ L.incl.hom.hom) * (snd L.D.X P ≫ u)) ≫ q =
        lift (snd L.D.X P ≫ v) (1 : L.D.X ⊗ P ⟶ N.X) := by
      apply etale_ext
      intro p
      obtain ⟨y, hy, hy'⟩ := hact (p ≫ fst _ _) (p ≫ snd _ _)
      rw [← Category.assoc, MonObj.comp_mul, ← Category.assoc p (fst _ _), ← Category.assoc p (snd _ _),
        hy, comp_lift, ← Category.assoc p (snd _ _), hy', MonObj.comp_one]
      simpa only [MonObj.one_comp, mul_one] using ev y 1
    have e' := congrArg (fun a => lift d x ≫ a) e
    simpa only [← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd, comp_lift,
      MonObj.comp_one] using e'
  apply ofProjection L q
  apply allFibres L q
  · intro T d a
    obtain ⟨x, n, rfl⟩ := dec a
    obtain ⟨y, m, hm⟩ := dec ((d ≫ L.incl.hom.hom) * (x ≫ u))
    have e := hi d x
    rw [hm, ev] at e
    have em : m = 1 := by simpa using congrArg (fun z => z ≫ snd C N.X) e
    have ey : y ≫ v = x ≫ v := by simpa using congrArg (fun z => z ≫ fst C N.X) e
    rw [← mul_assoc, hm, em, show (1 : T ⟶ N.X) ≫ j = 1 from MonObj.one_comp _,
      mul_one, ev, ev, ey]
  · intro a b e
    obtain ⟨x, m, rfl⟩ := dec a
    obtain ⟨y, n, rfl⟩ := dec b
    rw [ev, ev] at e
    have em : m = n := by simpa using congrArg (fun z => z ≫ snd C N.X) e
    obtain ⟨d, hd⟩ := htrans x y (by simpa using congrArg (fun z => z ≫ fst C N.X) e)
    exact ⟨d, by rw [← mul_assoc, hd, em]⟩

end Langlands.Ngo.Counting.LatticeQuotient
