import Langlands.CategoryTheory.AdjunctionLift
import Mathlib.CategoryTheory.Adjunction.Lifting.Left
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Lifting natural isomorphisms by the algebra comparison -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vA' vB' uA uB uA' uB'

variable {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
  [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
  {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
  (a : i ⊣ r) (a' : i' ⊣ r')
  {H F E : A' ⥤ A} {Hb Fb Eb : B' ⥤ B}

/-- The adjunct of an algebra morphism descends along the counit. -/
theorem comparison_of_regular (e : ∀ X, IsRegularEpi (a.counit.app X)) :
    (Monad.comparison a).Full ∧ (Monad.comparison a).Faithful := by
  let q := fun X => IsRegularEpi.getStruct (a.counit.app X)
  have : ∀ X, Epi (a.counit.app X) := fun X => (q X).epi
  have : r.Faithful := a.faithful_R_of_epi_counit_app
  refine ⟨⟨?_⟩, inferInstance⟩
  intro X Y f
  let x : r.obj X ⟶ r.obj Y := f.f
  let k : i.obj (r.obj X) ⟶ Y := i.map x ≫ a.counit.app Y
  have hk : r.map k = r.map (a.counit.app X) ≫ x := by
    unfold k
    rw [r.map_comp]
    exact f.h
  have w : i.map (r.map (a.counit.app X)) ≫ k = a.counit.app (i.obj (r.obj X)) ≫ k := by
    rw [← a.counit_naturality k, hk, i.map_comp, assoc]
  obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' (LiftLeftAdjoint.counitCoequalizes a q X) k w
  refine ⟨g, ?_⟩
  apply Monad.Algebra.Hom.ext
  change r.map g = x
  change X ⟶ Y at g
  apply (a.homEquiv (r.obj X) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, a.counit_naturality]
  exact hg

theorem presentation : Presentation.{vA,vB,uA,uB} := by
  intro A B _ _ i r a
  refine ⟨?_, comparison_of_regular a⟩
  intro hA hr X
  exact IsRegularEpiCategory.regularEpiOfEpi _

variable (φ : Hb ⋙ i ≅ i' ⋙ H) (ψ : H ⋙ r ≅ r' ⋙ Hb)

theorem mate_iff_counit : mateEquiv a' a φ.hom = ψ.inv ↔ CounitCompat a a' φ ψ := by
  constructor
  · intro h X
    rw [← mateEquiv_counit a' a φ.hom X, h, ← i.map_comp_assoc]
    simp
  · intro h
    ext X
    apply (a.homEquiv (Hb.obj (r'.obj X)) (H.obj X)).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, mateEquiv_counit]
    rw [← cancel_epi (i.map (ψ.hom.app X)), h X, ← i.map_comp_assoc]
    simp

theorem mate_iff_unit : mateEquiv a' a φ.hom = ψ.inv ↔ UnitCompat a a' φ ψ := by
  constructor
  · intro h Y
    unfold sigma
    rw [← assoc, ← dsimp% unit_mateEquiv a' a φ.hom Y, h]
    simp
  · intro h
    apply (mateEquiv a' a).symm.injective
    rw [Equiv.symm_apply_apply]
    ext Y
    apply (a.homEquiv (Hb.obj Y) (H.obj (i'.obj Y))).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← dsimp% unit_mateEquiv_symm a' a ψ.inv Y]
    rw [← cancel_mono (ψ.hom.app (i'.obj Y)), assoc, assoc]
    exact (h Y).trans (by simp)

theorem mates : Mates.{vA,vB,vA',vB',uA,uB,uA',uB'} := by
  intro A B A' B' _ _ _ _ i r i' r' a a' H Hb φ ψ
  exact ⟨mate_iff_counit a a' φ ψ, mate_iff_unit a a' φ ψ⟩

/-- Transport the comparison algebra action through the right comparison. -/
theorem transport_action (h : CounitCompat a a' φ ψ) (X : A') :
    r.map (a.counit.app (H.obj X)) ≫ ψ.hom.app X =
    r.map (i.map (ψ.hom.app X)) ≫ sigma φ ψ (r'.obj X) ≫ Hb.map (r'.map (a'.counit.app X)) := by
  rw [← h X, r.map_comp, r.map_comp, assoc, assoc,
    dsimp% ψ.hom.naturality (a'.counit.app X), sigma, assoc]

variable {φF : Fb ⋙ i ≅ i' ⋙ F} {ψF : F ⋙ r ≅ r' ⋙ Fb}
  {φE : Eb ⋙ i ≅ i' ⋙ E} {ψE : E ⋙ r ≅ r' ⋙ Eb} {α : Fb ≅ Eb}

theorem necessity {β : F ≅ E} (h : IsLift φF ψF φE ψE α β) : Intertwines φF ψF φE ψE α := by
  intro Y
  unfold sigma
  rw [assoc, ← h.2 (i'.obj Y), ← assoc, ← r.map_comp, h.1, r.map_comp, assoc]

private theorem respects_action (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (h : Intertwines φF ψF φE ψE α) (X : A') (x : r.obj (F.obj X) ⟶ r.obj (E.obj X))
    (hx : x ≫ ψE.hom.app X = ψF.hom.app X ≫ α.hom.app (r'.obj X)) :
    r.map (i.map x) ≫ r.map (a.counit.app (E.obj X)) = r.map (a.counit.app (F.obj X)) ≫ x := by
  rw [← cancel_mono (ψE.hom.app X), assoc, assoc, hx, ← assoc (r.map (a.counit.app (F.obj X))),
    transport_action a a' _ _ hE, transport_action a a' _ _ hF,
    ← r.map_comp_assoc, ← i.map_comp, hx, i.map_comp, r.map_comp, assoc, assoc, assoc,
    dsimp% α.hom.naturality (r'.map (a'.counit.app X))]
  rw [← assoc (sigma φF ψF _), h, assoc]

private theorem iso_of_action [(Monad.comparison a).Full] [(Monad.comparison a).Faithful]
    {X Y : A} (x : r.obj X ≅ r.obj Y)
    (hx : r.map (i.map x.hom) ≫ r.map (a.counit.app Y) = r.map (a.counit.app X) ≫ x.hom) :
    ∃ b : X ≅ Y, r.map b.hom = x.hom := by
  let e : (Monad.comparison a).obj X ≅ (Monad.comparison a).obj Y :=
    Monad.Algebra.isoMk x hx
  refine ⟨(Monad.comparison a).preimageIso e, ?_⟩
  exact congrArg (fun f : (Monad.comparison a).obj X ⟶ (Monad.comparison a).obj Y => f.f)
    ((Monad.comparison a).map_preimage e.hom)

private theorem lift_component [(Monad.comparison a).Full] [(Monad.comparison a).Faithful]
    (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (h : Intertwines φF ψF φE ψE α) (X : A') :
    ∃ b : F.obj X ≅ E.obj X, r.map b.hom ≫ ψE.hom.app X =
      ψF.hom.app X ≫ α.hom.app (r'.obj X) := by
  let x : r.obj (F.obj X) ≅ r.obj (E.obj X) :=
    ψF.app X ≪≫ α.app (r'.obj X) ≪≫ (ψE.app X).symm
  have hx : x.hom ≫ ψE.hom.app X = ψF.hom.app X ≫ α.hom.app (r'.obj X) := by
    simp [x]
  obtain ⟨b, hb⟩ := iso_of_action a x (respects_action a a' hF hE h X x.hom hx)
  exact ⟨b, by rw [hb, hx]⟩

/-- Uniqueness already follows from the right square when the right adjoint is faithful. -/
theorem unique [r.Faithful] {β γ : F ≅ E} (hβ : IsLift φF ψF φE ψE α β)
    (hγ : IsLift φF ψF φE ψE α γ) : β = γ := by
  ext X
  apply r.map_injective
  rw [← cancel_mono (ψE.hom.app X), hβ.2 X, hγ.2 X]

/-- Lift through a fully faithful comparison, recovering both prescribed squares. -/
theorem existsUnique_iso [(Monad.comparison a).Full] [(Monad.comparison a).Faithful]
    (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (h : Intertwines φF ψF φE ψE α) : ∃! β : F ≅ E, IsLift φF ψF φE ψE α β := by
  have : r.Faithful := ⟨fun e => (Monad.comparison a).map_injective (Monad.Algebra.Hom.ext e)⟩
  choose b hb using lift_component a a' hF hE h
  have nat : ∀ {X Y : A'} (f : X ⟶ Y), F.map f ≫ (b Y).hom = (b X).hom ≫ E.map f := by
    intro X Y f
    apply r.map_injective
    rw [r.map_comp, r.map_comp, ← cancel_mono (ψE.hom.app Y), assoc, assoc, hb,
      dsimp% ψE.hom.naturality f, ← assoc, dsimp% ψF.hom.naturality f, assoc,
      α.hom.naturality, ← assoc (r.map (b X).hom), hb, assoc]
  let β := NatIso.ofComponents b nat
  have hβ : IsLift φF ψF φE ψE α β := by
    refine ⟨?_, hb⟩
    intro Y
    apply r.map_injective
    change r.map (φF.hom.app Y ≫ (b (i'.obj Y)).hom) = _
    rw [r.map_comp, r.map_comp, ← cancel_mono (ψE.hom.app (i'.obj Y)), assoc, hb]
    simpa only [sigma, assoc] using h Y
  exact ⟨β, hβ, fun _ hγ => unique hγ hβ⟩

theorem criterion : Criterion.{vA,vB,vA',vB',uA,uB,uA',uB'} := by
  intro A B A' B' _ _ _ _ i r i' r' F E Fb Eb φF ψF φE ψE α
  refine ⟨fun _ h => necessity h, ?_⟩
  intro a a' full faithful hF hE h
  exact existsUnique_iso a a' hF hE h

/-- Lifting with just the regular epimorphic counits as presentation data. -/
theorem existsUnique_iso_of_regular (e : ∀ X, IsRegularEpi (a.counit.app X))
    (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (h : Intertwines φF ψF φE ψE α) : ∃! β : F ≅ E, IsLift φF ψF φE ψE α β := by
  obtain ⟨full, faithful⟩ := comparison_of_regular a e
  exact existsUnique_iso a a' hF hE h

/-- In particular, faithfulness from a category where all epis are regular suffices. -/
theorem nonempty_iso [IsRegularEpiCategory A] [r.Faithful]
    (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (h : Intertwines φF ψF φE ψE α) : Nonempty (F ≅ E) := by
  have e := (presentation a).1 inferInstance inferInstance
  obtain ⟨β, _, _⟩ := existsUnique_iso_of_regular a a' e hF hE h
  exact ⟨β⟩

/-- Contravariant case, using the opposite of the source adjunction. -/
theorem existsUnique_iso_op {s : A' ⥤ B'} {j : B' ⥤ A'} (d : s ⊣ j)
    [(Monad.comparison a).Full] [(Monad.comparison a).Faithful]
    {F E : A'ᵒᵖ ⥤ A} {Fb Eb : B'ᵒᵖ ⥤ B}
    {φF : Fb ⋙ i ≅ j.op ⋙ F} {ψF : F ⋙ r ≅ s.op ⋙ Fb}
    {φE : Eb ⋙ i ≅ j.op ⋙ E} {ψE : E ⋙ r ≅ s.op ⋙ Eb} {α : Fb ≅ Eb}
    (hF : CounitCompat a d.op φF ψF) (hE : CounitCompat a d.op φE ψE)
    (h : Intertwines φF ψF φE ψE α) : ∃! β : F ≅ E, IsLift φF ψF φE ψE α β :=
  existsUnique_iso a d.op hF hE h

theorem statement : Statement.{vA,vB,vA',vB',uA,uB,uA',uB'} :=
  ⟨presentation, mates, criterion⟩

end Langlands.CategoryTheory.AdjunctionLift
