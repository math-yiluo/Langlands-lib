import Langlands.Ngo.Hitchin.SheetRotationProof
import Langlands.Ngo.Hitchin.TameSheetLoop

/-! # Character evaluations on punctured disc loops -/

noncomputable section
universe u v w t e
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H₀ : CommGroupScheme X.left} {D : Support (X := X) H₀} {v₀ : D.bad} (d : D.Disc v₀)
  {J K H : CommGroupScheme X.left} {Z : Scheme.{u}} {p : Z ⟶ X.left}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (τ : G →* Aut (Over.mk p)) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)
  {T : Over X.left} (l : T ⟶ Over.mk p) (f : T ⟶ d.overlap)
  {F : Type u} [Field F] (r : Γ(T.left, ⊤) →+* F)

theorem loopPoint_changeGroup (i : J ⟶ H) (x : d.loops J) :
    d.loopPoint H (d.changeGroup i x) =
      d.loopPoint J x ≫ (CommGroupScheme.groupHom i).hom.hom :=
  Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj d.p) x
    (CommGroupScheme.groupHom i).hom.hom

theorem loopCharacter_apply (κ : H ⟶ K) (z : d.loops H) :
    d.loopCharacter E U b R l f r κ z = (Units.map r.toMonoidHom).comp
      (E.sheetCharacter U b R l (f ≫ d.loopPoint H z ≫
        (CommGroupScheme.groupHom κ).hom.hom)) := rfl

theorem loopCharacter_changeGroup (κ : H ⟶ K) {H' : CommGroupScheme X.left}
    (i : H' ⟶ H) (z : d.loops H') :
    d.loopCharacter E U b R l f r κ (d.changeGroup i z) =
      d.loopCharacter E U b R l f r (i ≫ κ) z := by
  simp only [loopCharacter_apply, loopPoint_changeGroup, comp_groupHom_comp]

/-- Transport the three sheet identities to field-valued units on loops. -/
theorem loopRotation [Algebra (LaurentSeries k) F]
    (β : T ⟶ T) (h : G) (s : Module.End ℤ M) (σ : F ≃ₐ[LaurentSeries k] F)
    (hf : β ≫ f = f) (hl : β ≫ l = l ≫ (τ h⁻¹).asIso.hom)
    (hs : ∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n)
    (hr : ∀ z, r (β.left.appTop z) = σ (r z)) :
    let α := E.inducedAction τ U b ρ
    let a := d.loopValues E τ l f r
    let ev := fun {H : CommGroupScheme X.left} => d.loopCharacter (H := H) E U b R l f r
    (∀ y g, a y (h * g) = Units.map σ.toMonoidHom (a y g)) ∧
    (∀ {H : CommGroupScheme X.left} (κ : H ⟶ K), (∀ g, κ ≫ (α g).asHom = κ) →
      ∀ z, ev κ z ∈ tameTorus s σ) ∧
    ∀ (y : d.loops J) (n : N) (x : M),
      ev (U.column b n ≫ ∑ g, (α g).asHom) y (ofAdd x) =
        ∏ g, a y g ^ R.toPerfPair x (ρ g n) := by
  obtain ⟨ha, he, hn⟩ := sheetRotation E τ U b R ρ l f β h s hf hl hs
  have hm (z : Γ(T.left, ⊤)ˣ) : Units.map r.toMonoidHom
      (Units.map β.left.appTop.hom.toMonoidHom z) =
      Units.map σ.toMonoidHom (Units.map r.toMonoidHom z) := Units.ext (hr z.val)
  refine ⟨fun y g => ?_, fun {H} κ hκ z x => ?_, fun y n x => ?_⟩
  · exact (congrArg (Units.map r.toMonoidHom) (ha (d.loopPoint J y) g)).trans (hm _)
  · have hfix (g : G) : (d.loopPoint H z ≫ (CommGroupScheme.groupHom κ).hom.hom) ≫
        (CommGroupScheme.groupHom (E.inducedAction τ U b ρ g).asHom).hom.hom =
        d.loopPoint H z ≫ (CommGroupScheme.groupHom κ).hom.hom := by
      rw [← comp_groupHom_comp, hκ]
    exact (congrArg (Units.map r.toMonoidHom) (he _ hfix x)).trans (hm _)
  · simp only [loopCharacter_apply, MonoidHom.comp_apply, loopValues]
    rw [← Category.assoc f, hn (d.loopPoint J y) n x, map_prod]
    simp only [map_zpow]

/-- The equivariant evaluation of the full model and the evaluation
on the neutral fixed group agree on the common connected source. -/
theorem loopRotationFixed [Algebra (LaurentSeries k) F]
    (β : T ⟶ T) (h : G) (s : Module.End ℤ M) (σ : F ≃ₐ[LaurentSeries k] F)
    (hf : β ≫ f = f) (hl : β ≫ l = l ≫ (τ h⁻¹).asIso.hom)
    (hs : ∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n)
    (hr : ∀ z, r (β.left.appTop z) = σ (r z))
    {V H' : CommGroupScheme X.left} [GeometricallyConnected H'.X.hom]
    (Q : PowerCoordinates K V G) (B : Q.NeutralNorm (E.inducedAction τ U b ρ))
    (i : H' ⟶ H) (j₀ : H ⟶ Q.fixedGroup (E.inducedAction τ U b ρ)) :
    let a := d.loopValues E τ l f r
    let ev' := d.loopCharacter E U b R l f r B.inc
    (∀ y g, a y (h * g) = Units.map σ.toMonoidHom (a y g)) ∧
    (∃ ev : d.loops H →* tameTorus s σ,
      (∀ z, (ev z).val = d.loopCharacter E U b R l f r (j₀ ≫ Q.fixedInclusion (E.inducedAction τ U b ρ)) z) ∧
      ∀ x : d.loops H', ev' (d.changeGroup (B.fixed.factor (i ≫ j₀)) x) =
        (ev (d.changeGroup i x)).val) ∧
    ∀ (y : d.loops J) (n : N) (x : M),
      ev' (d.changeGroup (U.column b n ≫ B.norm) y) (ofAdd x) =
        ∏ g, a y g ^ R.toPerfPair x (ρ g n) := by
  obtain ⟨ha, he, hn⟩ := d.loopRotation E τ U b R ρ l f r β h s σ hf hl hs hr
  let κ := j₀ ≫ Q.fixedInclusion (E.inducedAction τ U b ρ)
  have hκ (g : G) : κ ≫ (E.inducedAction τ U b ρ g).asHom = κ := by
    unfold κ
    rw [Category.assoc, Q.fixedInclusion_act]
  let ev := (d.loopCharacter E U b R l f r κ).codRestrict (tameTorus s σ) (he κ hκ)
  refine ⟨ha, ⟨ev, fun _ => rfl, fun x => ?_⟩, fun y n x => ?_⟩
  · change d.loopCharacter E U b R l f r B.inc _ =
      d.loopCharacter E U b R l f r κ (d.changeGroup i x)
    rw [loopCharacter_changeGroup, loopCharacter_changeGroup]
    unfold PowerCoordinates.NeutralNorm.inc κ
    rw [B.fixed.factor_inclusion_assoc, Category.assoc]
  · rw [loopCharacter_changeGroup, Category.assoc, B.norm_inc, Q.fixedNorm_inclusion]
    exact hn y n x

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
