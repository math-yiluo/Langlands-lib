import Langlands.Ngo.Endoscopy.Pointed
import Langlands.Endoscopy.Weighted.ParameterRestriction
import Langlands.Endoscopy.Weighted.RegularParameterProof

/-! # Regular parameters of a pointed endoscopic datum -/

noncomputable section
namespace Langlands.Ngo.PointedDatum

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms D.datum D.base} (d : PointedDatum D ρG)

/-- Roots of the endoscopic group, indexed in the ambient datum. -/
def rootSet : Set D.I := {i | d.κ (Multiplicative.ofAdd (D.datum.coroot i)) = 1}

/-- On the common lattice the endoscopic action includes the Weyl component. -/
def parameterAction : Γ →* D.datum.Aut := (extendedAut D).comp d.θ

/-- The action on the full endoscopic root datum. -/
def endoscopicAction : Γ →* d.H.datum.Aut :=
  (basedAutomorphisms d.H.datum d.H.base).subtype.comp d.ρH

/-- The ambient action before the Weyl twist. -/
def ambientAction (ρ : Γ →* basedAutomorphisms D.datum D.base) : Γ →* D.datum.Aut :=
  (basedAutomorphisms D.datum D.base).subtype.comp ρ

theorem endoscopic_weight (γ : Γ) :
    (d.endoscopicAction γ).weightEquiv = (d.parameterAction γ).weightEquiv :=
  kappaOH_weight D d.κ d.b (d.ρκ γ)

/-- The inverse character on the cocharacter lattice, in the ordinary class convention. -/
def unitCharacter (y : D.Y) : ℂ := (d.κ⁻¹ (Multiplicative.ofAdd y) : ℂˣ)

theorem unitCharacter_action (γ : Γ) (y : D.Y) :
    d.unitCharacter ((d.parameterAction γ).coweightEquiv y) = d.unitCharacter y := by
  unfold unitCharacter
  have h : dualAction D (d.parameterAction γ) d.κ = d.κ := d.θ_fixes γ
  rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ← dualAction_apply, h]

theorem unitCharacter_coroot (i : d.H.I) :
    d.unitCharacter (d.H.datum.coroot i) = 1 := by
  change ((d.κ⁻¹ (Multiplicative.ofAdd (D.datum.coroot i.val)) : ℂˣ) : ℂ) = 1
  rw [MonoidHom.inv_apply, i.property, inv_one]
  rfl

theorem rootSet_weyl : leviWeyl D d.rootSet = leviWeyl d.H Set.univ := by
  unfold leviWeyl
  apply congrArg Subgroup.closure
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.val, i.property, rfl⟩

/-- The same character coordinates, taken modulo the endoscopic Weyl group on both sides. -/
def restriction : ParameterRestriction d.parameterAction d.endoscopicAction d.rootSet Set.univ where
  e := LinearEquiv.refl ℤ D.X
  root i := ⟨i.val, rfl⟩
  forward w hw := ⟨w, d.rootSet_weyl ▸ hw, fun _ => rfl⟩
  backward w hw := ⟨w, d.rootSet_weyl.symm ▸ hw, fun _ => rfl⟩
  action γ := by
    refine ⟨1, Subgroup.one_mem _, fun x => ?_⟩
    rw [d.endoscopic_weight]
    rfl

theorem weight_twist (γ : Γ) :
    (d.parameterAction γ).weightEquiv * (ambientAction ρG γ).weightEquiv⁻¹ ∈
      leviWeyl D Set.univ := by
  rw [leviWeyl_univ]
  refine ⟨(d.θ γ).left, ?_⟩
  change (d.θ γ).left.val.weightEquiv = (extendedAut D (d.θ γ)).weightEquiv *
    (ρG γ).val.weightEquiv⁻¹
  rw [extendedAut_apply, d.θ_right]
  change _ = RootPairing.Equiv.weightHom D.datum (_ * _) * _
  rw [map_mul]
  exact (mul_inv_cancel_right _ _).symm

variable [Finite Γ] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}

/-- Pass from the endoscopic orbit to the full ambient orbit of the same vector. -/
def ambientImage : RegularParameter π d.parameterAction d.rootSet →
    RegularParameter π (ambientAction ρG) Set.univ :=
  RegularParameter.project (Set.subset_univ _) (fun γ =>
    Set.image_univ_of_surjective ((ambientAction ρG γ).indexEquiv.surjective)) d.weight_twist

theorem ambientImage_projects : IsParameterProjection (d.ambientImage (π := π)) :=
  RegularParameter.isParameterProjection_project (Set.subset_univ _) (fun γ =>
    Set.image_univ_of_surjective ((ambientAction ρG γ).indexEquiv.surjective)) d.weight_twist

theorem eq_ambientImage {p : RegularParameter π d.parameterAction d.rootSet →
    RegularParameter π (ambientAction ρG) Set.univ} (hp : IsParameterProjection p) :
    p = d.ambientImage := by
  funext c
  obtain ⟨X, hX, _⟩ := c.property.1
  exact Subtype.ext ((hp c X hX).symm.trans (d.ambientImage_projects c X hX))

theorem integral_iff (c : RegularParameter π d.parameterAction d.rootSet) :
    (d.ambientImage c).Integral ↔ (d.restriction.map c).Integral := by
  obtain ⟨X, hX, _⟩ := c.property.1
  rw [d.restriction.integral_iff, (d.ambientImage c).integral_iff (d.ambientImage_projects c X hX),
    c.integral_iff hX]

/-- Exactly the target parameters admitting an ambient-regular representative occur. -/
theorem mem_range_restriction_iff (b : RegularParameter π d.endoscopicAction Set.univ) :
    b ∈ Set.range (d.restriction.map (π := π)) ↔
    ∃ X : ToralPoint D (SeparableClosure F), toralOrbit (D := d.H) Set.univ X = b.val ∧
      ToralRegular X := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨X, hX, hreg⟩ := c.property.1
    exact ⟨X, d.restriction.map_rep hX, hreg⟩
  · rintro ⟨X, hX, hreg⟩
    have fixed : ∀ τ : Gal(SeparableClosure F/F), (toralOrbit d.rootSet X).IsFixedBy
        (d.parameterAction (π.proj τ)).weightEquiv (galoisValues τ) := by
      intro τ Y hY
      have hy : toralOrbit (D := d.H) Set.univ Y = b.val :=
        (d.restriction.orbit_eq_iff.mpr hY).trans hX
      have hz := b.property.2 τ Y hy
      rw [d.endoscopic_weight] at hz
      exact d.restriction.orbit_eq_iff.mp (hz.trans hX.symm)
    let c : RegularParameter π d.parameterAction d.rootSet :=
      ⟨toralOrbit d.rootSet X, ⟨X, rfl, hreg⟩, fixed⟩
    exact ⟨c, Subtype.ext ((d.restriction.map_rep (b := c) (X := X) rfl).symm.trans hX)⟩

end Langlands.Ngo.PointedDatum
