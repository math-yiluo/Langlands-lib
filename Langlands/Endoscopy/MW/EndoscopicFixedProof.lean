import Langlands.Endoscopy.MW.EndoscopicFixed
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension

/-! # Galois descent of left and right orbit maps -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison GaloisPoint
universe u

namespace EndoscopicSpace
variable {F k : Type u} [Field F] [Field k] [Algebra F k] [IsGalois F k]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

theorem unique_extend (g : SpaceGroup k H) (h : ∀ σ, rationalConjugate F k H σ g = g) :
    ∃! x, rationalExtend F k H x = g := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hm : baseChangeCoeffEquiv F k H g ∈ fixedSubgroup F k H := by
    intro σ
    rw [← baseChangeCoeffEquiv_rationalConjugate, h]
  obtain ⟨x, hx⟩ := (mem_range_extend_iff_algebraic F k H _).mpr hm
  refine ⟨(rationalCoeffEquiv F H).symm x, ?_, ?_⟩
  · apply (baseChangeCoeffEquiv F k H).injective
    rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, hx]
  · intro y hy
    apply (rationalCoeffEquiv F H).injective
    rw [MulEquiv.apply_symm_apply]
    apply extend_injective F k H
    rw [← baseChangeCoeffEquiv_rationalExtend, hy, hx]

section Orbits
variable {X : Type u} (D : (k ≃ₐ[F] k) →* Equiv.Perm X)
private abbrev fixedPoints := {x : X // ∀ σ, D σ x = x}
local notation "fixD" => fixedPoints D
local notation "ι" => rationalExtend F k H
local notation "ρ" => rationalConjugate F k H

private theorem fixed_orbit (f : SpaceGroup k H → X) (hf : Function.Bijective f)
    (he : ∀ σ g, D σ (f g) = f (ρ σ g))
    (u : rationalPoints H → fixD) (hu : ∀ h, (u h).val = f (ι h)) :
    Function.Bijective u := by
  constructor
  · intro a b hab
    have h : ι a = ι b := hf.1 (by rw [← hu, ← hu, hab])
    exact (unique_extend (ι b) (fun σ => rationalConjugate_rationalExtend F k H σ b)).unique h rfl
  · intro y
    obtain ⟨g, hg⟩ := hf.2 y.val
    have hfixed (σ : k ≃ₐ[F] k) : ρ σ g = g := by
      apply hf.1
      rw [← he, hg, y.property]
    obtain ⟨h, hh, _⟩ := unique_extend g hfixed
    exact ⟨h, Subtype.ext ((hu h).trans ((congrArg f hh).trans hg))⟩

variable (B : TwistedSpace (SpaceGroup k H) X)

private def onFixed (hne : Nonempty fixD)
    (he : ∀ σ g x, D σ (B.left g x) = B.left (ρ σ g) (D σ x) ∧
      D σ (B.right x g) = B.right (D σ x) (ρ σ g)) :
    TwistedSpace (rationalPoints H) fixD where
  nonempty := hne
  left h x := ⟨B.left (ι h) x.val, fun σ => by
    rw [(he σ _ _).1, rationalConjugate_rationalExtend, x.property]⟩
  right x h := ⟨B.right x.val (ι h), fun σ => by
    rw [(he σ _ _).2, rationalConjugate_rationalExtend, x.property]⟩
  one_left x := Subtype.ext (by dsimp; rw [map_one, B.one_left])
  right_one x := Subtype.ext (by dsimp; rw [map_one, B.right_one])
  mul_left a b x := Subtype.ext (by dsimp; rw [map_mul, B.mul_left])
  right_mul x a b := Subtype.ext (by dsimp; rw [map_mul, B.right_mul])
  commute a x b := Subtype.ext (B.commute _ _ _)
  left_bijective x := fixed_orbit D _ (B.left_bijective x.val)
    (fun σ g => by rw [(he σ g _).1, x.property]) _ (fun _ => rfl)
  right_bijective x := fixed_orbit D _ (B.right_bijective x.val)
    (fun σ g => by rw [(he σ g _).2, x.property]) _ (fun _ => rfl)

end Orbits

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} {α : G ≅ G}
  {S : EndoscopicSpace p α H}

omit [IsAffineHom H.X.hom] [IsGalois F k] in
private theorem restricts_of_actions (T : TwistedSpace (rationalPoints H) S.Fixed)
    (hl : ∀ h x, (T.left h x).val = S.space.left (rationalExtend F k H h) x.val)
    (hr : ∀ x h, (T.right x h).val = S.space.right x.val (rationalExtend F k H h)) :
    S.Restricts T := by
  intro x h
  refine ⟨hl h x, hr x h, ?_, ?_⟩
  · apply (S.space.left_bijective x.val).1
    change S.space.left _ x.val = S.space.left _ x.val
    rw [← hl, ← T.right_eq_left_ad, hr, ← S.space.right_eq_left_ad]
  · rw [TwistedSpace.conj, hr, hl, map_inv]
    rfl

theorem restricts {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}
    (hs : S.IsInduced ξ) (hne : Nonempty S.Fixed) : ∃ T, S.Restricts T := by
  let T := onFixed S.descent S.space hne hs.2.2.2.2.2.2.1
  exact ⟨T, restricts_of_actions T (fun _ _ => rfl) (fun _ _ => rfl)⟩

end EndoscopicSpace

theorem endoscopicFixed : EndoscopicFixedStatement.{u} := by
  intro F k _ _ _ _ G _ p α H _ S ξ hs
  exact ⟨EndoscopicSpace.restricts hs, fun ⟨T, _⟩ => T.nonempty⟩

end Langlands.Endoscopy.MW
