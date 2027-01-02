import Langlands.Endoscopy.MW.NormGalois
import Langlands.Endoscopy.MW.NormCentreProof
import Langlands.Endoscopy.MW.SpaceNormProof
import Langlands.Endoscopy.MW.EndoscopicFixedProof

/-! # Equivariance on the contracted product by correcting the torus square -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace SpaceNorm

private theorem fix_all {X : Type*} [Group X] {θ P : MulAut X} (e f : Fibre θ P)
    (w : X) (hw : w⁻¹ * e.val * θ w = e.val) : w⁻¹ * f.val * θ w = f.val := by
  have h : P w = w := by
    apply mul_right_cancel (b := e.val)
    rw [← e.property]
    calc
      _ = w * (w⁻¹ * e.val * θ w) := by group
      _ = _ := by rw [hw]
  rw [mul_assoc, f.property, h, inv_mul_cancel_left]

private theorem source_calc {X : Type*} [Group X] (θ : MulAut X) (v w t e f : X)
    (hf : f = v * e * (θ v)⁻¹) (hw : w⁻¹ * f * θ w = f) :
    (w * v)⁻¹ * (t * f) * θ (w * v) = (w * v)⁻¹ * t * (w * v) * e := by
  have hw' : f * θ w = w * f := by
    calc
      _ = w * (w⁻¹ * f * θ w) := by group
      _ = _ := by rw [hw]
  rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc f, hw', hf]
  group

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F k H ≅ baseChanged F k H}
  (N : NormChart ((baseChange (baseMap F k)).mapIso α) β) (S : EndoscopicSpace N.P α H)
  {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}

local notation "αk" => Functor.mapIso (baseChange (baseMap F k)) α
local notation "ρ" => rationalConjugate F k G
local notation "τ" => rationalConjugate F k H

theorem carries {σ : k ≃ₐ[F] k} (D : GaloisSquare N σ) :
    NormCentre.CarriesTori N (ρ σ) (τ σ) := by
  obtain ⟨v, w, y, -, -, d⟩ := D
  exact ⟨w * v, y, d⟩

omit [IsAffineHom G.X.hom] in
private theorem source_conj (σ : k ≃ₐ[F] k) (x a : SpaceGroup k G) :
    ρ σ ((rationalTwist αk).conj x a) = (rationalTwist αk).conj (ρ σ x) (ρ σ a) := by
  change ρ σ (x⁻¹ * a * rationalPoints.mapEquiv αk x) = _
  rw [map_mul, map_mul, map_inv, conjugate_twist]
  rfl

private theorem target_conj (hS : S.IsInduced ξ) (σ : k ≃ₐ[F] k) (x : SpaceGroup k H)
    (b : S.Points) : S.descent σ (S.space.conj x b) = S.space.conj (τ σ x) (S.descent σ b) := by
  have he := hS.2.2.2.2.2.2.1
  rw [TwistedSpace.conj, TwistedSpace.conj, (he σ _ _).2, (he σ _ _).1, map_inv]

private theorem target_pair (hS : S.IsInduced ξ) (x a : SpaceGroup k H)
    (e : GeometricCentre N.P α) : S.space.conj x (S.pair a e) = S.pair (x⁻¹ * a * x) e := by
  have hm := hS.2.2.2.1
  exact (congrArg (fun b => S.space.right b x) (hm x⁻¹ a e).1).trans (hm x _ e).2

variable [IsAlgClosed k] [LocallyOfFiniteType G.X.hom]

private theorem send (hS : S.IsInduced ξ) (σ : k ≃ₐ[F] k) (D : GaloisSquare N σ)
    {a : SpaceGroup k G} {b : S.Points} (ha : a ∈ image N S b) :
    ρ σ a ∈ image N S (S.descent σ b) := by
  obtain ⟨v, w, y, hv, hw, d⟩ := D
  obtain ⟨e, t, x, u, rfl, rfl⟩ := ha
  obtain ⟨s, hs, ht⟩ := d t
  obtain ⟨f, hf, hc⟩ := hS.2.2.1 σ v hv e
  let e₀ : Origins N.P αk := ⟨N.e, (fibre_iff N.P αk N.e).mpr ⟨N.a, N.pinned⟩⟩
  have hm := source_calc (rationalPoints.mapEquiv αk) v w (N.sourceT s) (ρ σ e.val)
    f.val hf (fix_all e₀ f w hw)
  refine ⟨f, s, (w * v) * ρ σ x, y * τ σ u, ?_, ?_⟩
  · rw [TwistedSpace.conj_mul, source_conj, map_mul, hs]
    exact congrArg ((rationalTwist αk).conj (ρ σ x)) hm
  · rw [TwistedSpace.conj_mul, target_pair N S hS, target_conj N S hS,
      hS.2.2.2.2.2.1, ht, hc]

theorem equivariant (hS : S.IsInduced ξ) (D : ∀ σ, GaloisSquare N σ) : Equivariant N S := by
  intro σ b
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact send N S hS σ (D σ) hp
  · intro ha
    refine ⟨ρ σ⁻¹ a, ?_, ?_⟩
    · have h := send N S hS σ⁻¹ (D σ⁻¹) ha
      rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h
    · rw [← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]

end SpaceNorm

theorem normGalois : NormGaloisStatement.{u} := by
  intro F k _ _ _ _ _ G H _ _ _ α β N D
  refine ⟨fun S _ hS => SpaceNorm.equivariant N S hS D, ?_⟩
  intro hr
  obtain ⟨ξ, ⟨hc, -, -, -, S, hS⟩, -⟩ := (normCentre α β N).2 hr
    (fun σ => SpaceNorm.carries N (D σ))
  obtain ⟨hi, φ, ⟨hφ, hW⟩, -⟩ := spaceNorm α β N S hc hS
  exact ⟨ξ, S, φ, hc, hS, hi, hφ, hW, SpaceNorm.equivariant N S hS D,
    fun [_] => endoscopicFixed S hS⟩

end Langlands.Endoscopy.MW
