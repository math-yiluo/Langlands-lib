import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionAverage
import Langlands.AbelianScheme.FullDegreeCentralizer
import Langlands.AbelianScheme.LocalIsogenyRationalInverse

/-! # Comparison of forms with prescribed CM adjoint -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable (P : Prerequisites.{u}) {M : Type*} [Field M] [NumberField M] [IsCMField M]
  {k : Type u} [Field k] {A D : AbelianScheme (Spec (.of k))} (W : DualWitness A)

/-- The rational inverse of a rational polarization, obtained by clearing denominators. -/
theorem exists_inverse_of_isRationalPolarization {μ : Hom0 A (W.dual P)}
    (hμ : W.IsRationalPolarization P μ) :
    ∃ ν : Hom0 (W.dual P) A, comp0 _ _ _ μ ν = id0 _ ∧ comp0 _ _ _ ν μ = id0 _ := by
  obtain ⟨d, f, hd, hf, he⟩ := hμ
  let t := (rationalization (Spec (.of k))).map f
  let : IsIso t := IsIsogeny.isIso_rationalization_of_localRing hf.1
  let g : Hom0 (W.dual P) A := inv t
  have h₁ : comp0 _ _ _ (homToHom0 f) g = id0 _ := IsIso.hom_inv_id t
  have h₂ : comp0 _ _ _ g (homToHom0 f) = id0 _ := IsIso.inv_hom_id t
  rw [he, map_smul, LinearMap.smul_apply] at h₁
  rw [he, map_smul] at h₂
  refine ⟨(d : ℚ) • g, ?_, ?_⟩
  · rw [map_smul, h₁]
  · rw [map_smul, LinearMap.smul_apply, h₂]

/-- The isomorphism in the rational category determined by a rational polarization. -/
def rationalPolarizationIso {μ : Hom0 A (W.dual P)} (hμ : W.IsRationalPolarization P μ) :
    Rationalization.of A ≅ Rationalization.of (W.dual P) where
  hom := μ
  inv := (W.exists_inverse_of_isRationalPolarization P hμ).choose
  hom_inv_id := (W.exists_inverse_of_isRationalPolarization P hμ).choose_spec.1
  inv_hom_id := (W.exists_inverse_of_isRationalPolarization P hμ).choose_spec.2

/-- Pulling a form back along an intertwiner preserves the given adjoint relation. -/
theorem rationalPullback_adjoint (Y : DualWitness D) (f : Hom0 A D)
    (lam : Hom0 D (Y.dual P)) (x y : End0 A) (a b : End0 D)
    (hx : comp0 _ _ _ x.asHom f = comp0 _ _ _ f a.asHom)
    (hy : comp0 _ _ _ y.asHom f = comp0 _ _ _ f b.asHom)
    (h : comp0 _ _ _ a.asHom lam = comp0 _ _ _ lam (Y.rationalMap P Y b.asHom)) :
    comp0 _ _ _ x.asHom (W.rationalPullback P Y f lam) =
      comp0 _ _ _ (W.rationalPullback P Y f lam) (W.rationalMap P W y.asHom) := by
  have ht := congrArg (W.rationalMap P Y) hy
  rw [rationalMap_comp P W W Y, rationalMap_comp P W Y Y] at ht
  unfold rationalPullback
  simp only [comp0_assoc]
  rw [← comp0_assoc, hx, comp0_assoc, ← comp0_assoc a.asHom, h, comp0_assoc, ht]

variable [IsAlgClosed k]

/-- Every dual-valued rational map with CM adjoint is the averaged polarization
precomposed with the action of a field element. -/
theorem exists_cmAverage_factor (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ρ : M →+* End0 A) {g : ℕ} (hA : A.HasRelativeDimension g)
    (hd : Module.finrank ℚ M = 2 * g) (B : CMTraceBasis M)
    {lam : Hom0 A (W.dual P)} (hlam : W.IsRationalPolarization P lam)
    (f : Hom0 A (W.dual P)) (hf : ∀ a, comp0 _ _ _ (ρ a).asHom f =
      comp0 _ _ _ f (W.rationalMap P W (ρ (IsCMField.complexConj M a)).asHom)) :
    ∃ c, f = comp0 _ _ _ (ρ c).asHom (W.cmAverage P ρ lam B) := by
  let μ := W.cmAverage P ρ lam B
  let i := W.rationalPolarizationIso P (W.cmAverage_isRationalPolarization P ρ hlam B)
  let ν : Hom0 (W.dual P) A := i.inv
  have h₁ : comp0 _ _ _ μ ν = id0 _ := i.hom_inv_id
  have h₂ : comp0 _ _ _ ν μ = id0 _ := i.inv_hom_id
  let z : End0 A := CategoryTheory.End.of (comp0 _ _ _ f ν)
  have he : comp0 _ _ _ z.asHom μ = f := by
    change comp0 _ _ _ (comp0 _ _ _ f ν) μ = f
    rw [comp0_assoc, show comp0 _ _ _ ν μ = id0 _ from h₂, comp0_id0]
  have hz (a) : Commute (ρ a) z := by
    apply CategoryTheory.End.ext
    change comp0 _ _ _ z.asHom (ρ a).asHom = comp0 _ _ _ (ρ a).asHom z.asHom
    have ht : comp0 _ _ _ (comp0 _ _ _ z.asHom (ρ a).asHom) μ =
        comp0 _ _ _ (comp0 _ _ _ (ρ a).asHom z.asHom) μ := by
      rw [comp0_assoc, comp0_assoc (ρ a).asHom, he, hf, W.cmAverage_adjoint P,
        ← comp0_assoc, he]
    have ht' := congrArg (fun r => comp0 _ _ _ r ν) ht
    dsimp only at ht'
    rwa [comp0_assoc, comp0_assoc (comp0 _ _ _ (ρ a).asHom z.asHom), h₁, comp0_id0,
      comp0_id0] at ht'
  obtain ⟨c, hc⟩ := fullDegreeCentralizer A ℓ ρ hA hd hℓ z hz
  exact ⟨c, hc.symm ▸ he.symm⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness
