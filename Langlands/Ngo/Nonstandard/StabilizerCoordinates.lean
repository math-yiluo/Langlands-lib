import Langlands.Ngo.Nonstandard.StableMass
import Langlands.Endoscopy.StableOrbit.NormalizedFamily
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Centralizer coordinates for the local mass formula -/

noncomputable section
namespace Langlands.Ngo.Nonstandard

open MulAction Counting TwistedCoset Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open QuotientIntegration

variable {Γ B X G Y R : Type*} [Group Γ] [Group B] [MulDistribMulAction Γ B]
  [MulAction Γ X] [MulAction B X] (x : fixedPoints Γ X)
  [Group G] {Q : Subgroup G} [MulAction G Y] (y : Y)
  [TopologicalSpace (fixedGroup Γ B)] [TopologicalSpace Q]
  (E : fixedGroup Γ B ≃ₜ* Q)
  (hE : ∀ d : fixedGroup Γ B, d • x.val = x.val ↔ E d • y = y)
  [Group R] [TopologicalSpace R] (e₀ : R ≃ₜ* stabilizer (fixedGroup Γ B) x.val)

/-- Transport a rational centralizer to the stabilizer in the second rational group. -/
def stabilizerCoordinates : R ≃ₜ* stabilizer Q y :=
  e₀.trans (subgroupContinuousMulEquiv E _ _ (fun d => (hE d).symm))

theorem stabilizerCoordinates_val (a : R) :
    (stabilizerCoordinates x y E hE e₀ a).val = E (e₀ a).val := rfl

variable (κ : stabilizer Q y →* isotropy B x)
  (hκ : ∀ a, (κ a).val = (E.symm a.val).val)

include hκ in
/-- The map to geometric isotropy in inertia coordinates agrees with rational inclusion. -/
theorem stabilizerCoordinates_comp :
    κ.comp (stabilizerCoordinates x y E hE e₀).toMonoidHom =
      (toIsotropy B x).comp e₀.toMonoidHom := by
  ext a
  exact (hκ _).trans (congrArg Subtype.val (E.symm_apply_apply (e₀ a).val))

include hκ in
/-- Apply the conjugation conclusion of inertia transport using a given centralizer map. -/
theorem stabilizerCoordinates_conj (ι : R →* isotropy B x)
    (hι : ι = (toIsotropy B x).comp e₀.toMonoidHom) (f : fixedPoints Γ X → Y)
    (ht : ∀ (b : Transporter B x) (g : G), g • y = f ⟨b.val • x.val, b.property⟩ →
      ∀ (a : stabilizer Q y) (d : fixedGroup Γ B),
        d.val = b.val * (κ a).val * b.val⁻¹ → (E d).val = g * a.val.val * g⁻¹)
    (b : Transporter B x) (g : G) (hg : g • y = f ⟨b.val • x.val, b.property⟩)
    (a : R) (d : fixedGroup Γ B) (hd : d.val = b.val * (ι a).val * b.val⁻¹) :
    (E d).val = g * (stabilizerCoordinates x y E hE e₀ a).val.val * g⁻¹ := by
  rw [hι, ← stabilizerCoordinates_comp x y E hE e₀ κ hκ] at hd
  exact ht b g hg _ d hd

section Kernel

variable {T P : Type*} [Group T] [TopologicalSpace T] [Group P]

/-- An integral membership test on the centralizer supplies openness and compactness
of the rational kernel and identifies its pullback, including the open subgroup structure. -/
theorem kernelAt_of_mem (e : R ≃ₜ* T) (φ : T →* P) (U : OpenSubgroup R)
    (hc : IsCompact (U : Set R)) (hU : ∀ a, a ∈ U ↔ φ (e a) = 1) :
    ∃ ho : IsOpen (φ.ker : Set T), IsCompact (φ.ker : Set T) ∧ kernelAt e φ.ker ho = U := by
  have he : e ⁻¹' (φ.ker : Set T) = (U : Set R) := Set.ext fun a => (hU a).symm
  have ho := e.toHomeomorph.isOpen_preimage.mp (he.symm ▸ U.isOpen)
  refine ⟨ho, e.toHomeomorph.isCompact_preimage.mp ?_, ?_⟩
  · exact he.symm ▸ hc
  · exact SetLike.coe_injective he

end Kernel

end Langlands.Ngo.Nonstandard
