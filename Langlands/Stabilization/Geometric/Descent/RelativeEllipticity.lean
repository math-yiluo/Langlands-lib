import Langlands.Stabilization.Geometric.Descent.TwistProjection
import Langlands.Stabilization.Elliptic.TorusVariationProof

/-! # Ellipticity of the relative character module -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.Endoscopy.LocalDuality
open Multiplicative Representation
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter.Relative

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular

/-- Vanishing of invariant forms for a finite-image action is equivalent to
all invariant vectors being torsion, even when the module itself has torsion. -/
theorem forms_iff_torsion {H X : Type} [Group H] [AddCommGroup X] [Module.Finite ℤ X]
    (ρ : Representation ℤ H X) [Finite (H ⧸ ρ.ker)] :
    (∀ l : X →ₗ[ℤ] ℤ, (∀ g x, l (ρ g x) = l x) → l = 0) ↔
      ∀ x : X, (∀ g, ρ g x = x) → x ∈ Submodule.torsion ℤ X := by
  let := Fintype.ofFinite (H ⧸ ρ.ker)
  let τ : Representation ℤ (H ⧸ ρ.ker) X := QuotientGroup.lift ρ.ker ρ (le_refl _)
  have hcard : (Fintype.card (H ⧸ ρ.ker) : ℤ) ≠ 0 := by positivity
  constructor
  · intro h x hx
    let T := Submodule.torsion ℤ X
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
    intro φ
    let l := φ.comp T.mkQ
    have hl : l.comp τ.norm = 0 := h _ fun g y =>
      congrArg l (τ.norm_self_apply (QuotientGroup.mk g) y)
    have he : l (τ.norm x) = 0 := LinearMap.congr_fun hl x
    have hx' (q : H ⧸ ρ.ker) : τ q x = x := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hx g
    simp only [Representation.norm, LinearMap.sum_apply, hx', Finset.sum_const,
      Finset.card_univ, ← natCast_zsmul, map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hcard
  · intro h l hl
    apply LinearMap.ext
    intro x
    obtain ⟨n, hn⟩ := h (τ.norm x) fun g => τ.self_norm_apply (QuotientGroup.mk g) x
    have he : n.val • l (τ.norm x) = 0 := by
      rw [← map_smul, show n.val • τ.norm x = 0 from hn, map_zero]
    have hz := (smul_eq_zero.mp he).resolve_left (nonZeroDivisors.coe_ne_zero n)
    have hl' (q : H ⧸ ρ.ker) : l (τ q x) = l x := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hl g x
    simp only [Representation.norm, LinearMap.sum_apply, map_sum, hl', Finset.sum_const,
      Finset.card_univ, ← natCast_zsmul] at hz
    exact (smul_eq_zero.mp hz).resolve_left hcard

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "p" => fundamentalGroupMap F K I G hI hG i
local notation "R" => Subrepresentation.toSubmodule (relativeCharacters hI hG i)
local notation "ρ" => relativeAction hI hG i

theorem relative_open : IsOpen ((ρ).ker : Set Γ) := by
  refine Subgroup.isOpen_mono (H₁ := (centreAction hI).ker) ?_
    (Elliptic.centreAction_open (chosenChoice F I hI))
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (MonoidHom.mem_ker.mp hg) x.val

/-- The singular ellipticity test is equivalent to the torsion condition in
`Parameter.tamagawa_order`. -/
theorem elliptic_iff : Singular.IsElliptic hI hG i ↔ ∀ x, p x = 0 →
    (∀ g, centreAction hI g x = x) → x ∈ Submodule.torsion ℤ _ := by
  have : Module.Finite ℤ (fundamentalGroup F I K hI) := (chosenChoice F I hI).atChoice_finite K
  have : Module.Finite ℤ R := Module.Finite.of_injective (R).subtype (R).subtype_injective
  have : Finite (Γ ⧸ (ρ).ker) := (ρ).ker.quotient_finite_of_isOpen (relative_open hI hG i)
  rw [Singular.IsElliptic, forms_iff_torsion]
  constructor
  · intro h x hx hf
    obtain ⟨n, hn⟩ := h (⟨x, hx⟩ : R) fun g => Subtype.ext (hf g)
    exact ⟨n, congrArg Subtype.val hn⟩
  · intro h x hx
    obtain ⟨n, hn⟩ := h x.val x.property fun g => congrArg Subtype.val (hx g)
    exact ⟨n, Subtype.ext hn⟩

/-- Every fixed relative character forms its own connected component. -/
theorem fixed_components (he : Singular.IsElliptic hI hG i) :
    Finite (fixedDual ρ) ∧ Function.Bijective (component ρ) := by
  have : Module.Finite ℤ (fundamentalGroup F I K hI) := (chosenChoice F I hI).atChoice_finite K
  have : Module.Finite ℤ R := Module.Finite.of_injective (R).subtype (R).subtype_injective
  have : Finite (Components ρ) := (componentDuality ρ).2.1
  have hinj : Function.Injective (component ρ) := by
    apply (injective_iff_map_eq_one _).mpr
    intro κ hκ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact (Elliptic.TorusVariationProof.component_eq_one_iff ρ κ).mp hκ x.toAdd
      fun l hl => LinearMap.congr_fun (he l hl) _
  exact ⟨Finite.of_injective _ hinj, hinj, QuotientGroup.mk'_surjective _⟩

/-- Identify the fixed relative characters with their group of components. -/
def componentEquiv (he : Singular.IsElliptic hI hG i) : fixedDual ρ ≃* Components ρ :=
  MulEquiv.ofBijective (component ρ) (fixed_components hI hG i he).2

@[simp] theorem componentEquiv_apply (he : Singular.IsElliptic hI hG i) (κ : fixedDual ρ) :
    componentEquiv hI hG i he κ = component ρ κ := rfl

variable {i} {x : rationalPoints G}

/-- The elliptic torus presentation implies singular ellipticity of the full centralizer. -/
theorem of_presentation (hi : (G.pointCentralizer x).IsRepresentedBy i)
    (E : EllipticPresentation x) : Singular.IsElliptic hI hG i := by
  let := hG.isAffineHom
  exact (elliptic_iff hI hG i).mpr (E.fixed_torsion hi hI hG)

end Langlands.Stabilization.Geometric.Descent.Parameter.Relative
