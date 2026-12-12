import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Exactness of generalized central eigenspace projection -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V W X : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

variable {dV : L →ₗ⁅ℂ⁆ Module.End ℂ V} {dW : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  {dX : L →ₗ⁅ℂ⁆ Module.End ℂ X}

private abbrev otherGeneralizedEigenspaces (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z → ℂ) :
    Submodule ℂ V :=
  ⨆ ψ, ⨆ (_ : ψ ≠ χ), generalizedEigenspace d ψ

private theorem isCompl_generalizedEigenspace_other (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v)) :
    IsCompl (generalizedEigenspace dV χ) (otherGeneralizedEigenspaces dV χ) := by
  obtain ⟨hindep, hsum⟩ := generalizedEigenspace_isInternal dV hV
  refine ⟨iSupIndep_def.mp hindep χ, codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← hsum]
  refine iSup_le fun ψ => ?_
  by_cases hψ : ψ = χ
  · subst ψ
    exact le_sup_left
  · exact (le_iSup_of_le ψ (le_iSup (fun _ : ψ ≠ χ => generalizedEigenspace dV ψ) hψ) :
      generalizedEigenspace dV ψ ≤ otherGeneralizedEigenspaces dV χ).trans le_sup_right

/-- Projection onto one joint generalized central eigenspace along the sum of all the others. -/
def generalizedEigenspaceProjection (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v)) :
    V →ₗ[ℂ] generalizedEigenspace dV χ :=
  (generalizedEigenspace dV χ).projectionOnto (otherGeneralizedEigenspaces dV χ)
    (isCompl_generalizedEigenspace_other χ hV)

@[simp] theorem generalizedEigenspaceProjection_subtype (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v))
    (v : generalizedEigenspace dV χ) :
    generalizedEigenspaceProjection χ hV (v : V) = v :=
  Submodule.projectionOnto_apply_left _ v

/-- Intertwining the actions of the center carries each joint generalized eigenspace into
the eigenspace with the same character. -/
theorem mapsTo_generalizedEigenspace_of_center_intertwines (χ : Z → ℂ) (f : V →ₗ[ℂ] W)
    (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v)) :
    Set.MapsTo f (generalizedEigenspace dV χ) (generalizedEigenspace dW χ) := by
  intro v hv
  change v ∈ generalizedEigenspace dV χ at hv
  change f v ∈ generalizedEigenspace dW χ
  rw [mem_generalizedEigenspace] at hv ⊢
  intro z
  let T := UniversalEnvelopingAlgebra.lift ℂ dV (z : U) - χ z • 1
  let S := UniversalEnvelopingAlgebra.lift ℂ dW (z : U) - χ z • 1
  have h (x : V) : f (T x) = S (f x) := by
    simp only [T, S, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, hf]
  have hp (n : ℕ) : f ((T ^ n) v) = (S ^ n) (f v) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, h, ih]
  obtain ⟨n, hn⟩ := hv z
  use n
  change (S ^ n) (f v) = 0
  rw [← hp, show (T ^ n) v = 0 from hn, map_zero]

/-- The projection onto a central generalized eigenspace is natural for linear maps
intertwining the central actions. -/
theorem generalizedEigenspaceProjection_apply_map (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v))
    (hW : ∀ w, FiniteDimensional ℂ (envelopingCenterOrbitSpan dW w))
    (f : V →ₗ[ℂ] W) (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v)) (v : V) :
    (generalizedEigenspaceProjection χ hW (f v) : W) =
      f (generalizedEigenspaceProjection χ hV v : V) := by
  let p := generalizedEigenspaceProjection χ hV
  let q := generalizedEigenspaceProjection χ hW
  have hrest : otherGeneralizedEigenspaces dV χ ≤ (otherGeneralizedEigenspaces dW χ).comap f :=
    iSup_le fun ψ => iSup_le fun hψ v hv =>
      (le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl) : generalizedEigenspace dW ψ ≤
        otherGeneralizedEigenspaces dW χ)
        (mapsTo_generalizedEigenspace_of_center_intertwines ψ f hf hv)
  have hdiff : v - (p v : V) ∈ otherGeneralizedEigenspaces dV χ :=
    (generalizedEigenspace dV χ).sub_projection_mem (isCompl_generalizedEigenspace_other χ hV) v
  have hzero : q (f (v - (p v : V))) = 0 :=
    Submodule.projectionOnto_apply_of_mem_right (isCompl_generalizedEigenspace_other χ hW)
      (hrest hdiff)
  have hm := mapsTo_generalizedEigenspace_of_center_intertwines χ f hf (p v).property
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  change (q (f v) : W) = f (p v : V)
  rw [hzero]
  exact congrArg Subtype.val
    (generalizedEigenspaceProjection_subtype χ hW ⟨f (p v : V), hm⟩)

/-- The linear map induced on a joint generalized central eigenspace by an intertwiner. -/
def generalizedEigenspaceMap (χ : Z → ℂ) (f : V →ₗ[ℂ] W)
    (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v)) :
    generalizedEigenspace dV χ →ₗ[ℂ] generalizedEigenspace dW χ :=
  (f.domRestrict (generalizedEigenspace dV χ)).codRestrict (generalizedEigenspace dW χ)
    fun v => mapsTo_generalizedEigenspace_of_center_intertwines χ f hf v.property

@[simp] theorem generalizedEigenspaceMap_coe (χ : Z → ℂ) (f : V →ₗ[ℂ] W)
    (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v)) (v : generalizedEigenspace dV χ) :
    (generalizedEigenspaceMap χ f hf v : W) = f v :=
  rfl

theorem generalizedEigenspaceMap_surjective (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v))
    (hW : ∀ w, FiniteDimensional ℂ (envelopingCenterOrbitSpan dW w))
    (f : V →ₗ[ℂ] W) (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v)) (hsurj : Function.Surjective f) :
    Function.Surjective (generalizedEigenspaceMap χ f hf) := by
  intro w
  obtain ⟨v, hv⟩ := hsurj (w : W)
  refine ⟨generalizedEigenspaceProjection χ hV v, Subtype.ext ?_⟩
  rw [generalizedEigenspaceMap_coe, ← generalizedEigenspaceProjection_apply_map χ hV hW f hf,
    hv, generalizedEigenspaceProjection_subtype]

/-- Taking a fixed joint generalized central eigenspace preserves exactness. -/
theorem generalizedEigenspaceMap_exact (χ : Z → ℂ)
    (hV : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan dV v))
    (hW : ∀ w, FiniteDimensional ℂ (envelopingCenterOrbitSpan dW w))
    (f : V →ₗ[ℂ] W) (hf : ∀ (z : Z) v, f (UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v) =
      UniversalEnvelopingAlgebra.lift ℂ dW (z : U) (f v))
    (g : W →ₗ[ℂ] X) (hg : ∀ (z : Z) w, g (UniversalEnvelopingAlgebra.lift ℂ dW (z : U) w) =
      UniversalEnvelopingAlgebra.lift ℂ dX (z : U) (g w)) (hex : Function.Exact f g) :
    Function.Exact (generalizedEigenspaceMap χ f hf) (generalizedEigenspaceMap χ g hg) := by
  intro w
  constructor
  · intro hw
    have hw' : g (w : W) = 0 := congrArg Subtype.val hw
    obtain ⟨v, hv⟩ := (hex (w : W)).mp hw'
    refine ⟨generalizedEigenspaceProjection χ hV v, Subtype.ext ?_⟩
    rw [generalizedEigenspaceMap_coe, ← generalizedEigenspaceProjection_apply_map χ hV hW f hf,
      hv, generalizedEigenspaceProjection_subtype]
  · rintro ⟨v, rfl⟩
    exact Subtype.ext ((hex (f (v : V))).mpr ⟨v, rfl⟩)

end Langlands.RealReductive
