import Langlands.Endoscopy.SimultaneousTransfer.EllipticDensity
import Langlands.HarmonicAnalysis.UnitConjugation.FourierDilationDensity
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.Galois.Local.AbsoluteDefinitions

noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u v w
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (V : Type v) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]
  (E : Type w) [AddCommGroup E] [Module ℂ E]

/-- Fourier data on a Lie algebra with a cuspidal subspace and a germ quotient.
Dilation invariance of the kernel is imposed on the germ map before Fourier transform. -/
structure LieFourier where
  ψ : UnitaryAdditiveCharacter F
  form : LinearMap.BilinForm F V
  symmetric : form.IsSymm
  nonsingular : form.Nondegenerate
  μ : AdditiveHaarMeasure V
  cusp : Submodule ℂ (SchwartzBruhat V)
  fourier : ∀ f ∈ cusp, pairingFourierSB ψ symmetric nonsingular μ f ∈ cusp
  dilate : ∀ s : Fˣ, ∀ f ∈ cusp, scalarDilation s f ∈ cusp
  J : cusp →ₗ[ℂ] E
  onto : Function.Surjective J
  kernel : ∀ s : Fˣ, ∀ f : cusp, J f = 0 → J ⟨scalarDilation s f.val, dilate s _ f.property⟩ = 0

namespace LieFourier
variable {F V E} (P : LieFourier F V E)

def hat : Module.End ℂ P.cusp :=
  (pairingFourierSB P.ψ P.symmetric P.nonsingular P.μ).restrict P.fourier

def transform : P.cusp →ₗ[ℂ] E := P.J.comp P.hat

def scale (s : Fˣ) : Module.End ℂ P.cusp :=
  (scalarDilation s).toLinearMap.restrict (P.dilate s)

theorem cancel (s : Fˣ) (f : P.cusp) : P.scale s⁻¹ (P.scale s f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.val (s⁻¹ • (s⁻¹)⁻¹ • x) = f.val x
  rw [inv_inv, inv_smul_smul]

theorem ker_le (s : Fˣ) : LinearMap.ker P.J ≤ LinearMap.ker (P.J.comp (P.scale s)) := by
  intro f hf
  exact P.kernel s f (LinearMap.mem_ker.mp hf)

private theorem factor (s : Fˣ) : ∃ D : Module.End ℂ E,
    ∀ f, D (P.J f) = P.J (P.scale s f) := by
  choose r hr using P.onto
  have eq (f g : P.cusp) (h : P.J f = P.J g) : P.J (P.scale s f) = P.J (P.scale s g) := by
    have h0 : f + (-1 : ℂ) • g ∈ P.J.ker := by
      rw [LinearMap.mem_ker, map_add, map_smul, neg_one_smul, h, add_neg_cancel]
    have hv : P.J (P.scale s (f + (-1 : ℂ) • g)) = 0 := P.ker_le s h0
    rw [map_add, map_smul, map_add, map_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hv
    exact hv
  refine ⟨{ toFun := fun x => P.J (P.scale s (r x))
            map_add' := ?_
            map_smul' := ?_ }, fun f => eq _ f (hr _)⟩
  · intro x y
    rw [← map_add, ← map_add]
    exact eq _ _ (by rw [hr, map_add, hr, hr])
  · intro c x
    change P.J (P.scale s (r (c • x))) = c • P.J (P.scale s (r x))
    rw [← map_smul, ← map_smul]
    exact eq _ _ (by rw [hr, map_smul, hr])

/-- Dilation on the quotient is induced by the actual scalar action on tests. -/
def onGerms (s : Fˣ) : Module.End ℂ E :=
  (P.factor s).choose

theorem onGerms_apply (s : Fˣ) (f : P.cusp) : P.onGerms s (P.J f) = P.J (P.scale s f) :=
  (P.factor s).choose_spec f

theorem injective (s : Fˣ) : Function.Injective (P.onGerms s) := by
  apply Function.LeftInverse.injective (g := P.onGerms s⁻¹)
  intro x
  obtain ⟨f, rfl⟩ := P.onto x
  rw [P.onGerms_apply, P.onGerms_apply, P.cancel]

theorem hat_surjective : Function.Surjective P.hat := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
  have : SecondCountableTopology V := secondCountableTopology_of_finiteDimensional F V
  have : CompactOpenExhaustion V := compactOpenExhaustion_of_finiteDimensional F V
  let e := isSelfDualBicharacter_pairingCharacter P.ψ P.symmetric P.nonsingular
  let c : ℂ := (bicharacterFourierConstant P.μ.measure (pairingCharacter P.ψ P.form) : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (bicharacterFourierConstant_pos P.μ.measure (pairingCharacter P.ψ P.form)).ne'
  have inv (f : P.cusp) : P.hat (P.hat f) = c • P.scale (-1 : Fˣ) f := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have h := bicharacterFourier_bicharacterFourier_eq e P.μ.measure f.val.property y
    change _ = c * f.val ((-1 : Fˣ)⁻¹ • y)
    rw [inv_neg_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
    exact h
  intro f
  refine ⟨c⁻¹ • P.hat (P.scale (-1 : Fˣ) f), ?_⟩
  have h := P.cancel (-1 : Fˣ) f
  rw [inv_neg_one] at h
  rw [map_smul, inv, h, inv_smul_smul₀ hc]

def modulus (_P : LieFourier F V E) (s : Fˣ) : ℂ := (↑(distribHaarChar F s ^ Module.finrank F V : ℝ≥0) : ℝ)

theorem modulus_ne (s : Fˣ) : P.modulus s ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr
    (pow_ne_zero _ distribHaarChar_pos.ne'))

theorem transform_scale (s : Fˣ) (f : P.cusp) : P.transform (P.scale s f) =
    P.modulus s • P.onGerms s⁻¹ (P.transform f) := by
  change P.J (P.hat (P.scale s f)) = P.modulus s • P.onGerms s⁻¹ (P.J (P.hat f))
  rw [P.onGerms_apply, ← map_smul]
  congr 1
  apply Subtype.ext
  change pairingFourierSB P.ψ P.symmetric P.nonsingular P.μ (scalarDilation s f.val) =
    P.modulus s • scalarDilation s⁻¹ (pairingFourierSB P.ψ P.symmetric P.nonsingular P.μ f.val)
  rw [pairingFourierSB_scalarDilation]
  exact (IsScalarTower.algebraMap_smul ℂ (distribHaarChar F s ^ Module.finrank F V : ℝ≥0)
    (scalarDilation s⁻¹ (pairingFourierSB P.ψ P.symmetric P.nonsingular P.μ f.val))).symm

/-- Every germ is attained by Fourier transformation of one cuspidal test
supported in the given elliptic set arbitrarily close to zero. -/
theorem approximate [ZeroDimensionalSpace V] [FiniteDimensional ℂ E]
    (A : EllipticDensity P.cusp P.transform) {U : Set V} (hU : U ∈ 𝓝 (0 : V))
    (x : E) : ∃ f ∈ A.regular U, P.transform f = x := by
  have : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
  have : SecondCountableTopology V := secondCountableTopology_of_finiteDimensional F V
  obtain ⟨s, hs⟩ : ∃ s : Fˣ, Tendsto (fun n : ℕ => (↑(s ^ n) : F)) atTop (𝓝 0) := by
    let := LocalGalois.localNormedField F
    obtain ⟨t, h₀, h₁⟩ := NormedField.exists_norm_lt_one F
    refine ⟨Units.mk0 t (norm_pos_iff.mp h₀), ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₁
  obtain ⟨b, rfl⟩ := P.onto x
  obtain ⟨f, rfl⟩ := P.hat_surjective b
  refine A.approximate s hs (P.modulus s • P.onGerms s⁻¹) ?_ ?_ hU f
  · intro a b he
    exact P.injective s⁻¹ (smul_right_injective E (P.modulus_ne s) he)
  · intro g
    exact ⟨P.scale s g, rfl, P.transform_scale s g⟩

end LieFourier
end Langlands.Endoscopy.SimultaneousTransfer
