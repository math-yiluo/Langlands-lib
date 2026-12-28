import Langlands.Stabilization.Geometric.Descent.RescaleProjection
import Langlands.Stabilization.Geometric.Descent.SL2Pair.QuasiSplitDescent
import Langlands.Stabilization.Geometric.Descent.SL2Pair.DiscriminantProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.OrbitalAdmissibility

/-! # Choosing the singular orbital vector at the quarter turn and shear -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

attribute [local instance] GeometricTests.partTopology

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}

local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "J₀" => modelSlice hc h hr S hj
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "I₀" => RationalFibre (q₀) (D.semisimple (γ₀))
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D

private theorem gammaOrbit_singular (F : Type) [Field F] [NumberField F]
    (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})
    (S : Finset (Place F)) (hj : JordanStatement.{0})
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (δ : (TrivialQuotient.globalCharacter (globalGroup F h hr)).RegularStableClass S) :
    (gammaOrbit F h hr S hj harch).orbitalClass ∉ δ.orbits := by
  intro he
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  let v : S := ⟨_, harch w⟩
  have hs := (δ.regular _ he _ (gammaOrbit F h hr S hj harch).mem_orbitalClass v).1.1
  change (component (AtPlace F v.val)).Semisimple
    ((componentLocalization F (AtPlace F v.val)).onPoints (gamma F)) at hs
  rw [localization_onPoints, changeSection_gamma] at hs
  exact gamma_not_semisimple _ hj hs

theorem quarterTurn_singular (δ :
    (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)).RegularStableClass S) :
    (p₀).orbitalClass ∉ δ.orbits :=
  gammaOrbit_singular ℚ h hr S hj (fun w => hS (infinite_mem_essentialPlaces ℚ w)) δ

/-- Rescale only the vector of the quarter turn with the upper shear. -/
def shearScale (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (z : ℂˣ) (g : D.Γ) : ℂˣ :=
  if g = D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass then z else 1

local notation "σ₀" => shearScale hj hS D

theorem shearScale_regular (z : ℂˣ) : D.FixesRegular ((σ₀) z) := by
  intro δ c hc
  unfold shearScale
  apply ite_eq_right
  intro he
  have hce : c = (p₀).orbitalClass := D.orbital.injective he
  subst c
  exact quarterTurn_singular (hj := hj) (hS := hS) δ hc

theorem shearScale_vector (z : ℂˣ) :
    (D.rescale ((σ₀) z)).invariant (γ₀) = (z : ℂ) • D.invariant (γ₀) := by
  rw [D.rescale_invariant, shearScale, ite_eq_left rfl]

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}

/-- The factor is already determined by local matching, before any coefficients are used. -/
theorem OrbitalRatios.shearScale_eq (m : OrbitalRatios hc h hr S hj hS D E)
    {z : ℂˣ} (hm : m.Normalized R.ambient R.descendant z) :
    (D.rescale ((σ₀) (m.a / (z * m.b)))).invariant (γ₀) = R.ordinary (l₀) := by
  rw [shearScale_vector]
  apply LinearMap.ext
  intro φ
  obtain ⟨ψ, ht⟩ := R.exists_test φ
  have hv := hm φ ψ (((J₀).germ_eq_iff_integral .ordinary R.ambient R.descendant φ ψ).mp ht)
  rw [m.ambient_value, m.descendant_value, ← mul_assoc, ← Units.val_mul] at hv
  rw [LinearMap.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (OrbitalRatios.ordinary_eval (hS := hS) R ht).symm
  apply mul_left_cancel₀ (z * m.b).ne_zero
  rw [← mul_assoc, ← Units.val_mul, mul_div_cancel]
  exact hv

namespace RawQuarterTurn

variable {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (ho : RawQuarterTurn hS R f a)
    (hp : f.Projection (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a)

include ho in
theorem rescale (z : ℂˣ) :
    RawQuarterTurn hS (R.rescale (shearScale_regular (hS := hS) (hj := hj) z)) f a := by
  obtain ⟨y, m, n, b, d, u, hy, he, hmeet, hm, hn, hmatch, hraw⟩ := ho
  exact ⟨y, m, n, b * (((σ₀) z) (γ₀))⁻¹, d, u, hy, he, hmeet,
    D.rescale_ratio _ hm, hn, (R.rescale_measure _ m n u).mpr hmatch, hraw⟩

include ho hp hu

theorem shearScale_iff (z : ℂˣ) : ShearNormalization hj hS (D.rescale ((σ₀) z)) E ↔
    (z : ℂ) • D.invariant (γ₀) = R.ordinary (l₀) := by
  have hp' := (RawInvariant.rescale_projection (q := q₀) (C := C) (e := γ₀)
    (a := f) (K := fun _ => splitLevels ℚ) ((σ₀) z)).mpr hp
  rw [(ho.rescale z).shearNormalization_iff hp' hu]
  have he : (R.rescale (shearScale_regular (hS := hS) (hj := hj) z)).ordinary (l₀) =
      R.ordinary (l₀) := R.rescale_transport _ _
  erw [he, shearScale_vector]

theorem unique_shearScale :
    ∃! z : ℂˣ, ShearNormalization hj hS (D.rescale ((σ₀) z)) E := by
  obtain ⟨u, hf, _, _⟩ := ho.scale hp hu
  have hs : (↑u⁻¹ : ℂ) • D.invariant (γ₀) = R.ordinary (l₀) := by
    rw [hf, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨u⁻¹, (ho.shearScale_iff hp hu _).mpr hs, fun z hz => ?_⟩
  exact Units.ext (smul_left_injective ℂ (D.invariant_ne_zero (γ₀))
    (((ho.shearScale_iff hp hu z).mp hz).trans hs.symm))

theorem normalized_sums {z : ℂˣ} (hz : ShearNormalization hj hS (D.rescale ((σ₀) z)) E)
    (g : (I₀) → ℂ) :
    (D.rescale ((σ₀) z)).admissibleΓ (γ₀) ∧
    (γ₀) ∈ (D.rescale ((σ₀) z)).Γell ∧
    (C.rescale ((σ₀) z)).aEll (γ₀) =
      quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEll (α₀))) ∧
    (C.rescale ((σ₀) z)).aEndEll (γ₀) =
      quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) := by
  have hp' := (RawInvariant.rescale_projection (q := q₀) (C := C) (e := γ₀)
    (a := f) (K := fun _ => splitLevels ℚ) ((σ₀) z)).mpr hp
  have hE : (C.rescale ((σ₀) z)).aEndEll (γ₀) =
      quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) :=
    (ho.rescale z).endoscopic_sum hp' hu hz g
  refine ⟨(gammaIndex_admissible_iff h hr S hj _ D discriminant).mpr hS,
    orbital_mem_Γell h hr S hj hS D hc, ?_, hE⟩
  have hG : (globalGroup ℚ h hr).toMultipleGroup.IsQuasiSplit := ⟨(), group_quasiSplit⟩
  have hH : (modelGlobal hc h hr).toMultipleGroup.IsQuasiSplit := ⟨(), model_quasiSplit⟩
  have hg : (C.rescale ((σ₀) z)).aEndEll (γ₀) = (C.rescale ((σ₀) z)).aEll (γ₀) :=
    (C.rescale_eq_iff _ _).mpr
      (DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic (γ₀).1).1) (γ₀).2)
  have hh : A.aEndEll (α₀) = A.aEll (α₀) :=
    DFunLike.congr_fun (((coefficientRecursion A).2.2.2.2.1 hH .elliptic (α₀).1).1) (α₀).2
  rw [← hg, hE, hh]

end RawQuarterTurn
end Langlands.Stabilization.Geometric.Descent.SL2Pair
