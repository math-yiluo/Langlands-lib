import Langlands.Stabilization.Geometric.Descent.SingleClassTests
import Langlands.Stabilization.Geometric.Descent.DescendantLevelsProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearScale

/-! # Quarter turn descent from two elliptic test expansions -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

universe u v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

/-- Use the measure supplied on any representative, keeping the measure
laws anchored at the original isolated pair. -/
theorem TrivialQuotient.Isolated.test_other {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {S : Finset (Place F)} {K : ∀ i, Levels (G.component i).G}
    {χ : (TrivialQuotient.globalExtension G).globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A} {f : RawInvariant χ S} {x y : RationalOrbit χ S}
    (I : TrivialQuotient.Isolated K x) (h : f.TestAt C K x)
    (ha : A.admissibleΓ (A.orbital x.orbitalClass))
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    (he : A.orbital y.orbitalClass = A.orbital x.orbitalClass)
    (hy : invariantWeight (G.component y.i).reductive S (K y.i) y.s ≠ 0)
    (hm : y.pair.Meets S (K y.i))
    {n : OrbitalLift.QuotientMeasure y.heightPoint} {d : ℂˣ} (hn : y.HasOrbitalRatio A n d) :
    C.aEll (A.orbital x.orbitalClass) = f y n * (d : ℂ) := by
  have hs := I.same_of_weight y (A.orbital.injective he) hy
  obtain ⟨z, m, hz⟩ := OrbitalLift.exists_movedBy (y := x.heightPoint) T n (hs.mem_orbit y.arch)
  have hx := hn.moved hz
  rw [A.orbital.injective he] at hx
  have ht := hs.symm rationalComponentRatio
  exact (I.test_coefficient h ha hw hx).trans (h.covariance.product (h.scales y hm ht) hm ht hx hn)

namespace SL2Pair

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "q₀" => modelOrbit hc h hr S hj hS
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (p₀))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "J₀" => modelSlice hc h hr S hj
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "i₀" => quarterTurnLabel hc h hr S hj hS D
local notation "I₀" => RationalFibre (TrivialQuotient.globalExtension (G₀)) (D.semisimple (γ₀))


/-- Ordinary raw descent and the two test expansions with their measure laws. -/
structure QuarterTurnTests (hS : essentialPlaces ℚ ⊆ S)
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (C : CoefficientFamilies.{0,v',w',r'} D) (A : CoefficientFamilies.{0,v,w,r} E)
    (f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S)
    (a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S) : Prop where
  raw : RawQuarterTurn hS R f a
  ambient : f.TestAt (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
    (fun _ => splitLevels ℚ) (quarterTurnOrbit h hr S hj hS)
  descendant : a.TestAt (q := TrivialQuotient.globalExtension (modelGlobal hc h hr)) A
    (fun _ => modelLevels) (modelOrbit hc h hr S hj hS)

namespace QuarterTurnTests

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    (H : QuarterTurnTests hS R C A f a)

include H in
/-- The basis scale is a unit even when the two coefficients vanish. -/
theorem scale : ∃ u : ℂˣ, D.invariant (γ₀) = (u : ℂ) • R.ordinary (l₀) ∧
    C.aEll (γ₀) * (u : ℂ) = A.aEll (α₀) ∧
    ∀ hB : R.BasisOn ((J₀).ordinaryFamily D (γ₀).1),
      R.neutralLabels (model_subsingleton_components hc h hr S) hB (l₀) = (i₀) ∧ u = 1 := by
  obtain ⟨y, m, n, b, d, z, hy, hclass, hmeet, hm, hn, hz, he⟩ := H.raw
  have hK : ∀ i : (H₀).Index, HyperspecialOutside S (modelLevels : Levels ((H₀).component i).G) :=
    fun _ => modelLevels_hyperspecial hc S hj hS discriminant descendantLevelsStatement
  have hα := (modelIndex_mem_ΓellUnip hc h hr S hj hS E).2
  have hq := unipotentClass E (fun _ => modelLevels) hK (q₀) hα
  have hy' := unipotentClass E (fun _ => modelLevels) hK y (y.mem_Γunip_of_one E hy)
  have hl : E.orbital y.orbitalClass = (α₀) := (hy'.2.2.2.2.2.2.1 (q₀) hα).mpr hclass
  have hd := (modelOrbit_isolated hc h hr S hj hS).test_other H.descendant hq.2.2.1
    (hq.2.2.2.1.trans_ne one_ne_zero) hl (hy'.2.2.2.1.trans_ne one_ne_zero) hmeet hn
  have ha : D.admissibleΓ (γ₀) := (gammaIndex_admissible_iff h hr S hj _ D discriminant).mpr hS
  have hp := (quarterTurn_isolated hc h hr S hj hS).test_coefficient H.ambient ha
    ((invariantWeight_c (component ℚ).reductive S hc).trans_ne one_ne_zero) hm
  have hlabel : E.orbital y.orbitalClass = (l₀).val := hl
  refine ⟨b⁻¹ * (z * d), ?_, ?_, fun hB => ?_⟩
  · have hsm := (R.matchesMeasure_iff_smul hm hn hlabel z).mp hz
    rw [Units.val_mul, mul_smul, ← hsm, ← mul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    rfl
  · change A.aEll (α₀) = _ at hd
    erw [hp, hd, he]
    rw [invariantWeight_c (component ℚ).reductive S hc,
      quarterTurn_stabilizer_card hc h hr S hj hS, Nat.cast_one, inv_one, one_mul, one_mul,
      Units.val_mul, Units.val_mul, mul_assoc (a y n / (z : ℂ)) (b : ℂ),
      ← mul_assoc (b : ℂ) (↑b⁻¹ : ℂ), ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      ← mul_assoc, div_mul_cancel₀ _ z.ne_zero]
  · obtain ⟨hi, hb⟩ := (R.matchesMeasure_neutral_iff (model_subsingleton_components hc h hr S)
      hB hm hn hlabel (i₀).property z).mp hz
    exact ⟨hi, by rw [hb, inv_mul_cancel]⟩

include H

/-- Distributional descent without a choice of relative basis normalization. -/
theorem distribution (g : (I₀) → T.space →ₗ[ℂ] ℂ) :
    C.aEll (γ₀) • D.invariant (γ₀) = quarterTurnSumForm hc h hr S hj hS D
      (Function.update g (d₀) (A.aEll (α₀) • R.ordinary (l₀))) := by
  obtain ⟨u, hv, he, _⟩ := H.scale
  rw [hv, ← mul_smul, he]
  ext φ
  simp [quarterTurnSumForm, quarterTurnSum_eq hc]

/-- Jordan-normalized bases give the unscaled coefficient at the shear. -/
theorem normalized (hB : R.BasisOn ((J₀).ordinaryFamily D (γ₀).1)) :
    (R.neutralLabels (model_subsingleton_components hc h hr S) hB).symm (i₀) = (l₀) ∧
    D.invariant (γ₀) = R.ordinary (l₀) ∧ C.aEll (γ₀) = A.aEll (α₀) := by
  obtain ⟨u, hv, he, hb⟩ := H.scale
  obtain ⟨hi, rfl⟩ := hb hB
  exact ⟨by rw [← hi, Equiv.symm_apply_apply], by simpa using hv, by simpa using he⟩

local notation "σ₀" => shearScale hj hS D

/-- The unique change at the singular vector selected by matching also
gives both rational sums. -/
theorem rescaling :
    ∃! z : ℂˣ, (D.rescale ((σ₀) z)).invariant (γ₀) = R.ordinary (l₀) ∧
      D.FixesRegular ((σ₀) z) ∧ (D.rescale ((σ₀) z)).admissibleΓ (γ₀) ∧
      (γ₀) ∈ (D.rescale ((σ₀) z)).Γell ∧ ∀ g : (I₀) → ℂ,
        (C.rescale ((σ₀) z)).aEll (γ₀) =
          quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEll (α₀))) ∧
        (C.rescale ((σ₀) z)).aEndEll (γ₀) =
          quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) := by
  obtain ⟨u, hv, he, _⟩ := H.scale
  have hvec : (↑u⁻¹ : ℂ) • D.invariant (γ₀) = R.ordinary (l₀) := by
    rw [hv, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨u⁻¹, ⟨(shearScale_vector _).trans hvec, shearScale_regular _,
    (gammaIndex_admissible_iff h hr S hj _ D discriminant).mpr hS,
    orbital_mem_Γell h hr S hj hS D hc, ?_⟩, ?_⟩
  · intro g
    have hG : (G₀).toMultipleGroup.IsQuasiSplit := ⟨(), group_quasiSplit⟩
    have hH : (H₀).toMultipleGroup.IsQuasiSplit := ⟨(), model_quasiSplit⟩
    have hg : (C.rescale ((σ₀) u⁻¹)).aEndEll (γ₀) = (C.rescale ((σ₀) u⁻¹)).aEll (γ₀) :=
      (C.rescale_eq_iff _ _).mpr
        (DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic (γ₀).1).1) (γ₀).2)
    have hh : A.aEndEll (α₀) = A.aEll (α₀) :=
      DFunLike.congr_fun (((coefficientRecursion A).2.2.2.2.1 hH .elliptic (α₀).1).1) (α₀).2
    rw [hg, hh, and_self, quarterTurnSum_eq hc, Function.update_self, C.rescale_aEll,
      shearScale, ite_eq_left rfl, inv_inv, mul_comm, he]
  · intro z hz
    exact Units.ext (smul_left_injective ℂ (D.invariant_ne_zero (γ₀))
      (((shearScale_vector z).symm.trans hz.1).trans hvec.symm))

end QuarterTurnTests
end SL2Pair
end Langlands.Stabilization.Geometric.Descent
