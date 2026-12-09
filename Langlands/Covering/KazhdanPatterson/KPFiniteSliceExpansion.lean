import Langlands.Analysis.Meromorphic.FiniteProfileContinuation
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices

/-! # Finite-slice expansion by continuous evaluation coordinates -/

noncomputable section

open Filter Matrix NumberField Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "p∞" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.infinite K r)) (kpNumberFieldAdelicProjection D)

/-- The subgroup of the adelic cover lying over the purely archimedean factors. -/
def kpPureArchimedeanSubgroup : Subgroup E :=
  ((AdelicGL.finite K r).toMonoidHom.comp p).ker

local notation "E∞" => kpPureArchimedeanSubgroup D

/-- Recover the coefficients of the archimedean profiles `a ↦ f (a * t j)` by
an inverse evaluation matrix at the points `x`. -/
def kpFiniteSliceCoefficients {m : ℕ} (f : E → ℂ) (t : Fin m → E) (x : Fin m → E∞)
    (b : E) : Fin m → ℂ :=
  let g (j : Fin m) (a : E∞) := f (a.val * t j)
  (profileMatrix x g).det⁻¹ • profileAdjugateCoordinates x g (fun a => f (a.val * b))

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace E := D.adelicTopology

include hOpen in
/-- Each coefficient is a continuous finite linear combination of evaluation
values when the section is continuous. -/
theorem continuous_kpFiniteSliceCoefficients {m : ℕ} {f : E → ℂ} (hf : Continuous f)
    (t : Fin m → E) (x : Fin m → E∞) :
    Continuous (kpFiniteSliceCoefficients D f t x) := by
  let _ := D.adelic_isTopologicalGroup hOpen
  apply continuous_pi
  intro j
  change Continuous (fun b => _ * ∑ i, _ * f ((x i).val * b))
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hf.comp (continuous_const.mul continuous_id)))

/-- At positive rank, the purely finite right slices of an inducing section
have a common finite basis of translates, with coefficients recovered from
fixed evaluations on the purely archimedean subgroup. -/
theorem exists_kpFiniteSliceExpansion [Finite A]
    (c : ℤ) (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (hr : 0 < r)
    (hA : ∀ a : A, a ^ n = 1) (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (J : Subgroup E) (hJ : ∀ᶠ k in 𝓝 (1 : E), p∞ k = 1 → k ∈ J)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hfix : ∀ (k : J) g, f (g * k.val) = f g) :
    ∃ (m : ℕ) (t : Fin m → E) (x : Fin m → E∞),
      (∀ j, p∞ (t j) = 1) ∧ (profileMatrix x (fun j a => f (a.val * t j))).det ≠ 0 ∧
      ∀ b : E, p∞ b = 1 → ∀ a : E∞,
        f (a.val * b) = ∑ j, kpFiniteSliceCoefficients D f t x b j * f (a.val * t j) := by
  classical
  let R := kpFiniteSliceRepresentatives D hOpen hπ c σ hσ hr hA ω J hJ
  let g (i : R.val) (a : E∞) : ℂ := f (a.val * i.val)
  obtain ⟨κ, s, hinj, hspan, hind⟩ := exists_linearIndependent' ℂ g
  let _ : Finite κ := Finite.of_injective s hinj
  let e := Finite.equivFin κ
  let t (j : Fin (Nat.card κ)) : E := (s (e.symm j)).val
  let G (j : Fin (Nat.card κ)) (a : E∞) : ℂ := f (a.val * t j)
  have hrange : range G = range (g ∘ s) := by
    change range ((g ∘ s) ∘ e.symm) = _
    rw [range_comp, e.symm.surjective.range_eq, image_univ]
  obtain ⟨x, hx⟩ := exists_profileMatrix_det_ne_zero G (hind.comp e.symm e.symm.injective)
  refine ⟨Nat.card κ, t, x, fun j => R.property.1 _ (s (e.symm j)).property, hx, ?_⟩
  intro b hb a
  obtain ⟨k, hk, c₀, hk₀⟩ := R.property.2 b hb
  have htest (y : E∞) : f (y.val * b) = (c₀ : ℂ) * f (y.val * k) :=
    hk₀ f hf hfix y.val y.property
  have hmem : (fun y : E∞ => f (y.val * b)) ∈ Submodule.span ℂ (range G) := by
    rw [hrange, hspan, show (fun y : E∞ => f (y.val * b)) = (c₀ : ℂ) • g ⟨k, hk⟩
      from funext htest]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (⟨k, hk⟩ : R.val)))
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  let M := profileMatrix x G
  have hx' : M.det ≠ 0 := hx
  have heval : (fun i => f ((x i).val * b)) = M *ᵥ c' := by
    rw [show M = profileMatrix x G from rfl, profileMatrix_mulVec]
    funext i
    simpa only [Fintype.linearCombination_apply] using (congrFun hc' (x i)).symm
  have hc : kpFiniteSliceCoefficients D f t x b = c' := by
    change M.det⁻¹ • (M.adjugate *ᵥ (fun i => f ((x i).val * b))) = c'
    rw [heval, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hx', one_smul]
  rw [hc]
  simpa only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hc' a).symm

end Langlands.KazhdanPatterson
