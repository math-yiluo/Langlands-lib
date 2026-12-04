import Langlands.Analysis.FiniteFunctionSpaceIntegrableCoordinates
import Langlands.Analysis.PolynomialExponentialSpace
import Langlands.Global.AdelicRelativeGammaAllRootContinuation
import Langlands.Global.AdelicRelativeGammaSplitCell

/-! # The all-root coefficient after integrating the split profiles -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace Langlands.Analysis Langlands.Analysis.ConeIntegral
  Langlands.Analysis.Meromorphic
open Langlands.Global (polynomialFunctions isOpenDenseInCoordinates_iInter_of_finite)

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i) (hν : IsGenericCocharacter i ν)
  {J K : Finset (characterLattice T)} (hJK : J ⊆ K)
  (hK : (K : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)

local notation "Roots" => characterLattice T
local notation "Edges" => (K \ J : Finset Roots)
local notation "X" => (Edges → ℝ)
local notation "SpecParam" => (V T →ₗ[ℝ] ℂ)
local notation "v" => splitCoordinateVector hG hi ν D J K hK
local notation "hb" => mixed_bijective hG hi D hν hJK hK
local notation "e" => coneEquiv hb Finset.univ
local notation "pr[" I "]" => levelProjection hG hi ν D (I : Set Roots)

set_option maxHeartbeats 1300000 in
/-- Integrating a finite-dimensional family of split profiles commutes
with taking the all-root term, provided the fixed-displacement kernels are
absolutely integrable. The twist is taken in the relative split directions. -/
def IntegratedRelativeGammaContinuationStatement : Prop :=
  ∀ (I : Type*) [Fintype I] (lam : I → SpecParam),
    (∀ j α, lam j (v (e (bvec α))) ≠ 0) →
  ∀ (Z : V T) (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (dy : Measure Ω) [SFinite dy],
  ∀ f : Ω → X → ℂ, (∀ y, f y ∈ polyExpSpace (fun j => (lam j).comp v) d) →
    let Γ (Y : V T) (x : X) := (gammaPrime hG hi ν D J K (v x + Z) Y : ℂ)
    let τ (ω : SpecParam) (x : X) :=
      Complex.exp (ω (v x)) * (tau hG hi ν D (J : Set Roots) (K : Set Roots) (v x + Z) : ℂ)
    (∀ Y, Integrable (fun p : Ω × X => f p.1 p.2 * Γ Y p.2) (dy.prod volume)) →
    ∃ (C : SpecParam → ℂ) (U : Set SpecParam),
      IsMeromorphicInCoordinatesOn C U ∧ 0 ∈ U ∧
      (∀ ω : SpecParam, (∀ j α, 0 < ((lam j + ω) (v (e (bvec α)))).re) →
        Integrable (fun p : Ω × X => f p.1 p.2 * τ ω p.2) (dy.prod volume) ∧
        (∫ y, ∫ x, f y x * τ ω x ∂(volume : Measure X) ∂dy) = C ω) ∧
      ∃ n : ℕ, IsPolyExpWithin
        {L | ∃ (j : I) (S : Finset Edges), S ≠ Finset.univ ∧
          L = (lam j).comp ((pr[(J ∪ S.image Subtype.val : Finset Roots)]).comp
            (LinearMap.id - pr[K]))}
        n (fun Y => (∫ y, ∫ x, f y x * Γ Y x ∂(volume : Measure X) ∂dy) - C 0)

set_option maxHeartbeats 5500000 in
include hν in
theorem integratedRelativeGammaContinuation :
    IntegratedRelativeGammaContinuationStatement hG hi D hν hJK hK := by
  intro I _ lam hlam Z d Ω _ dy _ f hW Γ τ hΓ
  let Λ (j : I) := (lam j).comp v
  let W := polyExpSpace Λ d
  have : FiniteDimensional ℂ W := finiteDimensional_polyExpSpace Λ d
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ SpecParam := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨Y₀, U₀, hUo, hUn, hUΓ⟩ := exists_gammaPrime_eq_one_on_open_splitCell hG hi D hν hJK hK Z
  have hEvalAE : ∀ᵐ x ∂(volume : Measure X).restrict U₀, Integrable (fun y => f y x) dy := by
    filter_upwards [ae_restrict_of_ae (hΓ Y₀).prod_left_ae,
      show ∀ᵐ x ∂(volume : Measure X).restrict U₀, x ∈ U₀ from ae_restrict_mem hUo.measurableSet] with x hx hmem
    simpa only [Γ, hUΓ x hmem, Int.cast_one, mul_one] using hx
  have hcont (g : W) : Continuous (g : X → ℂ) := by
    obtain ⟨q, hq⟩ := g.property
    change polyExpCombination Λ d q = (g : X → ℂ) at hq
    rw [← hq]
    exact continuous_finsetSum _ fun j _ => (continuous_of_mem_pol (q j).property).mul
      (Complex.continuous_exp.comp (Λ j).continuous_of_finiteDimensional)
  have hdet (g : W) (hg : Set.EqOn (g : X → ℂ) 0 U₀) : g = 0 := by
    apply Subtype.ext
    funext x
    exact PolyExpLimit.eq_zero_of_eqOn_open
      (PolyExpLimit.mem_loose_of_isPolyExpWithin (isPolyExpWithin_of_mem_polyExpSpace g.property))
      hUo hUn hg x
  let fW (y : Ω) : W := ⟨f y, hW y⟩
  obtain ⟨points, E, hE, hcoord⟩ := finiteFunctionSpaceIntegrableCoordinates X Ω volume dy U₀ hUo W
    (fun g => (hcont g).continuousOn) hdet fW hEvalAE
  let B (j : Fin (Module.finrank ℂ W)) : W := E.symm (Pi.single j 1)
  have hF (y : Ω) (x : X) : f y x = ∑ j, E (fW y) j * (B j : X → ℂ) x := by
    have h := map_sum E.symm (fun j => E (fW y) j • Pi.single j (1 : ℂ)) Finset.univ
    have he : (∑ j, E (fW y) j • Pi.single j (1 : ℂ)) = E (fW y) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he, E.symm_apply_apply] at h
    simpa only [B, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun (congrArg Subtype.val h) x
  have hInt (x : X) : Integrable (fun y => f y x) dy := by
    simp_rw [hF]
    exact integrable_finsetSum _ fun j _ => (hcoord j).mul_const _
  let Fbar (x : X) := ∫ y, f y x ∂dy
  have hbar : Fbar ∈ W := Langlands.Archimedean.InductionStages.integral_mem dy W hW hInt
  obtain ⟨p, hp⟩ := hbar
  have hbar_exp (x : X) : Fbar x = ∑ j : I, Complex.exp (lam j (v x)) * (p j : X → ℂ) x := by
    rw [← hp, polyExpCombination_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcone (j : I) :=
    relativeGammaAllRootContinuation hG hi D hν hJK hK (lam j) (hlam j) Z _ (p j).property
  choose C U hCU hU₀ hcτ hcΓ using hcone
  let Uall := ⋂ j, U j
  let Call (ω : SpecParam) := ∑ j, C j ω
  have hUall := isOpenDenseInCoordinates_iInter_of_finite fun j => (hCU j).isOpenDenseInCoordinates
  have hCall : IsMeromorphicInCoordinatesOn Call Uall := by
    have hs := IsMeromorphicInCoordinatesOn.sum (Finset.univ : Finset I) hUall fun j _ =>
      (hCU j).congr_mono hUall (Set.iInter_subset U j) fun _ _ => rfl
    convert hs using 1
    funext ω
    exact (Finset.sum_apply ..).symm
  have hFub (w : X → ℂ) (hint : Integrable (fun p : Ω × X => f p.1 p.2 * w p.2) (dy.prod volume)) :
      (∫ y, ∫ x, f y x * w x ∂(volume : Measure X) ∂dy) = ∫ x, Fbar x * w x := by
    rw [← integral_prod _ hint, integral_prod_symm _ hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (∫ y, f y x * w x ∂dy) = Fbar x * w x
    exact integral_mul_const (w x) (fun y => f y x)
  have hτ_term {j : I} (ω : SpecParam) (hω : ∀ α, 0 < ((lam j + ω) (v (e (bvec α)))).re)
      (q : polynomialFunctions X d) :
      Integrable (fun x => Complex.exp (lam j (v x)) * (q : X → ℂ) x * τ ω x) := by
    obtain ⟨_, _, _, _, h, _⟩ :=
      relativeGammaAllRootContinuation hG hi D hν hJK hK (lam j) (hlam j) Z _ q.property
    refine (h ω hω).1.congr (ae_of_all _ fun x => ?_)
    simp only [τ, LinearMap.add_apply, Complex.exp_add]
    ring
  refine ⟨Call, Uall, hCall, Set.mem_iInter.mpr hU₀, ?_, ?_⟩
  · intro ω hω
    have hbτ (g : W) : Integrable (fun x => (g : X → ℂ) x * τ ω x) := by
      obtain ⟨q, hq⟩ := g.property
      rw [← hq]
      simp_rw [polyExpCombination_apply, Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => (hτ_term ω (hω j) (q j)).congr (ae_of_all _ fun x => ?_)
      exact congrArg (· * τ ω x) (mul_comm (Complex.exp (lam j (v x))) ((q j : X → ℂ) x))
    have hprod : Integrable (fun p : Ω × X => f p.1 p.2 * τ ω p.2) (dy.prod volume) := by
      simp_rw [hF, Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => ?_
      exact ((hcoord j).mul_prod (hbτ (B j))).congr (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
    refine ⟨hprod, (hFub _ hprod).trans ?_⟩
    simp_rw [hbar_exp, Finset.sum_mul, integral_finsetSum _ (fun j _ => hτ_term ω (hω j) (p j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hcτ j ω (hω j)).2
    simp only [τ, LinearMap.add_apply, Complex.exp_add]
    ring
  · let A : Set SpecParam := {L | ∃ (j : I) (S : Finset Edges), S ≠ Finset.univ ∧
      L = (lam j).comp ((pr[(J ∪ S.image Subtype.val : Finset Roots)]).comp (LinearMap.id - pr[K]))}
    let m := (2 ^ Fintype.card Edges - 1) * (d + 1)
    have hterm (j : I) := (hcΓ j).mono_exponents (B := A) (by
      rintro L ⟨S, hS, rfl⟩
      exact ⟨j, S, hS, rfl⟩)
    refine ⟨(Finset.univ : Finset I).card * m, ?_⟩
    refine (IsPolyExpWithin.finset_sum (Finset.univ : Finset I) (fun j _ => hterm j)).congr
      fun Y => ?_
    rw [Finset.sum_sub_distrib, hFub _ (hΓ Y)]
    simp_rw [hbar_exp, Finset.sum_mul]
    have hIntGamma (j : I) :
        Integrable (fun x => Complex.exp (lam j (v x)) * (p j : X → ℂ) x * Γ Y x) :=
      gammaTerm_integrable hG hi D hν hJK hK (Λ j) (continuous_of_mem_pol (p j).property) Z Y
    rw [integral_finsetSum _ (fun j _ => hIntGamma j)]

end Langlands.GroupScheme.ArthurRelative
