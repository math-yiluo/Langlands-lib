import Langlands.Automorphic.ArchimedeanStandardAdmissibleProof
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction
import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexTemperedUnitarizable
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.ComplexUnitaryPrincipalSeriesModelStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.UnitaryGlobalizationProof
import Langlands.Representation.RealReductive.UnitaryTensoringImage
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Shimura.Unitary.DefinitePositivity

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.LocalFactor.Archimedean Langlands.NormalizedIntertwining.Archimedean
open Langlands.LinearLieGroup Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Filter Topology
open scoped TensorProduct

namespace Langlands.RealReductive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem complex_standard_globally_unitary (n : ℕ) (ds : List ComplexCharacterData)
    (hlen : ds.length = n) (htemp : ∀ d ∈ ds, d.exponent.re = 0) :
    ∃ (H : HilbertRepresentation.{0, 0} (Langlands.GeneralLinear n ℂ))
      (E : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
        ≃ₗ[ℂ] harishChandraSpace (glComplex n) H.toFrechet),
      H.IsUnitary ∧ H.IsIrreducible ∧
      (∀ k : (glComplex n).maximalCompact, ∀ x,
        (E (complexStandardRep n ds (toUnitaryMatrix _ (glComplex_mem_maximalCompact_iff n) k)
          x)).val = H.action (k : Langlands.GeneralLinear n ℂ) (E x).val) ∧
      ∀ (X : (glComplex n).lieAlgebra) x,
        (E (complexStandardLie n ds
          ((1 : ℂ) ⊗ₜ[ℝ] (X : Matrix (Fin n) (Fin n) ℂ)) x)).val =
          lieDerivativeFrechet (glComplex n) H.toFrechet X (E x) := by
  let R := glComplex n
  let hK := glComplex_mem_maximalCompact_iff n
  let K := toUnitaryMatrix R hK
  let ρ := (complexStandardRep n ds).comp K
  let dπ := (complexStandardLie n ds).comp (complexInclusion R)
  have hgk₀ := isComplexGKModule_complexStandardModule n ds
  have hgk : R.IsGKModule ρ dπ :=
    isGKModule_comp R hK (glComplex.toUnits_apply n) _ _ hgk₀.1 hgk₀.2.1 hgk₀.2.2.1 hgk₀.2.2.2
  have hadm : IsAdmissibleGKModule ρ :=
    Block.isAdmissibleGKModule_comp _ K (unitaryMatrixToMaximalCompact R hK)
      (continuous_unitaryMatrixToMaximalCompact R hK)
      (toUnitaryMatrix_unitaryMatrixToMaximalCompact R hK) (complexStandardAdmissible n ds)
  have hLie : R.lieAlgebra = ⊤ := (generalLinearStructure n).2.1.2.2.2
  have hirr₀ := complexTemperedStandardIrreducible n ds hlen
    (fun d hd d' hd' => (htemp d hd).trans (htemp d' hd').symm)
  have hirr : IsIrreducibleGKModule ρ dπ := by
    refine ⟨hirr₀.1, fun W hWk hWd => hirr₀.2 W ?_ ?_⟩
    · intro k x hx
      have h := hWk (unitaryMatrixToMaximalCompact R hK k) x hx
      change complexStandardRep n ds
        (toUnitaryMatrix R hK (unitaryMatrixToMaximalCompact R hK k)) x ∈ W at h
      rwa [toUnitaryMatrix_unitaryMatrixToMaximalCompact] at h
    · intro X
      induction X using TensorProduct.inductionOn with
      | tmul z Y =>
        intro x hx
        have hY : Y ∈ R.lieAlgebra := hLie ▸ LieSubalgebra.mem_top Y
        exact hWd (z ⊗ₜ[ℝ] (⟨Y, hY⟩ : R.lieAlgebra)) x hx
      | add X Y hX hY =>
        intro x hx
        rw [map_add, LinearMap.add_apply]
        exact W.add_mem (hX x hx) (hY x hx)
  obtain ⟨b, hb⟩ := complexStandard_isUnitarizable_of_tempered hlen htemp
  obtain ⟨H, E, hH⟩ :=
    (unitaryGlobalization.{0, 0, 0} _ _ R _ ρ dπ hgk hadm
      (isFinitelyGeneratedGKModule_of_isIrreducibleGKModule hirr) (b.comp K)
      (fun X x y => hb X x y)).1
  exact ⟨H, E, hH.1, hH.isIrreducible hirr, hH.2.1, hH.2.2.1⟩

section HilbertDerivative

variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

private theorem hasDerivAt_unitary_orbit (R : RealReductiveGroup 𝔸 G)
    {H : HilbertRepresentation.{0, 0} G} (hU : H.IsUnitary)
    {v : H.Space} (hv : v ∈ smoothVectorsFrechet R H.toFrechet)
    {γ : ℝ → G} {Y : R.lieAlgebra} (h₀ : γ 0 = 1)
    (hγ : HasDerivAt (fun t => ((R.toUnits (γ t) : 𝔸ˣ) : 𝔸)) (Y : 𝔸) 0) :
    HasDerivAt (fun t => H.action (γ t) v) (lieDerivativeFrechet R H.toFrechet Y v) 0 := by
  let D₀ : R.lieAlgebra →ₗ[ℝ] H.Space := lieDerivativeLinear hv
  let D := D₀.toContinuousLinearMap
  have hD (Z : R.lieAlgebra) : D Z = lieDerivativeFrechet R H.toFrechet Z v := rfl
  have hExp (Z : R.lieAlgebra) (s : ℝ) :
      HasDerivAt (fun t : ℝ => H.action (R.exp (t • Z)) v)
        (H.action (R.exp (s • Z)) (D Z)) s := by
    rw [hD]
    exact hasDerivAt_action_exp_smul H (hasLieDerivativeFrechet_of_mem hv Z) s
  have hBound (Z : R.lieAlgebra) : ‖H.action (R.exp Z) v - v‖ ≤ ‖D Z‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ‖D Z‖)
      (fun s _ => (hExp Z s).hasDerivWithinAt)
      (fun s _ => (H.norm_action_of_isUnitary hU (R.exp (s • Z)) _).le)
    simpa only [one_smul, zero_smul, R.exp_zero, map_one, one_apply_eq_self] using h
  let δ : ℝ → G := fun t => R.exp (t • (-Y)) * γ t
  have hδ₀ : δ 0 = 1 := by simp [δ, h₀]
  have hδ : HasDerivAt (fun t => ((R.toUnits (δ t) : 𝔸ˣ) : 𝔸)) (0 : 𝔸) 0 := by
    have h := (R.hasDerivAt_toUnits_exp_smul (-Y)).mul hγ
    have hzero : (↑(R.toUnits (R.exp ((0 : ℝ) • (-Y)))) : 𝔸) = 1 := by simp
    have hγzero : (↑(R.toUnits (γ 0)) : 𝔸) = 1 := by simp [h₀]
    dsimp only at h
    rw [hzero, hγzero, one_mul, mul_one, NegMemClass.coe_neg, neg_add_cancel] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change (↑(R.toUnits (δ t)) : 𝔸) =
      (↑(R.toUnits (R.exp (t • (-Y)))) : 𝔸) * (↑(R.toUnits (γ t)) : 𝔸)
    simp only [δ, map_mul, Units.val_mul]
  let q : ℝ → R.lieAlgebra := R.expChart 1 ∘ δ
  have hq : HasDerivAt q 0 0 := R.hasDerivAt_expChart_one hδ₀ hδ
  have hq₀ : q 0 = 0 := by simp only [q, Function.comp_apply, hδ₀, R.expChart_self]
  have hδc : ContinuousAt δ 0 :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2 hδ.continuousAt
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), δ t ∈ (R.expChart 1).source := by
    refine hδc.eventually ((R.expChart 1).open_source.mem_nhds ?_)
    rw [hδ₀]
    exact (R.expChartedSpace).mem_chart_source 1
  have hqSlope : Tendsto (fun t : ℝ => t⁻¹ • q t) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_add, hq₀, sub_zero] using hasDerivAt_iff_tendsto_slope_zero.mp hq
  have hcompose (t : ℝ) :
      H.action (R.exp (t • Y)) (H.action (δ t) v) = H.action (γ t) v := by
    rw [← mul_apply_eq_comp, ← map_mul]
    simp [δ, smul_neg, R.exp_neg, ← mul_assoc]
  have hzero : HasDerivAt (fun t => H.action (γ t) v - H.action (R.exp (t • Y)) v) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => ‖D (t⁻¹ • q t)‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [map_zero, norm_zero, Function.comp_apply]
        using ((D.continuous.tendsto 0).comp hqSlope).norm
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds] with t ht
    have hqδ : R.exp (q t) = δ t := by
      change R.exp (R.expChart 1 (δ t)) = δ t
      simpa [R.expChart_symm_apply] using (R.expChart 1).left_inv ht
    simp only [zero_add, h₀, zero_smul, R.exp_zero, map_one, one_apply_eq_self, sub_self, sub_zero]
    rw [← hcompose t, ← map_sub, norm_smul, H.norm_action_of_isUnitary hU, map_smul, norm_smul,
      ← hqδ]
    exact mul_le_mul_of_nonneg_left (hBound (q t)) (norm_nonneg _)
  have h := hzero.add (hExp Y 0)
  rw [zero_smul, R.exp_zero, map_one, one_apply_eq_self, zero_add, hD] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change H.action (γ t) v =
    H.action (γ t) v - H.action (R.exp (t • Y)) v + H.action (R.exp (t • Y)) v
  exact (sub_add_cancel _ _).symm

end HilbertDerivative

set_option maxHeartbeats 600000 in
/-- The unitary globalization of the standard module, expressed in the matrix
coordinates of `ComplexGroupRepresentation`. -/
theorem complexUnitaryPrincipalSeriesModel : ComplexUnitaryPrincipalSeriesModelStatement := by
  intro n ds hlen htemp
  obtain ⟨H, E, hU, hirr, hEK, hEL⟩ := complex_standard_globally_unitary n ds hlen htemp
  let R := glComplex n
  let M := Matrix (Fin n) (Fin n) ℂ
  let eval : MatrixAlgebra n →+* M := Pi.evalRingHom _ ()
  let const : M →+* MatrixAlgebra n := Pi.constRingHom Unit M
  let eG : ComplexGroup n ≃* Langlands.GeneralLinear n ℂ :=
    Units.mapEquiv
      { toFun := eval
        invFun := const
        left_inv := fun _ => funext fun i => by cases i; rfl
        right_inv := fun _ => rfl
        map_mul' := eval.map_mul }
  have heG : Continuous eG :=
    Units.continuous_iff.mpr ⟨(continuous_apply ()).comp Units.continuous_val,
      (continuous_apply ()).comp Units.continuous_coe_inv⟩
  let A := H.action.comp eG.toMonoidHom
  have hK (g : ComplexGroup n) : g ∈ (compactInvolution n).unitary ↔ eG g ∈ R.maximalCompact := by
    rw [AlgebraInvolution.mem_unitary_iff, glComplex_mem_maximalCompact_iff]
    change (g : MatrixAlgebra n) * compactInvolution n (g : MatrixAlgebra n) = 1 ↔
      matrixOf g ∈ Matrix.unitaryGroup (Fin n) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : compactInvolution n (g : MatrixAlgebra n) () = star (matrixOf g) :=
      signatureAdjoint_self_apply n _
    constructor
    · intro h
      have h' := congrFun h ()
      change matrixOf g * compactInvolution n (g : MatrixAlgebra n) () = 1 at h'
      rwa [hs] at h'
    · intro h
      funext i
      cases i
      change matrixOf g * compactInvolution n (g : MatrixAlgebra n) () = 1
      rwa [hs]
  have hOrbit (v : H.Space) :
      Set.range (fun k : R.maximalCompact => H.action (k : Langlands.GeneralLinear n ℂ) v) =
        Set.range (fun k : (compactInvolution n).unitary => A (k : ComplexGroup n) v) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨eG.symm k, (hK _).2 ?_⟩, ?_⟩
      · simpa only [eG.apply_symm_apply] using k.2
      · change H.action (eG (eG.symm k)) v = _
        rw [eG.apply_symm_apply]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨eG k, (hK k).1 k.2⟩, rfl⟩
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary H hirr hU
  have hFinite : harishChandraSpace R H.toFrechet = (complexFinite n A).toSubmodule := by
    rw [harishChandraSpace_eq_kFiniteVectors R H.toFrechet hadm]
    change kFiniteVectors _ _ = kFiniteVectors (linearRepresentation A) _
    ext v
    rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
    change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : R.maximalCompact => H.action (k : Langlands.GeneralLinear n ℂ) v)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun k : (compactInvolution n).unitary => A (k : ComplexGroup n) v))
    rw [hOrbit]
  let S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
      ≃ₗ[ℂ] (complexFinite n A).toSubmodule := E.trans (LinearEquiv.ofEq _ _ hFinite)
  let toFactors : (M × M) ≃ₐ[ℂ] HarrisUnitaryLieAlgebra n Bool :=
    { toFun := fun x => HarrisUnitaryLieAlgebra.mk (fun b => if b then x.2 else x.1)
      invFun := fun x => (x.matrices false, x.matrices true)
      left_inv := fun _ => rfl
      right_inv := fun x => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      map_mul' := fun x y => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      map_add' := fun x y => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      commutes' := fun z => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl) }
  let splitting := (ComplexMatrix.complexEquiv n).trans toFactors
  let splitLie : (ℂ ⊗[ℝ] M) ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool :=
    { __ := splitting.toLinearEquiv
      map_lie' := by
        intro X Y
        change splitting ⁅X, Y⁆ = ⁅splitting X, splitting Y⁆
        rw [ComplexGenericLarge.lie_eq_mul_sub, HarrisUnitaryLieAlgebra.lie_def,
          map_sub, map_mul, map_mul] }
  have hsplit (X : MatrixAlgebra n) :
      splitLie ((1 : ℂ) ⊗ₜ[ℝ] X ()) = complexification X := by
    change toFactors (ComplexMatrix.complexEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X ())) = _
    rw [ComplexMatrix.complexEquiv_tmul]
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    cases b <;> simp [toFactors, complexification]
  let dA := transportLie S ((complexStandardLie n ds).comp splitLie.symm.toLieHom)
  have hdA (X : MatrixAlgebra n) (z : kFiniteFunctions _ (unitaryCompact ℂ n)) :
      dA (complexification X) (S z) = S (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X ()) z) := by
    change S (complexStandardLie n ds (splitLie.symm (complexification X)) (S.symm (S z))) = _
    rw [← hsplit X, splitLie.symm_apply_apply, S.symm_apply_apply]
  let P : ComplexGroupRepresentation n :=
    { Space := H.Space
      action := A
      continuous_action := H.continuous_action.comp ((heG.comp continuous_fst).prodMk continuous_snd)
      unitary := fun g => hU (eG g)
      irreducible := by
        refine ⟨hirr.1, fun W hW hInv => hirr.2 W hW fun g x hx => ?_⟩
        obtain ⟨a, rfl⟩ := eG.surjective g
        exact hInv a x hx
      lie := dA
      differentiates := by
        intro c X hc x
        obtain ⟨z, rfl⟩ := S.surjective x
        have hLie : R.lieAlgebra = ⊤ := (generalLinearStructure n).2.1.2.2.2
        let Y : R.lieAlgebra := ⟨X (), by simp only [hLie, LieSubalgebra.mem_top]⟩
        let := moduleNormedRing M
        let := moduleNormedAlgebra M
        let ofEntries : (Fin n → Fin n → ℂ) →L[ℝ] M :=
          LinearMap.toContinuousLinearMap
            { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hEntries : HasDerivAt (fun t => Matrix.of.symm (matrixOf (c t)))
            (Matrix.of.symm (X ())) 0 :=
          hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hc.2 i j
        have hCurve : HasDerivAt (fun t => ((R.toUnits (eG (c t)) : Mˣ) : M)) (Y : M) 0 :=
          ofEntries.hasFDerivAt.comp_hasDerivAt 0 hEntries
        have hv := ((mem_harishChandraSpace_iff R H.toFrechet (E z).val).mp (E z).2).2
        have hc₀ : eG (c 0) = 1 := by rw [hc.1, map_one]
        have h := hasDerivAt_unitary_orbit R hU hv hc₀ hCurve
        have h' : HasDerivAt (fun t => H.action (eG (c t)) (E z).val)
            (E (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] (Y : M)) z)).val 0 := (hEL Y z).symm ▸ h
        have hValue := congrArg (fun y : (complexFinite n A).toSubmodule => (y : H.Space))
          (hdA X z)
        exact hValue.symm ▸ h' }
  refine ⟨P, S, ?_, fun X z => (hdA X z).symm⟩
  intro k g hk x
  have hg : eG g ∈ R.maximalCompact := (glComplex_mem_maximalCompact_iff n _).2
    (show matrixOf g ∈ Matrix.unitaryGroup (Fin n) ℂ from hk ▸ k.2)
  let kg : R.maximalCompact := ⟨eG g, hg⟩
  have hk' : toUnitaryMatrix R (glComplex_mem_maximalCompact_iff n) kg = k :=
    Subtype.ext hk.symm
  change (E (complexStandardRep n ds k x)).val = H.action (eG g) (E x).val
  rw [← hk']
  exact hEK kg x

end Langlands.RealReductive
