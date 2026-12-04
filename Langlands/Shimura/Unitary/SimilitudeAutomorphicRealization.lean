import Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic
import Langlands.Global.AdelicL2FiniteVectorRealizationProof

/-! # Finite vectors of irreducible `L²` subrepresentations as automorphic forms on `GG`

Let `D` be a division datum with Harris signature charts `C` under Harris's rank alternative,
and `V` an irreducible closed subrepresentation of `L²(A_G GG(ℚ) \ GG(𝔸))`. The finite vectors
of `V` for a maximal compact subgroup of `GG(𝔸)` with archimedean factor the compact part of
`K_∞` embed linearly and injectively into `D.automorphicForms C`, compatibly with `K_∞`, with
`GG(𝔸_f)` and with `𝔤_ℂ` (`exists_automorphicFormsRealization`).

The embedding is the Library's automorphic realization `adelicL2FiniteVectorRealization` on
the group scheme, followed by evaluation and transport along `GG(𝔸) ≅ GG(ℝ) × GG(𝔸_f)`
(`finitePlotSmoothToSmooth`).

See `SimilitudeAutomorphicRealization.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### Transport of finite plot-smooth functions -/

/-- Evaluation of a finite plot-smooth function on the group scheme (continuous, left invariant
under `GG(ℚ)`, plot-smooth on archimedean slices and fixed on the right by an open subgroup of
`GG(𝔸_f)`), transported to a function on `GG(ℝ) × GG(𝔸_f)`. -/
def finitePlotSmoothTransport :
    FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme →ₗ[ℂ] (D.AdelicPoints → ℂ) :=
  (D.adelicFunctionEquiv :
      (AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) →ₗ[ℂ] (D.AdelicPoints → ℂ)) ∘ₗ
    finitePlotSmoothEvaluation ℚ D.rationalGroupScheme

omit [IsScalarTower E K A] in
theorem finitePlotSmoothTransport_apply
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) (p : D.AdelicPoints) :
    D.finitePlotSmoothTransport f p =
      evaluate ℚ D.rationalGroupScheme f.val (D.adelicPointsContinuousEquiv.symm p) :=
  rfl

omit [IsScalarTower E K A] in
theorem finitePlotSmoothTransport_injective : Function.Injective D.finitePlotSmoothTransport :=
  D.adelicFunctionEquiv.injective.comp (finitePlotSmoothEvaluation_injective ℚ _)

omit [IsScalarTower E K A] in
theorem finitePlotSmoothTransport_mem_smoothFunctions
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    D.finitePlotSmoothTransport f ∈ D.smoothFunctions :=
  D.adelicFunctionEquiv_mem_smoothFunctions
    ((mem_infinitePlotSmoothSubrepresentation ℚ D.rationalGroupScheme f.val).mp f.property.1)

/-- The transport of finite plot-smooth functions as a linear map into `D.smoothFunctions`. -/
def finitePlotSmoothToSmooth :
    FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme →ₗ[ℂ] D.smoothFunctions :=
  LinearMap.codRestrict D.smoothFunctions D.finitePlotSmoothTransport
    D.finitePlotSmoothTransport_mem_smoothFunctions

omit [IsScalarTower E K A] in
@[simp] theorem finitePlotSmoothToSmooth_coe
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    ((D.finitePlotSmoothToSmooth f : D.smoothFunctions) : D.AdelicPoints → ℂ) =
      D.finitePlotSmoothTransport f :=
  rfl

omit [IsScalarTower E K A] in
/-- The adelic slices of a transported function are its finite slices. -/
theorem adelicSlice_finitePlotSmoothToSmooth
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (y : D.rationalInvolution.FiniteAdelicPoints)
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    D.adelicSlice hsmooth y (D.finitePlotSmoothToSmooth f) =
      finitePlotSmoothSlice ℚ D.rationalGroupScheme
        (D.finiteAdelicPointsContinuousEquiv.symm y) f :=
  Subtype.ext (D.adelicFunctionEquiv_slice _ y)

omit [IsScalarTower E K A] in
/-- Smooth functions on `GG(ℝ) × GG(𝔸_f)` with the same adelic slices are equal. -/
theorem ext_adelicSlice (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    {φ ψ : D.smoothFunctions} (h : ∀ y, D.adelicSlice hsmooth y φ = D.adelicSlice hsmooth y ψ) :
    φ = ψ := by
  apply Subtype.ext
  funext p
  have hp := congrArg (fun χ => χ.val (D.infiniteAdelicPointsContinuousEquiv.symm p.1)) (h p.2)
  simp only [adelicSlice_apply_coe, ContinuousMulEquiv.apply_symm_apply] at hp
  exact hp

/-- **The enveloping actions agree.** Transport intertwines the action of
`D.envelopingEquiv C hsmooth u` on finite plot-smooth functions with the action of
`u ∈ U(𝔤_ℂ)` on smooth functions. -/
theorem finitePlotSmoothToSmooth_envelopingAction
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (u : D.EnvelopingAlgebra)
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    D.finitePlotSmoothToSmooth (actualAdelicEnvelopingAction ℚ D.rationalGroupScheme hsmooth
        (D.envelopingEquiv C hsmooth u) f) =
      D.envelopingAction C u (D.finitePlotSmoothToSmooth f) := by
  apply D.ext_adelicSlice hsmooth
  intro y
  rw [adelicSlice_finitePlotSmoothToSmooth, finitePlotSmoothSlice_actualEnvelopingAction,
    D.adelicSlice_envelopingAction C hsmooth
      (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth),
    adelicSlice_finitePlotSmoothToSmooth]
  rfl

omit [IsScalarTower E K A] in
/-- Transport intertwines right translation by an infinite adelic point with right translation
on `GG(ℝ)`. -/
theorem finitePlotSmoothToSmooth_ofInfinite (k : D.rationalInvolution.Points ℝ)
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    D.finitePlotSmoothToSmooth (finitePlotSmoothRightAction ℚ D.rationalGroupScheme
        (AdelicGroupPoints.ofInfinite ℚ _ (D.infiniteAdelicPointsContinuousEquiv.symm k)) f) =
      D.realTranslation k (D.finitePlotSmoothToSmooth f) := by
  apply Subtype.ext
  funext p
  rw [realTranslation_apply_coe]
  change evaluate ℚ D.rationalGroupScheme f.val (D.adelicPointsContinuousEquiv.symm p *
      AdelicGroupPoints.ofInfinite ℚ _ (D.infiniteAdelicPointsContinuousEquiv.symm k)) =
    evaluate ℚ D.rationalGroupScheme f.val (D.adelicPointsContinuousEquiv.symm (p.1 * k, p.2))
  rw [adelicPointsContinuousEquiv_symm_mul_ofInfinite, ContinuousMulEquiv.apply_symm_apply]

omit [IsScalarTower E K A] in
/-- Transport intertwines right translation by a finite adelic point with right translation
on `GG(𝔸_f)`. -/
theorem finitePlotSmoothToSmooth_ofFinite (h : D.rationalInvolution.FiniteAdelicPoints)
    (f : FinitePlotSmoothRationalFunctions ℚ D.rationalGroupScheme) :
    D.finitePlotSmoothToSmooth (finitePlotSmoothRightAction ℚ D.rationalGroupScheme
        (AdelicGroupPoints.ofFinite ℚ _ (D.finiteAdelicPointsContinuousEquiv.symm h)) f) =
      D.finiteTranslation h (D.finitePlotSmoothToSmooth f) := by
  apply Subtype.ext
  funext p
  rw [finiteTranslation_apply_coe]
  change evaluate ℚ D.rationalGroupScheme f.val (D.adelicPointsContinuousEquiv.symm p *
      AdelicGroupPoints.ofFinite ℚ _ (D.finiteAdelicPointsContinuousEquiv.symm h)) =
    evaluate ℚ D.rationalGroupScheme f.val (D.adelicPointsContinuousEquiv.symm (p.1, p.2 * h))
  rw [adelicPointsContinuousEquiv_symm_mul_ofFinite, ContinuousMulEquiv.apply_symm_apply]

/-! ### The realization -/

set_option maxHeartbeats 800000 in
/-- **Finite `L²` vectors as automorphic forms on `GG`.** Let `D` be a division datum under
Harris's rank alternative, `K₀` a maximal compact subgroup of `GG(𝔸)` whose archimedean factor
is the compact part of `K_∞`, `rho` a closed matrix representation, and `V` an irreducible
closed subrepresentation of `L²(A_G GG(ℚ) \ GG(𝔸))`. There is an injective linear map `Ψ` from
the `K₀`-finite vectors of `V` to `D.automorphicForms C` such that:
* each `Ψ w`, pulled back to `GG(𝔸)`, is an automorphic function on `GG(ℚ) \ GG(𝔸)` for
  `rho` and is left invariant under `A_G GG(ℚ)`;
* `Ψ w` represents `w` almost everywhere on the quotient;
* for the compact part of `K_∞` and for `GG(𝔸_f)`, the preimage of the translated form is the
  right translate in `L²`;
* the image is stable under all of `K_∞` and under `𝔤_ℂ`; by injectivity this pulls back actions
  of `K_∞` and `𝔤_ℂ` to the finite vectors, which `Ψ` intertwines. -/
theorem exists_automorphicFormsRealization (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (hG : IsConnectedReductive D.rationalGroupScheme)
    (K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme))
    (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
    (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
      D.infiniteArchimedeanCompact C)
    {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
    (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V) :
    ∃ Ψ : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicForms C,
      Function.Injective Ψ ∧
      (∀ w, IsAutomorphicFunctionOn ℚ D.rationalGroupScheme hsmooth
          (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth)
          (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme)
          (D.infiniteArchimedeanCompact C) rho
          ((Ψ w : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv) ∧
        IsLeftInvariantUnder ℚ D.rationalGroupScheme
          (canonicalRationalSubgroup ℚ D.rationalGroupScheme)
          ((Ψ w : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv)) ∧
      (∀ w, ((w.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) :
          CanonicalQuotient ℚ D.rationalGroupScheme → ℂ)
          =ᵐ[canonicalMeasure ℚ D.rationalGroupScheme] fun q =>
            (Ψ w : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv q.out)) ∧
      (∀ (k : D.rationalInvolution.Points ℝ) (hk : k ∈ D.archimedeanCompact C) w,
        ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
          (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofInfinite ℚ _
              (D.infiniteAdelicPointsContinuousEquiv.symm k)) w.val ∧
          Ψ y = D.automorphicKAction C ⟨k, hk.1⟩ (Ψ w)) ∧
      (∀ (k : D.archimedeanCentralizer C) w, ∃ y, Ψ y = D.automorphicKAction C k (Ψ w)) ∧
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints) w,
        ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
          (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofFinite ℚ _
              (D.finiteAdelicPointsContinuousEquiv.symm h)) w.val ∧
          Ψ y = D.automorphicFiniteAction C h (Ψ w)) ∧
      (∀ (x : D.complexLieAlgebra) w, ∃ y, Ψ y = D.automorphicLie C x (Ψ w)) := by
  obtain ⟨j, hj, hauto, hKj, hBj, hUj⟩ :=
    adelicL2FiniteVectorRealization ℚ D.rationalGroupScheme hG K₀ hK₀ rho hrho hsmooth V hV
  have hauto' (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
      IsAutomorphicFunctionOn ℚ D.rationalGroupScheme hsmooth
          (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth)
          (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme)
          (D.infiniteArchimedeanCompact C) rho (evaluate ℚ D.rationalGroupScheme (j w).val) := by
    rw [← hK₀inf]
    exact (hauto w).1
  have hmem (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
      D.finitePlotSmoothTransport (j w) ∈ D.automorphicForms C :=
    D.adelicFunctionEquiv_mem_automorphicForms_of_isAutomorphicFunctionOn C hD hr hsmooth
      (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho (hauto' w)
      (hauto w).2.1
  let Ψ : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicForms C :=
    LinearMap.codRestrict (D.automorphicForms C) (D.finitePlotSmoothTransport ∘ₗ j) hmem
  have hΨ (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
      D.automorphicToSmooth C (Ψ w) = D.finitePlotSmoothToSmooth (j w) :=
    rfl
  have hpull (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) :
      (Ψ w : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv =
        evaluate ℚ D.rationalGroupScheme (j w).val :=
    D.adelicFunctionEquiv_comp _
  refine ⟨Ψ, fun a b hab => hj (D.finitePlotSmoothTransport_injective
      (congrArg Subtype.val hab)), fun w => ?_, fun w => ?_, fun k hk w => ?_, fun k w => ?_,
    fun h w => ?_, fun x w => ?_⟩
  · rw [hpull]
    exact ⟨hauto' w, (hauto w).2.1⟩
  · refine (hauto w).2.2.trans (Filter.Eventually.of_forall fun q => ?_)
    change evaluate ℚ D.rationalGroupScheme (j w).val q.out =
      evaluate ℚ D.rationalGroupScheme (j w).val
        (D.adelicPointsContinuousEquiv.symm (D.adelicPointsContinuousEquiv q.out))
    rw [ContinuousMulEquiv.symm_apply_apply]
  · have hk' : D.infiniteAdelicPointsContinuousEquiv.symm k ∈
        K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom := by
      rw [hK₀inf]
      change D.infiniteAdelicPointsContinuousEquiv
        (D.infiniteAdelicPointsContinuousEquiv.symm k) ∈ D.archimedeanCompact C
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hk
    obtain ⟨y, hy, hjy⟩ := hKj ⟨_, hk'⟩ w
    refine ⟨y, hy, D.automorphicToSmooth_injective C ?_⟩
    have hjy' : D.finitePlotSmoothToSmooth (j y) = D.realTranslation k
        (D.finitePlotSmoothToSmooth (j w)) :=
      (congrArg D.finitePlotSmoothToSmooth hjy).trans (D.finitePlotSmoothToSmooth_ofInfinite k _)
    rw [automorphicToSmooth_automorphicKAction, hΨ, hΨ]
    exact hjy'
  · obtain ⟨k₀, hk₀, t, ht, hk⟩ := D.exists_archimedeanCompact_mul_realScalar C hr k.2
    have hk' : D.infiniteAdelicPointsContinuousEquiv.symm k₀ ∈
        K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom := by
      rw [hK₀inf]
      change D.infiniteAdelicPointsContinuousEquiv
        (D.infiniteAdelicPointsContinuousEquiv.symm k₀) ∈ D.archimedeanCompact C
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hk₀
    obtain ⟨y, -, hy⟩ := hKj ⟨_, hk'⟩ w
    refine ⟨y, D.automorphicToSmooth_injective C ?_⟩
    have hy' : D.finitePlotSmoothToSmooth (j y) = D.realTranslation k₀
        (D.finitePlotSmoothToSmooth (j w)) :=
      (congrArg D.finitePlotSmoothToSmooth hy).trans (D.finitePlotSmoothToSmooth_ofInfinite k₀ _)
    rw [automorphicToSmooth_automorphicKAction, hΨ, hΨ, hy']
    have hs : D.adelicFunctionEquiv (evaluate ℚ D.rationalGroupScheme (j w).val) ∈
        D.smoothFunctions :=
      D.finitePlotSmoothTransport_mem_smoothFunctions (j w)
    rw [hk]
    exact (D.realTranslation_eq_of_archimedeanCentralizer hD (hauto w).2.1 hs k₀ t ht).symm
  · obtain ⟨y, hy, hjy⟩ := hBj (D.finiteAdelicPointsContinuousEquiv.symm h) w
    refine ⟨y, hy, D.automorphicToSmooth_injective C ?_⟩
    have hjy' : D.finitePlotSmoothToSmooth (j y) = D.finiteTranslation h
        (D.finitePlotSmoothToSmooth (j w)) :=
      (congrArg D.finitePlotSmoothToSmooth hjy).trans (D.finitePlotSmoothToSmooth_ofFinite h _)
    rw [automorphicToSmooth_automorphicFiniteAction, hΨ, hΨ]
    exact hjy'
  · obtain ⟨-, -, y, -, hjy⟩ :=
      hUj (D.envelopingEquiv C hsmooth (UniversalEnvelopingAlgebra.ι ℂ x)) w
    refine ⟨y, D.automorphicToSmooth_injective C ?_⟩
    have hjy' : D.finitePlotSmoothToSmooth (j y) = D.smoothLie C x
        (D.finitePlotSmoothToSmooth (j w)) := by
      rw [congrArg D.finitePlotSmoothToSmooth hjy, finitePlotSmoothToSmooth_envelopingAction,
        envelopingAction_ι]
    rw [automorphicToSmooth_automorphicLie, hΨ, hΨ]
    exact hjy'

end Langlands.Shimura.CentralSimpleUnitaryData
