import Langlands.Shimura.Unitary.SimilitudeAutomorphicRealization
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.Unitary.SimilitudeNoProperParabolic
import Langlands.Global.AdelicL2CuspidalJointAdmissibilityProof
import Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityProof
import Langlands.Automorphic.PlaceComponentDetection
import Langlands.Representation.Archimedean.SmoothVectorEnvelopingAction
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # An irreducible admissible `(𝔤, K_∞)`-submodule in a realized `L²` summand of `GG`

Let `D` be a division datum with Harris signature charts `C` under Harris's rank alternative,
and `V` an irreducible closed subrepresentation of `L²(A_G GG(ℚ) \ GG(𝔸))`. The Library
realizes the finite vectors of `V` as automorphic forms on `GG` (`Ψ`,
`exists_automorphicFormsRealization`). This module shows that the image of `Ψ` contains a
subspace `W` that is irreducible and admissible for the actions of `K_∞` and `𝔤_ℂ`
(`exists_isIrreducible_isAdmissible_automorphicFormsRealization`).

The steps are:

* a version of the realization recording the `L²` meaning of the Lie action
  (`exists_automorphicFormsRealization_lieDerivative`);
* an abstract criterion (`exists_isIrreducible_isAdmissible_of_le`): a nonzero subspace `M` of
  automorphic forms, stable under `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, on which `K_∞` acts through its
  compact part `K_c`, whose vectors fixed by an open subgroup of `GG(𝔸_f)` are `K_c`-admissible,
  and which is irreducible under `K_c`, `𝔤_ℂ` and `GG(𝔸_f)`, contains an irreducible admissible
  `(𝔤, K_∞)`-stable subspace. The proof detects stable subspaces by a single `K_c`-type
  (`PlaceComponent.freeSet`) and takes a subspace of minimal multiplicity
  (`PlaceComponent.exists_isIrreducible_isAdmissible`);
* the hypotheses for the image of `Ψ`: admissibility from the Library's joint admissibility of
  cuspidal `L²` summands (`adelicL2CuspidalJointAdmissibility`; every summand is cuspidal by
  `canonicalFullAEL2CuspidalSubmodule_eq_top`), irreducibility from the Library's algebraic
  irreducibility of their finite vectors (`adelicL2CuspidalAlgebraicIrreducibility`), and the
  action of `K_∞` through `K_c` from the invariance under positive real scalars.

See `SimilitudeAutomorphicIrreducibleComponent.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff Matrix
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

/-! ### The realization with the `L²` Lie derivatives -/

set_option maxHeartbeats 3000000 in
/-- **Finite `L²` vectors as automorphic forms, with Lie derivatives.** The realization of
`exists_automorphicFormsRealization`, together with the `L²` meaning of the Lie action: for
every tangent vector `X` of `GG(𝔸_{ℚ,∞})` at `1` and every finite vector `w`, the Lie derivative
of `w` in `L²` along `X` is a finite vector `y` with `Ψ y = R(x) Ψ w`, where `x ∈ 𝔤_ℂ`
corresponds to `1 ⊗ X` under `complexAdelicLieEquiv`. -/
theorem exists_automorphicFormsRealization_lieDerivative (hD : D.IsDivision)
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
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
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
      (∀ (x : D.complexLieAlgebra) w, ∃ y, Ψ y = D.automorphicLie C x (Ψ w)) ∧
      (∀ (X : InfiniteAdelicGroupPoints.smoothModel ℚ d) (x : D.complexLieAlgebra),
        D.complexAdelicLieEquiv C hsmooth x = (1 : ℂ) ⊗ₜ[ℝ] X → ∀ w,
        ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
          (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            Langlands.Archimedean.lieDerivative 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
              ((canonicalL2BoundedRightAction hG).comp
                (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom) X w.val ∧
          Ψ y = D.automorphicLie C x (Ψ w)) := by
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
    fun h w => ?_, fun x w => ?_, fun X x hx w => ?_⟩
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
  · obtain ⟨w', hw', y, hy, hjy⟩ :=
      hUj (D.envelopingEquiv C hsmooth (UniversalEnvelopingAlgebra.ι ℂ x)) w
    refine ⟨y, ?_, D.automorphicToSmooth_injective C ?_⟩
    · let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
      let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
      let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
      let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
        (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
      have hlie := Langlands.Archimedean.SmoothVectorEnveloping.envelopingAction_ι_tmul
        (π := (canonicalL2BoundedRightAction hG).comp
          (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)
        (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) (1 : ℂ) X w'
      rw [one_smul] at hlie
      rw [hy, D.envelopingEquiv_ι C hsmooth x, hx]
      exact hlie.trans (congrArg _ hw')
    have hjy' : D.finitePlotSmoothToSmooth (j y) = D.smoothLie C x
        (D.finitePlotSmoothToSmooth (j w)) := by
      rw [congrArg D.finitePlotSmoothToSmooth hjy, finitePlotSmoothToSmooth_envelopingAction,
        envelopingAction_ι]
    rw [automorphicToSmooth_automorphicLie, hΨ, hΨ]
    exact hjy'

/-! ### The compact part of `K_∞` on automorphic forms -/

omit [IsScalarTower ℚ K A] in
@[simp] theorem automorphicFiniteAction_apply_coe (h : D.rationalInvolution.FiniteAdelicPoints)
    (φ : D.automorphicForms C) (p : D.AdelicPoints) :
    ((D.automorphicFiniteAction C h φ : D.automorphicForms C) : D.AdelicPoints → ℂ) p =
      (φ : D.AdelicPoints → ℂ) (p.1, p.2 * h) :=
  D.finiteTranslation_apply_coe h (D.automorphicToSmooth C φ) p

omit [IsScalarTower ℚ K A] in
/-- Every automorphic form is fixed by an open subgroup of `GG(𝔸_f)`. -/
theorem exists_isOpen_automorphicFiniteAction_eq (φ : D.automorphicForms C) :
    ∃ U : Subgroup D.rationalInvolution.FiniteAdelicPoints,
      IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints) ∧
        ∀ u ∈ U, D.automorphicFiniteAction C u φ = φ := by
  obtain ⟨-, ⟨L, hL⟩, -, -⟩ :=
    (D.mem_smoothAutomorphicForms_iff C _).mp (D.automorphicToSmooth_mem C φ)
  refine ⟨L.subgroup, L.openSubgroup.isOpen, fun u hu => Subtype.ext (funext fun p => ?_)⟩
  rw [automorphicFiniteAction_apply_coe]
  exact hL u hu p

/-- The compact part `K_c = K_∞ ∩ ker ν` of `K_∞` acting on automorphic forms. -/
def compactKAction : Representation ℂ (D.archimedeanCompact C) (D.automorphicForms C) :=
  (D.automorphicKAction C).comp (Subgroup.inclusion fun _ hk => hk.1)

omit [IsScalarTower ℚ K A] in
theorem compactKAction_apply (k : D.archimedeanCompact C) (φ : D.automorphicForms C) :
    D.compactKAction C k φ = D.automorphicKAction C ⟨k, k.2.1⟩ φ :=
  rfl

omit [IsScalarTower ℚ K A] in
/-- Linear forms of `K_∞`-orbits of automorphic forms are continuous. -/
theorem continuous_automorphicKAction (φ : D.automorphicForms C)
    (ℓ : D.automorphicForms C →ₗ[ℂ] ℂ) :
    Continuous fun k : D.archimedeanCentralizer C => ℓ (D.automorphicKAction C k φ) := by
  let S := FiniteVectors.orbitSpan (D.automorphicKAction C) φ
  have : Module.Finite ℂ S := D.isFiniteVector_automorphicKAction C φ
  obtain ⟨t, L, hL⟩ := exists_finset_linearMap_eq (M := D.automorphicForms C)
    (D.automorphicEvaluation C) (D.automorphicEvaluation_injective C) S ℓ
  have heq : (fun k : D.archimedeanCentralizer C => ℓ (D.automorphicKAction C k φ)) =
      fun k => L (finsetEvaluation (D.automorphicEvaluation C) t (D.automorphicKAction C k φ)) :=
    funext fun k => hL _ (FiniteVectors.action_mem_orbitSpan _ k φ)
  rw [heq]
  exact (LinearMap.continuous_of_finiteDimensional L).comp
    (continuous_pi fun p => D.continuous_automorphicKAction_apply C φ p.1)

omit [IsScalarTower ℚ K A] in
omit [IsScalarTower ℚ K A] in
theorem isLocallyFinite_compactKAction :
    Automorphic.PlaceComponent.IsLocallyFinite (D.compactKAction C) := by
  intro φ
  have : Module.Finite ℂ (FiniteVectors.orbitSpan (D.automorphicKAction C) φ) :=
    D.isFiniteVector_automorphicKAction C φ
  exact ⟨FiniteVectors.orbitSpan (D.automorphicKAction C) φ, this,
    FiniteVectors.self_mem_orbitSpan _ φ, fun k _ hy =>
      (FiniteVectors.orbitSubrepresentation (D.automorphicKAction C) φ).apply_mem_toSubmodule
        _ hy⟩

omit [IsScalarTower ℚ K A] in
theorem isWeaklyContinuous_compactKAction :
    Automorphic.PlaceComponent.IsWeaklyContinuous (D.compactKAction C) := fun ℓ φ =>
  (D.continuous_automorphicKAction C φ ℓ).comp
    (continuous_subtype_val.subtype_mk fun k : D.archimedeanCompact C => k.2.1)

/-! ### Fixed vectors under an open subgroup of `GG(𝔸_f)` -/

variable {D C} in
/-- The vectors of `M` fixed by every `u ∈ U ≤ GG(𝔸_f)`. -/
def levelFixed (M : Submodule ℂ (D.automorphicForms C))
    (U : Subgroup D.rationalInvolution.FiniteAdelicPoints) :
    Submodule ℂ (D.automorphicForms C) where
  carrier := {φ | φ ∈ M ∧ ∀ u ∈ U, D.automorphicFiniteAction C u φ = φ}
  add_mem' := fun {a b} ha hb =>
    ⟨M.add_mem ha.1 hb.1, fun u hu => by rw [map_add, ha.2 u hu, hb.2 u hu]⟩
  zero_mem' := ⟨M.zero_mem, fun _ _ => map_zero _⟩
  smul_mem' := fun c φ hφ => ⟨M.smul_mem c hφ.1, fun u hu => by rw [map_smul, hφ.2 u hu]⟩

omit [IsScalarTower ℚ K A] in
theorem levelFixed_le (M : Submodule ℂ (D.automorphicForms C))
    (U : Subgroup D.rationalInvolution.FiniteAdelicPoints) : levelFixed M U ≤ M :=
  fun _ hφ => hφ.1

omit [IsScalarTower ℚ K A] in
theorem automorphicFiniteAction_compactKAction (h : D.rationalInvolution.FiniteAdelicPoints)
    (k : D.archimedeanCompact C) (φ : D.automorphicForms C) :
    D.automorphicFiniteAction C h (D.compactKAction C k φ) =
      D.compactKAction C k (D.automorphicFiniteAction C h φ) :=
  LinearMap.congr_fun (D.automorphicFiniteAction_automorphicKAction C h ⟨k, k.2.1⟩) φ

omit [IsScalarTower ℚ K A] in
theorem automorphicFiniteAction_automorphicLie_apply
    (h : D.rationalInvolution.FiniteAdelicPoints) (x : D.complexLieAlgebra)
    (φ : D.automorphicForms C) :
    D.automorphicFiniteAction C h (D.automorphicLie C x φ) =
      D.automorphicLie C x (D.automorphicFiniteAction C h φ) :=
  LinearMap.congr_fun (D.automorphicFiniteAction_automorphicLie C h x) φ

omit [IsScalarTower ℚ K A] in
variable {D C} in
theorem isStable_levelFixed {M : Submodule ℂ (D.automorphicForms C)}
    (hM : Automorphic.PlaceComponent.IsStable (D.compactKAction C) (D.automorphicLie C) M)
    (U : Subgroup D.rationalInvolution.FiniteAdelicPoints) :
    Automorphic.PlaceComponent.IsStable (D.compactKAction C) (D.automorphicLie C)
      (levelFixed M U) := by
  refine ⟨fun k φ hφ => ⟨hM.1 k φ hφ.1, fun u hu => ?_⟩,
    fun x φ hφ => ⟨hM.2 x φ hφ.1, fun u hu => ?_⟩⟩
  · rw [automorphicFiniteAction_compactKAction, hφ.2 u hu]
  · rw [automorphicFiniteAction_automorphicLie_apply, hφ.2 u hu]

/-! ### An irreducible admissible component -/

omit [IsScalarTower ℚ K A] in
set_option backward.isDefEq.respectTransparency false in
/-- **Irreducible admissible components from algebraic irreducibility.** Let `M` be a nonzero
subspace of automorphic forms stable under `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, on which every element of
`K_∞` acts as an element of its compact part `K_c`, whose `U`-fixed vectors are `K_c`-admissible
for every open `U ≤ GG(𝔸_f)`, and which has no nonzero proper subspace stable under `K_c`,
`𝔤_ℂ` and `GG(𝔸_f)`. Then `M` contains an irreducible admissible `(𝔤, K_∞)`-stable subspace. -/
theorem exists_isIrreducible_isAdmissible_of_le (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    {M : Submodule ℂ (D.automorphicForms C)} (hM0 : M ≠ ⊥)
    (hMK : ∀ (k : D.archimedeanCentralizer C), ∀ φ ∈ M, D.automorphicKAction C k φ ∈ M)
    (hMX : ∀ (x : D.complexLieAlgebra), ∀ φ ∈ M, D.automorphicLie C x φ ∈ M)
    (hMf : ∀ (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ M,
      D.automorphicFiniteAction C h φ ∈ M)
    (hscal : ∀ k : D.archimedeanCentralizer C, ∃ k₀ : D.archimedeanCompact C, ∀ φ ∈ M,
      D.automorphicKAction C k φ = D.compactKAction C k₀ φ)
    (hadm : ∀ U : Subgroup D.rationalInvolution.FiniteAdelicPoints,
      IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints) →
        Automorphic.PlaceComponent.IsAdmissible (D.compactKAction C) (levelFixed M U))
    (hirr : ∀ N : Submodule ℂ (D.automorphicForms C), N ≤ M →
      Automorphic.PlaceComponent.IsStable (D.compactKAction C) (D.automorphicLie C) N →
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ N,
        D.automorphicFiniteAction C h φ ∈ N) → N = ⊥ ∨ N = M) :
    ∃ W : Submodule ℂ (D.automorphicForms C), W ≤ M ∧
      Automorphic.PlaceComponent.IsIrreducible (D.automorphicKAction C) (D.automorphicLie C) W ∧
      Automorphic.PlaceComponent.IsAdmissible (D.automorphicKAction C) W := by
  classical
  have : Module.Finite ℚ A := D.finite_rat
  have : CompactSpace (D.archimedeanCompact C) :=
    isCompact_iff_compactSpace.mp (D.archimedeanCompact_isMaximalCompact C hr).1
  let κ := D.compactKAction C
  let π := D.automorphicLie C
  have hfin := D.isLocallyFinite_compactKAction C
  have hweak := D.isWeaklyContinuous_compactKAction C
  have hMs : Automorphic.PlaceComponent.IsStable κ π M :=
    ⟨fun k φ hφ => hMK _ φ hφ, hMX⟩
  obtain ⟨x₀, hx₀M, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  obtain ⟨U, hU, hUx₀⟩ := D.exists_isOpen_automorphicFiniteAction_eq C x₀
  obtain ⟨d, τ, hτ, hx₀τ⟩ :=
    Automorphic.PlaceComponent.exists_not_mem_freeSet (π := π) hfin hweak hx₀
  -- the free vectors of `M` form a subspace stable under everything; it misses `x₀`
  let F := Automorphic.PlaceComponent.freeSet π hfin hweak τ ⊓ M
  have hF : F = ⊥ := by
    rcases hirr F inf_le_right
        ⟨fun k φ hφ => ⟨Automorphic.PlaceComponent.freeSet_compact k hφ.1, hMs.1 k φ hφ.2⟩,
          fun x φ hφ => ⟨Automorphic.PlaceComponent.freeSet_lie x hφ.1, hMs.2 x φ hφ.2⟩⟩
        (fun h φ hφ => ⟨Automorphic.PlaceComponent.freeSet_map (D.automorphicFiniteAction C h)
          (fun k ψ => D.automorphicFiniteAction_compactKAction C h k ψ)
          (fun x ψ => D.automorphicFiniteAction_automorphicLie_apply C h x ψ) hφ.1,
          hMf h φ hφ.2⟩) with h | h
    · exact h
    · exact absurd (h.symm ▸ hx₀M : x₀ ∈ F).1 hx₀τ
  have hdet : ∀ N : Submodule ℂ (D.automorphicForms C), N ≤ levelFixed M U →
      Automorphic.PlaceComponent.IsStable κ π N → N ≠ ⊥ →
        Automorphic.PlaceComponent.intertwiners κ N d τ ≠ ⊥ := by
    intro N hNU hNs hN0 hbot
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    apply hx0
    have hxF : x ∈ F :=
      ⟨Automorphic.PlaceComponent.free_mono κ (Automorphic.PlaceComponent.hull_le κ π hNs hxN)
        τ hbot, (hNU hxN).1⟩
    rw [hF] at hxF
    exact (Submodule.mem_bot ℂ).mp hxF
  have hUs := isStable_levelFixed hMs U
  have hU0 : levelFixed M U ≠ ⊥ := by
    intro h
    apply hx₀
    have : x₀ ∈ levelFixed M U := ⟨hx₀M, hUx₀⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).mp this
  obtain ⟨W, hWU, hWi, hWa⟩ :=
    Automorphic.PlaceComponent.exists_isIrreducible_isAdmissible κ π hUs (hadm U hU) hU0 τ hτ hdet
  have hWM : W ≤ M := hWU.trans (levelFixed_le D C M U)
  have hWK : ∀ (k : D.archimedeanCentralizer C), ∀ φ ∈ W, D.automorphicKAction C k φ ∈ W := by
    intro k φ hφ
    obtain ⟨k₀, hk₀⟩ := hscal k
    rw [hk₀ φ (hWM hφ)]
    exact hWi.2.1.1 k₀ φ hφ
  refine ⟨W, hWM, ⟨hWi.1, ⟨hWK, hWi.2.1.2⟩, fun W' hW'W hW's => hWi.2.2 W' hW'W
    ⟨fun k φ hφ => hW's.1 ⟨k, k.2.1⟩ φ hφ, hW's.2⟩⟩, ?_⟩
  intro m σ hσ
  let σc : D.archimedeanCompact C →* Matrix (Fin m) (Fin m) ℂ :=
    σ.comp (Subgroup.inclusion fun _ hk => hk.1)
  have hσc : Continuous σc :=
    hσ.comp (continuous_subtype_val.subtype_mk fun k : D.archimedeanCompact C => k.2.1)
  have hfd := hWa m σc hσc
  have hle : Automorphic.PlaceComponent.intertwiners (D.automorphicKAction C) W m σ ≤
      Automorphic.PlaceComponent.intertwiners κ W m σc := fun T hT =>
    (Automorphic.PlaceComponent.mem_intertwiners _ _ _ _ _).mpr
      ⟨((Automorphic.PlaceComponent.mem_intertwiners _ _ _ _ _).mp hT).1, fun k x =>
        ((Automorphic.PlaceComponent.mem_intertwiners _ _ _ _ _).mp hT).2 ⟨k, k.2.1⟩ x⟩
  exact Submodule.finiteDimensional_of_le (K := ℂ) (V := (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) hle

/-! ### The component inside a realized `L²` summand -/

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **An irreducible admissible `(𝔤, K_∞)`-module in an irreducible `L²` summand.** In the
setting of `exists_automorphicFormsRealization`, with `rho` of positive size, the realization
`Ψ` of the finite vectors of `V` can be chosen so that its image `M` (stable under `K_∞`, `𝔤_ℂ`
and `GG(𝔸_f)`) contains a subspace `W` that is irreducible and admissible for `K_∞` and
`𝔤_ℂ`. -/
theorem exists_isIrreducible_isAdmissible_automorphicFormsRealization (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (hG : IsConnectedReductive D.rationalGroupScheme)
    (K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme))
    (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
    (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
      D.infiniteArchimedeanCompact C)
    {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N)) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V) :
    ∃ (Ψ : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicForms C)
      (W : Submodule ℂ (D.automorphicForms C)),
      Function.Injective Ψ ∧
      (∀ w, ((w.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) :
          CanonicalQuotient ℚ D.rationalGroupScheme → ℂ)
          =ᵐ[canonicalMeasure ℚ D.rationalGroupScheme] fun q =>
            (Ψ w : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv q.out)) ∧
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints) w,
        ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
          (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofFinite ℚ _
              (D.finiteAdelicPointsContinuousEquiv.symm h)) w.val ∧
          Ψ y = D.automorphicFiniteAction C h (Ψ w)) ∧
      (∀ (k : D.archimedeanCentralizer C), ∀ φ ∈ LinearMap.range Ψ,
        D.automorphicKAction C k φ ∈ LinearMap.range Ψ) ∧
      (∀ (x : D.complexLieAlgebra), ∀ φ ∈ LinearMap.range Ψ,
        D.automorphicLie C x φ ∈ LinearMap.range Ψ) ∧
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ LinearMap.range Ψ,
        D.automorphicFiniteAction C h φ ∈ LinearMap.range Ψ) ∧
      W ≤ LinearMap.range Ψ ∧
      Automorphic.PlaceComponent.IsIrreducible (D.automorphicKAction C) (D.automorphicLie C) W ∧
      Automorphic.PlaceComponent.IsAdmissible (D.automorphicKAction C) W := by
  classical
  obtain ⟨Ψ, hΨi, hauto, hae, hKc, hKinf, hfin, hLie, hLie2⟩ :=
    D.exists_automorphicFormsRealization_lieDerivative C hD hr hG K₀ hK₀ hK₀inf rho hrho hsmooth
      V hV
  let Fn := V ⊓ canonicalL2FiniteSubmodule hG K₀
  let M := LinearMap.range Ψ
  let R := canonicalL2BoundedRightAction hG
  let e := LinearEquiv.ofInjective Ψ hΨi
  have hpre (φ : M) : Ψ (e.symm φ) = φ := congrArg Subtype.val (e.apply_symm_apply φ)
  have hMK : ∀ (k : D.archimedeanCentralizer C), ∀ φ ∈ M, D.automorphicKAction C k φ ∈ M := by
    rintro k _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := hKinf k w
    exact ⟨y, hy⟩
  have hMX : ∀ (x : D.complexLieAlgebra), ∀ φ ∈ M, D.automorphicLie C x φ ∈ M := by
    rintro x _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := hLie x w
    exact ⟨y, hy⟩
  have hMf : ∀ (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ M,
      D.automorphicFiniteAction C h φ ∈ M := by
    rintro h _ ⟨w, rfl⟩
    obtain ⟨y, -, hy⟩ := hfin h w
    exact ⟨y, hy⟩
  -- the finite vectors of `V` are nonzero
  have hClose : Fn.topologicalClosure = V := by
    apply le_antisymm (Submodule.topologicalClosure_minimal _ inf_le_left hV.1)
    have hDense := subset_closure_canonicalL2FiniteVectors hG hK₀.1 hV.1 hV.2.2.1
    intro x hx
    change x ∈ closure (↑Fn : Set (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
    have hSet : (↑Fn : Set (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))) =
        {y | y ∈ V ∧ IsCanonicalL2FiniteVector hG K₀ y} :=
      Set.ext fun y => and_congr_right fun _ => mem_canonicalL2FiniteSubmodule hG K₀ y
    rw [hSet]
    exact hDense hx
  have hFn0 : Fn ≠ ⊥ := by
    intro hBot
    apply hV.2.1
    rw [← hClose, hBot, isClosed_singleton.submodule_topologicalClosure_eq
      (s := (⊥ : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))))]
  have hM0 : M ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFn0
    intro hbot
    apply hw0
    have h1 : Ψ ⟨w, hw⟩ ∈ M := ⟨⟨w, hw⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1
    have h2 : (⟨w, hw⟩ : Fn) = 0 := hΨi (h1.trans (map_zero Ψ).symm)
    exact congrArg Subtype.val h2
  -- positive real scalars act trivially on `M`
  have hscal : ∀ k : D.archimedeanCentralizer C, ∃ k₀ : D.archimedeanCompact C, ∀ φ ∈ M,
      D.automorphicKAction C k φ = D.compactKAction C k₀ φ := by
    intro k
    obtain ⟨k₀, hk₀, t, ht, hk⟩ := D.exists_archimedeanCompact_mul_realScalar C hr k.2
    refine ⟨⟨k₀, hk₀⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    apply Subtype.ext
    funext p
    rw [automorphicKAction_apply_coe, compactKAction_apply, automorphicKAction_apply_coe]
    change (Ψ w : D.AdelicPoints → ℂ) (p.1 * (k : D.rationalInvolution.Points ℝ), p.2) =
      (Ψ w : D.AdelicPoints → ℂ) (p.1 * k₀, p.2)
    rw [hk, ← mul_assoc]
    exact D.apply_mul_realScalar_eq_of_isLeftInvariantUnder hD (hauto w).2 t ht (p.1 * k₀, p.2)
  -- the archimedean compact subgroup of the group scheme acts through `K_c`
  let Kinf := K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
  have hKinfc (k : Kinf) : D.infiniteAdelicPointsContinuousEquiv k.1 ∈ D.archimedeanCompact C := by
    have hk : k.1 ∈ D.infiniteArchimedeanCompact C := hK₀inf ▸ k.2
    exact hk
  have hR_inf (k : Kinf) (w : Fn) : ∃ y : Fn, (y : Lp ℂ 2 _) = R (AdelicGroupPoints.ofInfinite ℚ _
      k.1) w ∧ Ψ y = D.compactKAction C ⟨_, hKinfc k⟩ (Ψ w) := by
    obtain ⟨y, hy, hΨy⟩ := hKc _ (hKinfc k) w
    refine ⟨y, ?_, hΨy⟩
    rw [hy, ContinuousMulEquiv.symm_apply_apply]
  have hR_fin (l : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) (w : Fn) :
      ∃ y : Fn, (y : Lp ℂ 2 _) = R (AdelicGroupPoints.ofFinite ℚ _ l) w ∧
        Ψ y = D.automorphicFiniteAction C (D.finiteAdelicPointsContinuousEquiv l) (Ψ w) := by
    obtain ⟨y, hy, hΨy⟩ := hfin (D.finiteAdelicPointsContinuousEquiv l) w
    refine ⟨y, ?_, hΨy⟩
    rw [hy, ContinuousMulEquiv.symm_apply_apply]
  have hVc : V ≤ canonicalFullAEL2CuspidalSubmodule ℚ D.rationalGroupScheme
      centralSplitTorusCharacter parabolicDynamic.{0} hG := by
    rw [D.canonicalFullAEL2CuspidalSubmodule_eq_top hD parabolicDynamic.{0} hG]
    exact le_top
  -- admissibility of the fixed vectors under open subgroups of `GG(𝔸_f)`
  have hadm : ∀ U : Subgroup D.rationalInvolution.FiniteAdelicPoints,
      IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints) →
        Automorphic.PlaceComponent.IsAdmissible (D.compactKAction C) (levelFixed M U) := by
    intro U hU m τ _
    let Lf : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
      U.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
    have hLf : IsOpen (Lf : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)) :=
      hU.preimage D.finiteAdelicPointsContinuousEquiv.continuous
    let incl : Kinf →* D.archimedeanCompact C :=
      (D.infiniteAdelicPointsContinuousEquiv.toMonoidHom.comp Kinf.subtype).codRestrict
        (D.archimedeanCompact C) hKinfc
    obtain ⟨Aj, hAfin, hAmem⟩ := adelicL2CuspidalJointAdmissibility ℚ D.rationalGroupScheme
      parabolicDynamic.{0} hG K₀ hK₀ rho hN hrho hsmooth V hV hVc Lf hLf m (τ.comp incl)
    let I := Automorphic.PlaceComponent.intertwiners (D.compactKAction C) (levelFixed M U) m τ
    have hI (T : I) := (Automorphic.PlaceComponent.mem_intertwiners _ _ _ _ _).mp T.2
    let col (i : Fin m) : I →ₗ[ℂ] M :=
      LinearMap.codRestrict M ((LinearMap.applyₗ (Pi.single i (1 : ℂ))).comp I.subtype)
        fun T => ((hI T).1 _).1
    let Θ : I →ₗ[ℂ] (Fin m → Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) :=
      LinearMap.pi fun i => Fn.subtype.comp (e.symm.toLinearMap.comp (col i))
    have hΘ (T : I) (i : Fin m) :
        Ψ (e.symm (col i T)) = (T : (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) (Pi.single i 1) :=
      hpre _
    have hΘi : Function.Injective Θ := by
      intro T T' h
      apply Subtype.ext
      apply (Pi.basisFun ℂ (Fin m)).ext
      intro i
      have h1 : e.symm (col i T) = e.symm (col i T') := Subtype.ext (congrFun h i)
      have h2 := congrArg Ψ h1
      rw [hΘ, hΘ] at h2
      rw [Pi.basisFun_apply]
      exact h2
    have hΘA (T : I) : Θ T ∈ Aj := by
      refine (hAmem (Θ T)).mpr ⟨fun i => (e.symm (col i T)).2.1, fun l hl i => ?_, fun k i => ?_⟩
      · obtain ⟨y, hy, hΨy⟩ := hR_fin l (e.symm (col i T))
        have hfix : D.automorphicFiniteAction C (D.finiteAdelicPointsContinuousEquiv l)
            ((T : (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) (Pi.single i 1)) =
            (T : (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) (Pi.single i 1) :=
          ((hI T).1 (Pi.single i 1)).2 _ hl
        rw [hΘ, hfix, ← hΘ] at hΨy
        rw [hΨi hΨy] at hy
        exact hy.symm
      · obtain ⟨y, hy, hΨy⟩ := hR_inf k (e.symm (col i T))
        have hT := (hI T).2 ⟨_, hKinfc k⟩ (Pi.single i 1)
        have hsum : ∀ v : Fin m → ℂ, (T : (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) v =
            ∑ j, v j • (T : (Fin m → ℂ) →ₗ[ℂ] D.automorphicForms C) (Pi.single j 1) := by
          intro v
          conv_lhs => rw [← (Pi.basisFun ℂ (Fin m)).sum_repr v]
          simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply]
        rw [hΘ, ← hT, hsum, Matrix.mulVec_single_one] at hΨy
        have hy' : y = ∑ j, (τ ⟨_, hKinfc k⟩) j i • e.symm (col j T) := by
          apply hΨi
          rw [hΨy, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, hΘ]
          rfl
        have hR : R (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme k.1)
            ((e.symm (col i T) : Fn) : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            ((∑ j, (τ ⟨_, hKinfc k⟩) j i • e.symm (col j T) : Fn) :
              Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) := by
          rw [← hy', hy]
        refine hR.trans ?_
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul]
        rfl
    have : IsNoetherian ℂ Aj := IsNoetherian.iff_fg.mpr hAfin
    exact Module.Finite.of_injective (Θ.codRestrict Aj hΘA)
      fun a b h => hΘi (congrArg Subtype.val h)
  -- algebraic irreducibility
  have hirr : ∀ N' : Submodule ℂ (D.automorphicForms C), N' ≤ M →
      Automorphic.PlaceComponent.IsStable (D.compactKAction C) (D.automorphicLie C) N' →
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ N',
        D.automorphicFiniteAction C h φ ∈ N') → N' = ⊥ ∨ N' = M := by
    intro N' hN'M hN's hN'f
    let P := (N'.comap Ψ).map Fn.subtype
    have hP : P ≤ Fn := Submodule.map_subtype_le _ _
    rcases adelicL2CuspidalAlgebraicIrreducibility ℚ D.rationalGroupScheme parabolicDynamic.{0}
        hG K₀ hK₀ rho hN hrho hsmooth V hV hVc P hP
        (by
          rintro k _ ⟨w, hw, rfl⟩
          obtain ⟨y, hy, hΨy⟩ := hR_inf k w
          refine ⟨y, ?_, hy⟩
          change Ψ y ∈ N'
          rw [hΨy]
          exact hN's.1 _ _ hw)
        (by
          rintro l _ ⟨w, hw, rfl⟩
          obtain ⟨y, hy, hΨy⟩ := hR_fin l w
          refine ⟨y, ?_, hy⟩
          change Ψ y ∈ N'
          rw [hΨy]
          exact hN'f _ _ hw)
        (by
          let := fun v : NumberField.InfinitePlace ℚ =>
            InfinitePlaceGroupPoints.completionRCLike ℚ v
          let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
          let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
          let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
            (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
            LieGroup.of_le (n := ∞) (by simp)
          rintro X _ ⟨w, hw, rfl⟩
          let x := (D.complexAdelicLieEquiv C hsmooth).symm ((1 : ℂ) ⊗ₜ[ℝ] X)
          have hx : D.complexAdelicLieEquiv C hsmooth x = (1 : ℂ) ⊗ₜ[ℝ] X :=
            LieEquiv.apply_symm_apply _ _
          obtain ⟨y, hy, hΨy⟩ := hLie2 X x hx w
          refine ⟨y, ?_, hy⟩
          change Ψ y ∈ N'
          rw [hΨy]
          exact hN's.2 _ _ hw) with h | h
    · left
      rw [eq_bot_iff]
      intro φ hφ
      obtain ⟨w, rfl⟩ := hN'M hφ
      have hw : (w : Lp ℂ 2 _) ∈ P := ⟨w, hφ, rfl⟩
      rw [h, Submodule.mem_bot] at hw
      have hw0 : w = 0 := Subtype.ext hw
      rw [hw0, map_zero]
      exact Submodule.zero_mem _
    · right
      refine le_antisymm hN'M ?_
      rintro _ ⟨w, rfl⟩
      have hw : (w : Lp ℂ 2 _) ∈ P := by
        rw [h]
        exact w.2
      obtain ⟨w', hw', hww'⟩ := hw
      have : w' = w := Subtype.ext hww'
      rw [← this]
      exact hw'
  obtain ⟨W, hWM, hWi, hWa⟩ := D.exists_isIrreducible_isAdmissible_of_le C hr hM0 hMK hMX hMf
    hscal hadm hirr
  exact ⟨Ψ, W, hΨi, hae, hfin, hMK, hMX, hMf, hWM, hWi, hWa⟩

end Langlands.Shimura.CentralSimpleUnitaryData
