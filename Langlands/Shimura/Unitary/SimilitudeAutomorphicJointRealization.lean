import Langlands.Shimura.Unitary.SimilitudeAutomorphicIrreducibleComponent

/-! # Joint irreducibility and derivative transport in a similitude realization -/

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

/-- A realization of the finite vectors of a similitude summand together with its
canonical representatives, the transported actions, and the structure of its image. -/
structure JointAutomorphicFormsRealization
    (hG : IsConnectedReductive D.rationalGroupScheme)
    (K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme))
    {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))) where
  toForms : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicForms C
  injective : Function.Injective toForms
  automorphic : ∀ w, IsAutomorphicFunctionOn ℚ D.rationalGroupScheme hsmooth
        (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth)
        (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme)
        (D.infiniteArchimedeanCompact C) rho
        ((toForms w : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv) ∧
      IsLeftInvariantUnder ℚ D.rationalGroupScheme
        (canonicalRationalSubgroup ℚ D.rationalGroupScheme)
        ((toForms w : D.AdelicPoints → ℂ) ∘ D.adelicPointsContinuousEquiv)
  ae_eq : ∀ w, ((w.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) :
        CanonicalQuotient ℚ D.rationalGroupScheme → ℂ)
        =ᵐ[canonicalMeasure ℚ D.rationalGroupScheme] fun q =>
          (toForms w : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv q.out)
  compactTransport : ∀ (k : D.rationalInvolution.Points ℝ) (hk : k ∈ D.archimedeanCompact C) w,
      ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
        (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
          canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofInfinite ℚ _
            (D.infiniteAdelicPointsContinuousEquiv.symm k)) w.val ∧
        toForms y = D.automorphicKAction C ⟨k, hk.1⟩ (toForms w)
  finiteTransport : ∀ (h : D.rationalInvolution.FiniteAdelicPoints) w,
      ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
        (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
          canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofFinite ℚ _
            (D.finiteAdelicPointsContinuousEquiv.symm h)) w.val ∧
        toForms y = D.automorphicFiniteAction C h (toForms w)
  lieTransport :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    ∀ (X : InfiniteAdelicGroupPoints.smoothModel ℚ d) (x : D.complexLieAlgebra),
      D.complexAdelicLieEquiv C hsmooth x = (1 : ℂ) ⊗ₜ[ℝ] X → ∀ w,
      ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
        (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
          Langlands.Archimedean.lieDerivative 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
            ((canonicalL2BoundedRightAction hG).comp
              (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom) X w.val ∧
        toForms y = D.automorphicLie C x (toForms w)
  stable : Automorphic.PlaceComponent.IsStable (D.automorphicKAction C) (D.automorphicLie C)
    (LinearMap.range toForms)
  finiteStable : ∀ h, ∀ φ ∈ LinearMap.range toForms,
    D.automorphicFiniteAction C h φ ∈ LinearMap.range toForms
  levelAdmissible : ∀ U : Subgroup D.rationalInvolution.FiniteAdelicPoints,
    IsOpen (U : Set D.rationalInvolution.FiniteAdelicPoints) →
    Automorphic.PlaceComponent.IsAdmissible (D.compactKAction C) (levelFixed (LinearMap.range toForms) U)
  jointlyIrreducible : ∀ S : Submodule ℂ (D.automorphicForms C), S ≤ LinearMap.range toForms →
    Automorphic.PlaceComponent.IsStable (D.compactKAction C) (D.automorphicLie C) S →
    (∀ h, ∀ φ ∈ S, D.automorphicFiniteAction C h φ ∈ S) → S = ⊥ ∨ S = LinearMap.range toForms
  containsArchimedean : ∃ W : Submodule ℂ (D.automorphicForms C), W ≤ LinearMap.range toForms ∧
    Automorphic.PlaceComponent.IsIrreducible (D.automorphicKAction C) (D.automorphicLie C) W ∧
    Automorphic.PlaceComponent.IsAdmissible (D.automorphicKAction C) W

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite vectors of a closed irreducible similitude summand admit a realization
whose compact and Lie actions agree with the Hilbert-space actions. Its image is
jointly irreducible and compact-admissible at each open finite level, and contains
an irreducible admissible archimedean submodule. -/
theorem exists_jointAutomorphicFormsRealization (hD : D.IsDivision)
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
    Nonempty (D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V) := by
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
  exact ⟨⟨Ψ, hΨi, hauto, hae, hKc, hfin, hLie2, ⟨hMK, hMX⟩, hMf, hadm, hirr,
    W, hWM, hWi, hWa⟩⟩

end Langlands.Shimura.CentralSimpleUnitaryData
