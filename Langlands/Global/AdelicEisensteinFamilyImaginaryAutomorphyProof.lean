import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicStandardEisensteinCombinationGrowth
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

/-! # Automorphy of continued Eisenstein families at points of holomorphy

A finite family `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` of standard Eisenstein series with entire
coefficients, continued pointwise to its domain of holomorphy `DE`, is an automorphic form at
every point of `DE`; in particular at the imaginary points of `DE`
(`EisensteinFamilyImaginaryAutomorphyStatement`).

* `EisensteinJet.exists_weaklyHolomorphicGrowthLift_of_holomorphicCombination`: near a point of
  holomorphy, a holomorphic combination of sections with local Fréchet meromorphic presentations
  has a weakly holomorphic lift to one uniform-growth space.
* `isAutomorphicFunctionOn_of_weaklyHolomorphic_of_mem_closure`: a weakly holomorphic
  uniform-growth curve whose values are automorphic on an open set accumulating at a point is
  automorphic at that point.
* `standardEisensteinFamily_isAutomorphicFunctionOn`: automorphy at every point of `DE`.
* `eisensteinFamilyImaginaryAutomorphy`: the target statement. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Metric Set
open scoped CategoryTheory.MonObj Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.EisensteinJet

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "Growth[" R "," L "]" =>
  UniformGrowthFrechetSpace F G rho hsmooth hcalc hN hrho R L
local notation "Y" => AdelicGroupPoints F G → ℂ
local notation "value[" R "," L "]" =>
  UniformGrowthFrechetSpace.toFun F G rho hsmooth hcalc hN hrho R L

variable {X : Type*} [NormedAddCommGroup X] {k : ℕ}

/-- A holomorphic combination of sections with local Fréchet meromorphic presentations
has a weakly holomorphic Fréchet lift near every point of its scalar holomorphy domain. -/
theorem exists_weaklyHolomorphicGrowthLift_of_holomorphicCombination [NormedSpace ℂ X]
    [FiniteDimensional ℂ X]
    (f : Fin k → X → Y) (b : Fin k → X → ℂ) (Φ : X → Y)
    {O U : Set X} (hO : IsOpen O) (hU : Dense U)
    (hb : ∀ j, DifferentiableOn ℂ (b j) O)
    (hΦ : ∀ y, DifferentiableOn ℂ (fun t => Φ t y) O)
    (hEq : ∀ t ∈ O ∩ U, Φ t = continuedLinearCombination f t (fun j => b j t))
    (z : X) (hz : z ∈ O)
    (hlocal : ∀ j, ∃ B : TopologicalSpace.Opens X, z ∈ B ∧
      ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
        IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∃ (v : B → Growth[R, L]) (D : Set B),
          IsMeromorphicOn 𝓘(ℂ, X) v D ∧ ∀ t ∈ D, value[R, L] (v t) = f j t.val) :
    ∃ (W : Set X) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ v : X → Growth[R, L],
        (∀ test : Growth[R, L] →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => test (v t)) W) ∧
        ∀ t ∈ W, value[R, L] (v t) = Φ t := by
  classical
  choose B hzB R L hL v D hv hvF using hlocal
  obtain ⟨r, hr, S, M, hMo, a, J, V, ha, hJ, hVo, _, hcl, hV⟩ :=
    exists_common_normalization_of_meromorphic F G rho hsmooth hcalc hN hrho
      z B hzB R L hL v D hv f hvF
  let W := ball z r ∩ O
  have hWo : IsOpen W := isOpen_ball.inter hO
  have hzW : z ∈ W := ⟨mem_ball_self hr, hz⟩
  let num (t : X) := J t (fun j => b j t)
  have hnum (test : Growth[S, M] →L[ℂ] ℂ) :
      DifferentiableOn ℂ (fun t => test (num t)) W := by
    have hsum (t : X) : ∑ j, b j t • (Pi.single j 1 : Fin k → ℂ) = (fun j => b j t) := by
      ext j
      simp [Pi.single_apply]
    have htest : (fun t => test (num t)) =
        fun t => ∑ j, b j t * test (J t (Pi.single j 1)) := by
      funext t
      unfold num
      rw [← hsum t]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [htest]
    exact DifferentiableOn.fun_sum fun j _ =>
      ((hb j).mono inter_subset_right).fun_mul ((hJ _ test).mono inter_subset_left)
  have hclVU : closure V ⊆ closure (V ∩ U) :=
    closure_minimal (fun t ht => hVo.inter_closure ⟨ht, hU t⟩) isClosed_closure
  have heq : ∀ t ∈ W, ∀ y, value[S, M] (num t) y = a t * Φ t y := by
    intro t ht y
    have hLeft : ContinuousOn (fun s => value[S, M] (num s) y) W :=
      (hnum (UniformGrowthFrechetSpace.evaluation F G rho hsmooth hcalc hN hrho S M y)).continuousOn
    have hRight := ((ha.mono (inter_subset_left : W ⊆ ball z r)).fun_mul
      ((hΦ y).mono (inter_subset_right : W ⊆ O))).continuousOn
    refine EqOn.of_subset_closure ?_ hLeft hRight inter_subset_left
      (fun s hs => hWo.inter_closure ⟨hs, hclVU (hcl hs.1)⟩) ht
    intro s hs
    have h := congrFun ((hV s hs.2.1).2.2 (fun j => b j s)) y
    rw [← hEq s ⟨hs.1.2, hs.2.2⟩, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hane : ¬ a =ᶠ[𝓝 z] 0 := by
    intro ha0
    obtain ⟨t, ht0, htV⟩ := mem_closure_iff_nhds.mp (hcl hzW.1) _ ha0
    exact (hV t htV).2.1 ht0
  obtain ⟨W', hW'W, hW'o, hzW', w, hw, hwΦ⟩ :=
    UniformGrowthFrechetSpace.exists_weaklyHolomorphic_of_mul_eq_eval F G rho hsmooth hcalc hN
      hrho S M hMo hWo hzW (ha.mono inter_subset_left) hane hnum
      (fun y => (hΦ y).mono inter_subset_right) heq
  exact ⟨W', S, M, hW'o, hzW', hW'W.trans inter_subset_right, hMo, w, hw, hwΦ⟩

end Langlands.Global.EisensteinJet

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic UniformGrowthFrechetSpace

section Taylor

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hN : 0 < N) (hρ : IsClosedSubgroup rho)

local notation "Wg" => UniformGrowthFrechetSpace F G rho hsmooth hcalc

set_option maxHeartbeats 1600000 in
/-- A weakly holomorphic curve in a uniform-growth space, defined on an open set `V`, whose
values are automorphic forms on an open set `S` accumulating at a point `s₀ ∈ V`, takes an
automorphic value at `s₀`: that value is the constant Taylor coefficient along a complex line
through `s₀` meeting `S`. -/
theorem isAutomorphicFunctionOn_of_weaklyHolomorphic_of_mem_closure {m : ℕ}
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {R : ℝ}
    {L : Subgroup (FiniteAdelicGroupPoints F G)} (hL : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    {V S : Set (Fin m → ℂ)} (hVo : IsOpen V) (hSo : IsOpen S) {s₀ : Fin m → ℂ} (hsV : s₀ ∈ V)
    (hsS : s₀ ∈ closure S) (v : (Fin m → ℂ) → Wg hN hρ R L)
    (hv : ∀ test : Wg hN hρ R L →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (v s)) V)
    (hAuto : ∀ s ∈ V ∩ S, IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
      Kinf rho (toFun F G rho hsmooth hcalc hN hρ R L (v s))) :
    IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf rho
      (toFun F G rho hsmooth hcalc hN hρ R L (v s₀)) := by
  classical
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo s₀ hsV
  obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.mp hsS (Metric.ball s₀ (ε / 2))
    (Metric.ball_mem_nhds _ (half_pos hε))
  let line : ℂ → (Fin m → ℂ) := fun t => s₀ + t • (w - s₀)
  have hLine : Differentiable ℂ line := (differentiable_const _).add (differentiable_id.smul_const _)
  let U₀ := Metric.ball (0 : ℂ) 2
  have hUo : IsOpen U₀ := Metric.isOpen_ball
  have hUc : IsPreconnected U₀ := (convex_ball (0 : ℂ) 2).isPreconnected
  have hLineV : MapsTo line U₀ V := by
    intro t ht
    apply hεV
    have ht' : ‖t‖ < 2 := by simpa only [U₀, Metric.mem_ball, dist_zero_right] using ht
    have hw' : ‖w - s₀‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖s₀ + t • (w - s₀) - s₀‖ < ε
    rw [add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖w - s₀‖ ≤ 2 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
      _ < ε := by linarith
  let W := U₀ ∩ line ⁻¹' S
  have hW : IsOpen W := hUo.inter (hSo.preimage hLine.continuous)
  have hWne : W.Nonempty := ⟨1, by
    constructor
    · norm_num [U₀, Metric.mem_ball, dist_zero_right]
    · change s₀ + (1 : ℂ) • (w - s₀) ∈ S
      rw [one_smul, add_sub_cancel]
      exact hwS⟩
  let f := v ∘ line
  have hf (test : Wg hN hρ R L →L[ℂ] ℂ) : DifferentiableOn ℂ (fun t => test (f t)) U₀ :=
    (hv test).comp hLine.differentiableOn hLineV
  have hfAuto (t : ℂ) (ht : t ∈ W) : IsAutomorphicFunctionOn F G hsmooth hcalc
      (rationalSubgroup F G) Kinf rho (toFun F G rho hsmooth hcalc hN hρ R L (f t)) :=
    hAuto _ ⟨hLineV ht.1, ht.2⟩
  let s : U₀ := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let T := taylorCoefficient F G rho hsmooth hcalc hN hρ R L hL hUo f hf 0 s
  have hT : IsAdelicAutomorphicForm F G Kinf rho hsmooth hcalc
      (T : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).val :=
    isAdelicAutomorphicForm_taylorCoefficient F G rho hsmooth hcalc hN hρ R L Kinf hL
      hUc hUo hW inter_subset_left hWne f hf hfAuto s 0
  have hEval : toFun F G rho hsmooth hcalc hN hρ R L T =
      toFun F G rho hsmooth hcalc hN hρ R L (v s₀) := by
    funext g
    have heq := apply_taylorCoefficient F G rho hsmooth hcalc hN hρ R L hL hUo f hf 0 s
      (uniformGrowthEvalCLM g)
    have hline0 : line 0 = s₀ := by simp [line]
    change uniformGrowthEvalCLM g T = _ at heq
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, f, Function.comp_apply,
      show s.val = 0 from rfl, hline0] at heq
    exact heq
  rw [← hEval]
  exact (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho Kinf _).mpr hT

end Taylor

section Family

open ArthurTruncation ArthurParabolicSpaces EisensteinJet

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)

local notation "Pstd" => Standard.parabolicScheme i ν J
local notation "pstd" => Standard.parabolicHom i ν J
local notation "l" => Standard.leviToParabolic i ν J
local notation "Uₚ" => Standard.unipotentToParabolic i ν J
local notation "Λ" => ComplexCharacterParameter F Pstd
local notation "Y" => AdelicGroupPoints F G → ℂ

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν J) K) {N d : ℕ}
  (ρ : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (hN : 0 < N) (hrho : IsClosedSubgroup ρ)

local notation "Growth[" R "," L "]" =>
  UniformGrowthFrechetSpace F G ρ hsmooth hcalc hN hrho R L

set_option maxHeartbeats 1600000 in
include hG hi hν hJ hN hrho in
/-- **Automorphy at every point of holomorphy.** A finite family
`E(λ) = ∑_j b_j(λ) E_P(v_j, λ)` of standard Eisenstein series with entire coefficients `b_j`,
continued pointwise to its domain of holomorphy `DE`, is an automorphic form on `G(F) \ G(𝔸)` at
every point of `DE`. -/
theorem standardEisensteinFamily_isAutomorphicFunctionOn (hKmax : IsMaximalCompactSubgroup F G K)
    {k : ℕ} (v : Fin k → Y) (b : Fin k → Λ → ℂ) (E : Λ → Y) (DE : Set Λ)
    (hv : ∀ j, IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pstd Uₚ l)
      (K.comap (ofInfinite F G).toMonoidHom) ρ (v j))
    (hb : ∀ j, IsMeromorphicInCoordinatesOn (b j) univ)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE)
    (hagree : ∃ R : ℝ, ∀ (lam : Λ), IsStandardRegularParameter D J R lam → ∀ g,
      E lam g = ∑ j, b j lam * hK.eisensteinSeries (v j) lam g)
    {lam : Λ} (hlam : lam ∈ DE) :
    IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
      (K.comap (ofInfinite F G).toMonoidHom) ρ (E lam) := by
  classical
  let fam : StandardParabolicFamily F G := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let I : Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨J, hJ⟩
  let : IsAffine (fam.P I).X.left := fam.affineP I
  have : IsClosedImmersion (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup
  let : Mono fam.i.hom.hom.left := ‹Mono i.hom.hom.left›
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ J', Mono (CommGroupScheme.groupHom (fam.f J')).hom.hom.left := fun J' => by
    let := (fam.isCompatible J').splitComponent.1.isSplitSubtorus.mono
    let := (fam.isCompatible J').levi.isClosedSubgroup.mono
    let := (fam.isCompatible J').parabolic.isClosedSubgroup.mono
    have : Mono (fam.a J' ≫ fam.l J' ≫ fam.p J').hom.hom.left := by
      change Mono ((fam.a J').hom.hom.left ≫ (fam.l J').hom.hom.left ≫ (fam.p J').hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) (fam.isCompatible J').factor_comp)
  have htorus : restrictToTorus F i ν J = fam.torusRestrictReal I := by
    have h : torusToParabolic F i ν J = fam.torus I ≫ fam.l I := by
      let : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
      have hpOver : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
      let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (f := fam.p I) hpOver
      apply (cancel_mono (fam.p I)).mp
      exact (torusToParabolic_comp F i ν J).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp I).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := hi.isSplitSubtorus.1
  let : FiniteDimensional ℂ Λ := (hE 1).1
  let : Module.Free ℂ Λ := Module.Free.of_divisionRing ℂ Λ
  let m := Module.finrank ℂ Λ
  let e₀ : (Fin m → ℂ) ≃ₗ[ℂ] Λ := (Module.finBasis ℂ Λ).equivFun.symm
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  -- The Fréchet-valued continuations of the individual Eisenstein series.
  have hc := fun j : Fin k => eisensteinMeromorphicContinuation.{0} F G (fam.P I) (fam.M I)
    (fam.U I) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT hG
    (fam.isUnipotentRadical I) K hK ρ hN hrho hsmooth hcalc (v j) hKmax (hv j)
  choose Ev hEvreg hEvloc using hc
  let f (j : Fin k) (t : Fin m → ℂ) : Y := Ev j (e₀ t)
  have hEl : ∀ (j : Fin k) (t : Fin m → ℂ), ∃ W : TopologicalSpace.Opens (Fin m → ℂ), t ∈ W ∧
      ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
        IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∃ (w : W → Growth[R, L]) (Dw : Set W), IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) w Dw ∧
          ∀ s ∈ Dw, UniformGrowthFrechetSpace.toFun F G ρ hsmooth hcalc hN hrho R L (w s) =
              f j s.val ∧
            IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf ρ (f j s.val) :=
    fun j t => hEvloc j m e₀ t
  choose Wl hWl Rl Ll hLl wl Dl hwl hwlE using hEl
  -- The union of the local holomorphy domains: meromorphy and automorphy there.
  let U (j : Fin k) : Set (Fin m → ℂ) := ⋃ t, Subtype.val '' Dl j t
  have hU (j : Fin k) (g : AdelicGroupPoints F G) :
      IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun t => f j t g) (U j) :=
    isMeromorphicOn_of_openCover (Wl j) (Dl j) (fun x => ⟨x, hWl j x⟩) fun t =>
      ((hwl j t).comp_continuousLinearMap
        (UniformGrowthFrechetSpace.evaluation F G ρ hsmooth hcalc hN hrho (Rl j t) (Ll j t) g)
        ).congr_domain fun s hs => (congrFun (hwlE j t s hs).1 g).symm
  have hUaut (j : Fin k) (s : Fin m → ℂ) (hs : s ∈ U j) :
      IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf ρ (f j s) := by
    obtain ⟨t, s', hs', rfl⟩ := mem_iUnion.mp hs
    exact (hwlE j t s' hs').2
  let U₀ := ⋂ j, U j
  have hUo : IsOpen U₀ := isOpen_iInter_of_finite fun j => (hU j 1).1
  have hUd : Dense U₀ := dense_iInter_of_isOpen (fun j => (hU j 1).1) (fun j => (hU j 1).2.1)
  let b₀ (j : Fin k) (t : Fin m → ℂ) := b j (e₀ t)
  have hb₀ (j : Fin k) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (b₀ j) univ := by
    simpa only [preimage_univ, Function.comp_def, b₀] using (hb j).2 m e₀
  let Φ (t : Fin m → ℂ) := E (e₀ t)
  let O := e₀ ⁻¹' DE
  have hO : IsOpen O := ((hE 1).2 m e₀).1
  have hΦ (g : AdelicGroupPoints F G) : DifferentiableOn ℂ (fun t => Φ t g) O :=
    differentiableOn_of_isHolomorphicOn ((hE g).2 m e₀).2.2.1
  have hcomb (g : AdelicGroupPoints F G) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ)
      (fun t => continuedLinearCombination f t (fun j => b₀ j t) g) U₀ := by
    have h := IsMeromorphicOn.sum Finset.univ (a := fun j t => b₀ j t * f j t g) hUo hUd
      fun j _ => by
        have hj := (hb₀ j).mul (hU j g)
        rw [univ_inter] at hj
        exact hj.restrict_domain hUo hUd (iInter_subset U j)
    refine h.congr_domain fun t _ => ?_
    simp only [Finset.sum_apply, continuedLinearCombination_apply, Pi.smul_apply, smul_eq_mul]
  -- `E` agrees with the combination of the continuations on `O ∩ U₀` (identity theorem).
  choose Rj hRj using hEvreg
  obtain ⟨R₀, hR₀⟩ := (finite_range Rj).bddAbove
  obtain ⟨R₁, hR₁⟩ := fam.exists_isRegularParameter_of_coroot_lt D I hA hT R₀
  obtain ⟨R₂, hR₂⟩ := hagree
  let R := max R₁ R₂
  let V := {t | IsStandardRegularParameter D J R (e₀ t)}
  have hVo : IsOpen V := isOpen_setOf_isStandardRegularParameter hi D R e₀
  obtain ⟨lam', hla⟩ := exists_isStandardRegularParameter hG hi hν D hJ R
  have hVne : V.Nonempty := ⟨e₀.symm lam', by
    simpa only [V, mem_ofPred_eq, LinearEquiv.apply_symm_apply] using hla⟩
  have heq (t : Fin m → ℂ) (ht : t ∈ O ∩ U₀) :
      Φ t = continuedLinearCombination f t (fun j => b₀ j t) := by
    funext g
    refine ((hE g).2 m e₀).eqOn_of_eqOn_open (hcomb g) hVo hVne (fun s hs => ?_) ht
    have hs₁ : r.IsRegularParameter hA hT R₀ (e₀ s) := hR₁ (e₀ s) fun α hα hnJ => by
      rw [← htorus]
      exact (le_max_left R₁ R₂).trans_lt (hs.1 α hα hnJ)
    change Φ s g = continuedLinearCombination f s (fun j => b₀ j s) g
    rw [show Φ s g = _ from hR₂ (e₀ s)
      (fun α hα hnJ => (le_max_right R₁ R₂).trans_lt (hs.1 α hα hnJ)) g]
    simp only [continuedLinearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, b₀]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hRj j (e₀ s) (fun α hα => (hR₀ (mem_range_self j)).trans_lt (hs₁ α hα))]
  -- A weakly holomorphic lift of `Φ` near the point `z` of `λ`.
  let z := e₀.symm lam
  have hz : z ∈ O := by
    change e₀ (e₀.symm lam) ∈ DE
    rw [LinearEquiv.apply_symm_apply]
    exact hlam
  obtain ⟨W, S, M, hWo, hzW, _, hMo, w, hw, hwΦ⟩ :=
    exists_weaklyHolomorphicGrowthLift_of_holomorphicCombination F G ρ hsmooth hcalc hN hrho
      f b₀ Φ hO hUd (fun j =>
        (differentiableOn_of_isHolomorphicOn (hb₀ j).2.2.1).mono (subset_univ O))
      hΦ heq z hz (fun j => ⟨Wl j z, hWl j z, Rl j z, Ll j z, hLl j z, wl j z, Dl j z, hwl j z,
        fun s hs => (hwlE j z s hs).1⟩)
  -- Automorphy on `O ∩ U₀`, then at `z` by the Taylor argument.
  have hAuto (s : Fin m → ℂ) (hs : s ∈ W ∩ (O ∩ U₀)) :
      IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf ρ
        (UniformGrowthFrechetSpace.toFun F G ρ hsmooth hcalc hN hrho S M (w s)) := by
    rw [hwΦ s hs.1, heq s hs.2, continuedLinearCombination_apply]
    refine (mem_automorphicFunctionsOn (Kinf := Kinf) (rho := ρ) (hsmooth := hsmooth)
      (hcalc := hcalc)).mp (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact hUaut j s (mem_iInter.mp hs.2.2 j)
  have hzS : z ∈ closure (O ∩ U₀) := hO.inter_closure ⟨hz, hUd z⟩
  have hres := isAutomorphicFunctionOn_of_weaklyHolomorphic_of_mem_closure ρ hsmooth hcalc hN hrho
    Kinf hMo hWo (hO.inter hUo) hzW hzS w hw hAuto
  rw [hwΦ z hzW] at hres
  change IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf ρ
    (E (e₀ (e₀.symm lam))) at hres
  rwa [LinearEquiv.apply_symm_apply] at hres

end Family

open ArthurTruncation StandardParabolicFamily

/-- **Automorphy of a continued Eisenstein family at imaginary parameters.** -/
theorem eisensteinFamilyImaginaryAutomorphy : EisensteinFamilyImaginaryAutomorphyStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 K hKmax hK _ D N d rho hsmooth hcalc hrho J q v b E DE
    hv hb hE hreg x hx
  rw [isAutomorphicOn_top_iff 𝓕 rho hsmooth hcalc]
  obtain ⟨N', rho', hN', hrho', htransfer⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
  have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
  exact (htransfer _ _ _).mpr (standardEisensteinFamily_isAutomorphicFunctionOn hG hi hν D hJ
    (hK J) rho' hsmooth hcalc hN' hrho' hKmax v b E DE
    (fun l => (htransfer _ _ _).mp (hv l).1) hb hE hreg hx)

end Langlands.Global
