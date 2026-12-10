import Langlands.Representation.Archimedean.CoverIwasawa

/-!
# Smooth parameter twists on finite central covers

The parameter twist is a scalar exponential of the lifted logarithmic split
coordinate. Smooth functions on the linear group pull back to functions
smooth along the lifted one-parameter subgroups.
-/

open Filter
open scoped Manifold ContDiff Topology

namespace Langlands.RealReductive

/-- Assign each direction of a word to either factor in the product rule. -/
def productDerivativeWords {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: w => (productDerivativeWords w).flatMap (fun uv =>
      [(uv.1, i :: uv.2), (i :: uv.1, uv.2)])

section Product

variable {H : Type*} [Group H] [TopologicalSpace H] {ι : Type*}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {γ : ι → Multiplicative ℝ →* H}

private theorem productDerivativeWords_spec {c : H → ℂ} {f : H → V}
    (C : List ι → H → ℂ) (D : List ι → H → V)
    (hC₀ : C [] = c) (hD₀ : D [] = f)
    (hCc : ∀ w, Continuous (C w)) (hDc : ∀ w, Continuous (D w))
    (hCd : ∀ i w g, HasDerivAt (fun t : ℝ => C w (g * γ i (Multiplicative.ofAdd t)))
      (C (i :: w) g) 0)
    (hDd : ∀ i w g, HasDerivAt (fun t : ℝ => D w (g * γ i (Multiplicative.ofAdd t)))
      (D (i :: w) g) 0) :
    let U (w : List ι) (g : H) :=
      ((productDerivativeWords w).map fun uv => C uv.1 g • D uv.2 g).sum
    U [] = (fun g => c g • f g) ∧ (∀ w, Continuous (U w)) ∧
      ∀ i w g, HasDerivAt (fun t : ℝ => U w (g * γ i (Multiplicative.ofAdd t)))
        (U (i :: w) g) 0 := by
  let term (uv : List ι × List ι) (g : H) : V := C uv.1 g • D uv.2 g
  let sumTerms (L : List (List ι × List ι)) (g : H) : V :=
    (L.map (fun uv => term uv g)).sum
  have hcont (L : List (List ι × List ι)) : Continuous (sumTerms L) := by
    induction L with
    | nil => exact continuous_const
    | cons uv L ih => exact ((hCc uv.1).smul (hDc uv.2)).add ih
  refine ⟨?_, fun w => hcont _, ?_⟩
  · funext g
    simp [productDerivativeWords, hC₀, hD₀]
  · intro i w g
    let split (uv : List ι × List ι) := [(uv.1, i :: uv.2), (i :: uv.1, uv.2)]
    have hsum (L : List (List ι × List ι)) :
        HasDerivAt (fun t : ℝ => sumTerms L (g * γ i (Multiplicative.ofAdd t)))
          (sumTerms (L.flatMap split) g) 0 := by
      induction L with
      | nil => exact hasDerivAt_const _ _
      | cons uv L ih =>
        have hprod := (hCd i uv.1 g).fun_smul (hDd i uv.2 g)
        have hzero : γ i (Multiplicative.ofAdd 0) = 1 := map_one (γ i)
        simp only [hzero, mul_one] at hprod
        simpa only [sumTerms, split, List.flatMap_cons, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, term,
          Pi.add_def, Pi.smul_def] using
          hprod.fun_add ih
    exact hsum (productDerivativeWords w)

/-- Smoothness along one-parameter subgroups is preserved by pointwise scalar multiplication. -/
theorem IsSmoothAlong.smul {c : H → ℂ} {f : H → V}
    (hc : IsSmoothAlong γ c) (hf : IsSmoothAlong γ f) :
    IsSmoothAlong γ (fun g => c g • f g) := by
  obtain ⟨C, hC₀, hCc, hCd⟩ := hc
  obtain ⟨D, hD₀, hDc, hDd⟩ := hf
  exact ⟨fun w g => ((productDerivativeWords w).map fun uv => C uv.1 g • D uv.2 g).sum,
    productDerivativeWords_spec C D hC₀ hD₀ hCc hDc hCd hDd⟩

omit [TopologicalSpace H] in
/-- Every derivative witness is equal to the iterated right derivative. -/
theorem iteratedRightDerivative_eq_witness
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (γ : ι → Multiplicative ℝ →* H) {f : H → B} (D : List ι → H → B) (h₀ : D [] = f)
    (hd : ∀ i w g, HasDerivAt (fun t : ℝ => D w (g * γ i (Multiplicative.ofAdd t)))
      (D (i :: w) g) 0) (w : List ι) :
    iteratedRightDerivative γ w f = D w := by
  induction w with
  | nil => exact h₀.symm
  | cons i w ih =>
      funext g
      simpa only [iteratedRightDerivative, RealReductive.rightDerivative, ih] using (hd i w g).deriv

/-- The iterated product rule for scalar multiplication of smooth functions. -/
theorem IsSmoothAlong.iteratedRightDerivative_smul {c : H → ℂ} {f : H → V}
    (hc : IsSmoothAlong γ c) (hf : IsSmoothAlong γ f) (w : List ι) (g : H) :
    iteratedRightDerivative γ w (fun x => c x • f x) g =
      ((productDerivativeWords w).map fun uv =>
        iteratedRightDerivative γ uv.1 c g • iteratedRightDerivative γ uv.2 f g).sum := by
  obtain ⟨C, hC₀, hCc, hCd⟩ := hc
  obtain ⟨D, hD₀, hDc, hDd⟩ := hf
  obtain ⟨h₀, _, hd⟩ := productDerivativeWords_spec C D hC₀ hD₀ hCc hDc hCd hDd
  let U (w : List ι) (g : H) :=
    ((productDerivativeWords w).map fun uv => C uv.1 g • D uv.2 g).sum
  simpa only [iteratedRightDerivative_eq_witness γ C hC₀ hCd,
    iteratedRightDerivative_eq_witness γ D hD₀ hDd, U] using
    congrFun (iteratedRightDerivative_eq_witness γ U h₀ hd w) g

end Product

section Pullback

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- A function locally pulled back from smooth functions on the linear group
is smooth along the lifted exponential curves. -/
theorem RealReductiveGroup.isSmoothAlong_of_locally_comp_cover (hp : IsFiniteCentralCover p)
    {f : E → V} (hf :
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ∀ g : E, ∃ B : G → V, ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, V) ∞ B (p g) ∧
        f =ᶠ[𝓝 g] B ∘ p) :
    IsSmoothAlong (R.coverOneParameter p) f := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  let := R.lieGroup ∞
  let I := 𝓘(ℝ, R.lieAlgebra)
  let J := 𝓘(ℝ, V)
  let : IsManifold I 1 G := R.isManifold 1
  have hExp : ContMDiff I I ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  have hcurve (X : R.lieAlgebra) :
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => R.exp (t • X)) :=
    hExp.comp (contDiff_id.smul contDiff_const).contMDiff
  let γ := R.coverOneParameter p
  have hright (X : R.lieAlgebra) (g : E) :
      Tendsto (fun t : ℝ => g * γ X (Multiplicative.ofAdd t)) (𝓝 0) (𝓝 g) := by
    have hc : Continuous fun t : ℝ => g * γ X (Multiplicative.ofAdd t) := by
      simp only [γ, R.coverOneParameter_apply p hp]
      exact continuous_const.mul
        ((R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const))
    simpa only [ofAdd_zero, map_one, mul_one] using hc.tendsto 0
  have hproject (X : R.lieAlgebra) (g : E) (t : ℝ) :
      p (g * γ X (Multiplicative.ofAdd t)) = p g * R.exp (t • X) := by
    change p (g * R.coverOneParameter p X (Multiplicative.ofAdd t)) = _
    rw [map_mul p, R.coverOneParameter_apply p hp, R.project_coverExp p hp]
  have hzero (X : R.lieAlgebra) (g : G) : g * R.exp ((0 : ℝ) • X) = g := by
    rw [zero_smul, R.exp_zero, mul_one]
  let D (w : List R.lieAlgebra) := iteratedRightDerivative γ w f
  have hlocal (w : List R.lieAlgebra) (g : E) :
      ∃ B : G → V, ContMDiffAt I J ∞ B (p g) ∧ D w =ᶠ[𝓝 g] B ∘ p := by
    induction w with
    | nil => exact hf g
    | cons X w ih =>
      obtain ⟨B, hB, he⟩ := ih
      let C (x : G) (t : ℝ) := B (x * R.exp (t • X))
      have hmul : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞
          (fun q : G × ℝ => q.1 * R.exp (q.2 • X)) :=
        contMDiff_fst.mul ((hcurve X).comp contMDiff_snd)
      have hC : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) J ∞ (Function.uncurry C) (p g, 0) :=
        hB.comp_of_eq hmul.contMDiffAt (hzero X (p g))
      refine ⟨fun x => deriv (C x) 0, ?_, ?_⟩
      · have hd := hC.mfderiv_apply (m := ∞) (x₀ := p g)
          C (fun _ => (0 : ℝ)) id (fun _ => (1 : ℝ))
          contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
        have hpartial (x : G) : mfderiv 𝓘(ℝ, ℝ) J (C x) 0 (1 : ℝ) = deriv (C x) 0 := by
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (C x) 0 (1 : ℝ) = deriv (C x) 0
          have hmf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (C x) 0 : ℝ →L[ℝ] V) =
              fderiv ℝ (C x) 0 := mfderiv_eq_fderiv
          exact (congrArg (fun A : ℝ →L[ℝ] V => A (1 : ℝ)) hmf).trans
            fderiv_apply_one_eq_deriv
        have hd' : ContMDiffAt I J ∞ (fun x => mfderiv 𝓘(ℝ, ℝ) J (C x) 0 (1 : ℝ)) (p g) :=
          by simpa only [inTangentCoordinates_model_space, id_eq] using! hd
        simpa only [hpartial] using hd'
      · filter_upwards [he.eventuallyEq_nhds] with g' hg'
        simpa only [D, iteratedRightDerivative, rightDerivative, Function.comp_def, hproject, C] using
          (hg'.comp_tendsto (hright X g')).deriv_eq
  refine ⟨D, rfl, fun w => continuous_iff_continuousAt.2 fun g => ?_, fun X w g => ?_⟩
  · obtain ⟨B, hB, he⟩ := hlocal w g
    exact (hB.continuousAt.comp hp.isLocalHomeomorph.continuous.continuousAt).congr he.symm
  · obtain ⟨B, hB, he⟩ := hlocal w g
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) J ∞
        (fun t : ℝ => B (p g * R.exp (t • X))) 0 :=
      hB.comp_of_eq (contMDiff_const.mul (hcurve X)).contMDiffAt (hzero X (p g))
    have he' : (fun t : ℝ => D w (g * γ X (Multiplicative.ofAdd t))) =ᶠ[𝓝 0]
        (fun t : ℝ => B (p g * R.exp (t • X))) := by
      simpa only [Function.comp_def, hproject] using he.comp_tendsto (hright X g)
    have hd := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq he'
    rwa [← he'.deriv_eq] at hd

/-- A smooth function on the linear group pulls back to a function smooth along the lifted
exponential curves. -/
theorem RealReductiveGroup.isSmoothAlong_comp_cover (hp : IsFiniteCentralCover p)
    {f : G → V} (hf :
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, V) ∞ f) :
    IsSmoothAlong (R.coverOneParameter p) (f ∘ p) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  exact R.isSmoothAlong_of_locally_comp_cover p hp fun _ =>
    ⟨f, hf.contMDiffAt, EventuallyEq.rfl⟩

end Pullback

end Langlands.RealReductive

namespace Langlands.Archimedean

open Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- The scalar multiplier for a minimal parameter twist is smooth on the cover. -/
theorem isSmoothAlong_coverSplitExp (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (ℓ : P.ComplexDual) :
    IsSmoothAlong (R.coverOneParameter p)
      (fun g => Complex.exp (ℓ (P.coverSplitCoordinate p hp hP g))) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  obtain ⟨B, hB, h⟩ := P.exists_coverSplitCoordinate_base p hp hP
  rw [h]
  let L : P.splitPart →L[ℝ] ℂ :=
    (show P.splitPart →ₗ[ℝ] ℂ from ℓ).toContinuousLinearMap
  have hL : ContMDiff 𝓘(ℝ, P.splitPart) 𝓘(ℝ, ℂ) ∞ L := L.contDiff.contMDiff
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
    Complex.contDiff_exp.contMDiff
  exact R.isSmoothAlong_comp_cover p hp (hexp.comp (hL.comp hB))

set_option backward.isDefEq.respectTransparency false in
/-- Change the parameter of a minimal normalized induction by a scalar exponential. -/
noncomputable def twistInducedSection (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (ν ν' : P.ComplexDual) : P.inducedSmooth p σ ν →ₗ[ℂ] P.inducedSmooth p σ ν' where
  toFun F := ⟨fun g => Complex.exp ((ν - ν') (P.coverSplitCoordinate p hp hP g)) • F.val g, by
    constructor
    · exact (isSmoothAlong_coverSplitExp p P hp hP (ν - ν')).smul F.property.1
    · intro g m X n
      simp only [P.coverSplitCoordinate_mul p hp hP, F.property.2, map_smul, smul_smul,
        ← Complex.exp_add]
      apply congrArg (fun z : ℂ => Complex.exp z • σ m⁻¹ (F.val g))
      rw [map_add]
      change (ν - ν') (P.coverSplitCoordinate p hp hP g) + (ν X - ν' X) +
        -(ν X + (P.rho X : ℂ)) =
        -(ν' X + (P.rho X : ℂ)) + (ν - ν') (P.coverSplitCoordinate p hp hP g)
      ring⟩
  map_add' F F' := by
    apply Subtype.ext
    funext g
    exact smul_add _ _ _
  map_smul' c F := by
    apply Subtype.ext
    funext g
    exact smul_comm _ _ _

@[simp]
theorem inducedCompactRestriction_twist (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (ν ν' : P.ComplexDual) (F : P.inducedSmooth p σ ν) :
    inducedCompactRestriction p P σ ν' (twistInducedSection p P σ hp hP ν ν' F) =
      inducedCompactRestriction p P σ ν F := by
  funext k
  change Complex.exp ((ν - ν') (P.coverSplitCoordinate p hp hP k)) • F.val k = F.val k
  rw [P.coverSplitCoordinate_compact p hp hP k, map_zero, Complex.exp_zero, one_smul]

/-- Every common compact vector for a minimal pair has a realization at each parameter. -/
theorem exists_realizesInducedFamilyVector_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (ν : P.ComplexDual) (v : InducedFamilyCompactPicture p P σ) :
    ∃ F : P.inducedSmooth p σ ν, RealizesInducedFamilyVector p P σ F v := by
  obtain ⟨F, hF⟩ := v.property
  refine ⟨twistInducedSection p P σ hp hP 0 ν F, ?_⟩
  exact (inducedCompactRestriction_twist p P σ hp hP 0 ν F).trans hF

end Langlands.Archimedean
