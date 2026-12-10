import Langlands.Analysis.SeveralComplex.CartanCube.HolChart
import Langlands.Cohomology.ArtinComparison.ComplexAffineSpaceGerms

/-! # Polynomial coordinates as a global holomorphic chart

Let `X` be an affine complex scheme together with an isomorphism `Φ` of `ℂ`-algebras from a
polynomial ring `ℂ[σ]` onto its ring of global functions. Evaluating the global functions
`Φ (X j)` identifies the complex points of `X` with `ℂ^σ` (`polyCoord`), the value of every global
function `a` at a point `y` is the polynomial `Φ⁻¹ a` evaluated at the coordinates of `y`
(`complexLocalValue_top_eq_aeval`), and holomorphy on the complex points is complex analyticity in
these coordinates. This gives a holomorphic chart defined on all of `ℂ^σ` (`holChartOfPoly`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set Filter _root_.Topology CategoryTheory
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

attribute [local instance] rationalSchemeTopology

section LocalValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : Over (Spec (.of ℂ))}

/-- On an affine complex scheme, if the values of all global functions along a continuous family
of points are analytic, then so are the values of every local section defined at the point. A
local section is, near the point, a quotient of global functions. -/
theorem analyticAt_localValue_of_forall_top [IsAffine R.left] {z : E → RationalPoint ℂ R} {v : E}
    (hz : ContinuousAt z v)
    (h : ∀ a : Γ(R.left, ⊤), AnalyticAt ℂ (fun w => localValue R ⊤ a (z w)) v)
    {U : R.left.Opens} (a : Γ(R.left, U)) (hU : (z v).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    AnalyticAt ℂ (fun w => localValue R U a (z w)) v := by
  obtain ⟨f, hfU, hf⟩ := (isAffineOpen_top R.left).exists_basicOpen_le
    (V := U) ⟨_, hU⟩ trivial
  have hf' : (z v).left (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen f := hf
  have := (isAffineOpen_top R.left).isLocalization_basicOpen f
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f)
    (R.left.presheaf.map (homOfLE hfU).op a)
  refine ((h b).fun_div ((h f).pow n) (pow_ne_zero _ (localValue_ne_zero f hf'))).congr ?_
  have hmem : ∀ᶠ w in 𝓝 v, (z w).left (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen f :=
    hz.preimage_mem_nhds ((isOpen_setOf_mem (X := R) (R.left.basicOpen f)).mem_nhds hf')
  filter_upwards [hmem] with w hw
  change localValue R ⊤ b (z w) / (localValue R ⊤ f (z w)) ^ n = localValue R U a (z w)
  rw [div_eq_iff (pow_ne_zero n (localValue_ne_zero f hw))]
  have e := congrArg (fun s => localValue R (R.left.basicOpen f) s (z w)) hb
  have e₁ : algebraMap Γ(R.left, ⊤) Γ(R.left, R.left.basicOpen f) b =
      R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op b := rfl
  have e₂ : algebraMap Γ(R.left, ⊤) Γ(R.left, R.left.basicOpen f) (f ^ n) =
      R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op (f ^ n) := rfl
  rw [localValue_mul, e₁, e₂, localValue_res _ _ hw, localValue_res _ _ hw,
    localValue_res _ _ hw, localValue_pow ⊤ f n trivial] at e
  exact e.symm

end LocalValue

/-- Polynomial evaluations are analytic functions of the variables. -/
theorem analyticAt_aeval_pi {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (z : σ → ℂ) :
    AnalyticAt ℂ (fun w : σ → ℂ => MvPolynomial.aeval w P) z :=
  AnalyticAt.aeval_mvPolynomial
    (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i).analyticAt z) P

variable {X : Over (Spec (.of ℂ))} [IsAffine X.left] {σ : Type} [Fintype σ]
  (Φ : MvPolynomial σ ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ X)

/-- The polynomial coordinates on the complex points of an affine complex scheme whose ring of
global functions is identified with a polynomial ring by `Φ`: a point goes to the values of the
global functions `Φ (X j)`. -/
def polyCoord : complexPoints X ≃ₜ (σ → ℂ) where
  toEquiv := ((affineSchemePointEquiv ℂ X ℂ).trans (AlgPoint.congr Φ.symm).toEquiv).trans
    (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) σ).toEquiv
  continuous_toFun := by
    change Continuous[schemePointTopology ℂ X ℂ, _] _
    rw [schemePointTopology_eq_affine]
    exact ((affineSchemePointHomeomorph ℂ X ℂ).trans ((AlgPoint.congr Φ.symm).trans
      (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) σ))).continuous
  continuous_invFun := by
    change Continuous[_, schemePointTopology ℂ X ℂ] _
    rw [schemePointTopology_eq_affine]
    exact ((affineSchemePointHomeomorph ℂ X ℂ).trans ((AlgPoint.congr Φ.symm).trans
      (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) σ))).symm.continuous

omit [Fintype σ] in
lemma polyCoord_apply (y : complexPoints X) (j : σ) :
    polyCoord Φ y j = affineSchemePointEquiv ℂ X ℂ y (Φ (MvPolynomial.X j)) := rfl

omit [Fintype σ] in
/-- The value of a global function at a complex point is its polynomial evaluated at the
polynomial coordinates of the point. -/
theorem complexLocalValue_top_eq_aeval (a : Γ(X.left, ⊤)) (y : complexPoints X) :
    complexLocalValue X ⊤ a y = MvPolynomial.aeval (polyCoord Φ y) (Φ.symm a) := by
  unfold complexLocalValue
  rw [localValue_top_eq]
  erw [Equiv.apply_symm_apply]
  have h : (Analytic.regularEvaluation (X := X) y).comp Φ.toAlgHom =
      MvPolynomial.aeval (polyCoord Φ y) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    rfl
  have h' := congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => f (Φ.symm a)) h
  simp only [AlgHom.comp_apply] at h'
  exact (congrArg (Analytic.regularEvaluation (X := X) y) (Φ.apply_symm_apply a)).symm.trans h'

omit [Fintype σ] in
lemma complexLocalValue_top_X (y : complexPoints X) (j : σ) :
    complexLocalValue X ⊤ (show Γ(X.left, ⊤) from Φ (MvPolynomial.X j)) y = polyCoord Φ y j :=
  (complexLocalValue_top_eq_aeval Φ _ y).trans (by
    show MvPolynomial.aeval (polyCoord Φ y) (Φ.symm (Φ (MvPolynomial.X j))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X])

/-- A function analytic in the polynomial coordinates is holomorphic on the complex points. -/
theorem isComplexAnalyticAt_comp_polyCoord {f : (σ → ℂ) → ℂ} {y : complexPoints X}
    (hf : AnalyticAt ℂ f (polyCoord Φ y)) : IsComplexAnalyticAt (f ∘ polyCoord Φ) y := by
  classical
  let e := Fintype.equivFin σ
  refine ⟨⊤, trivial, Fintype.card σ, fun i => Φ (MvPolynomial.X (e.symm i)),
    fun w => f (fun j => w (e j)), ?_, ?_⟩
  · simp only [complexLocalValue_top_X]
    have hL : AnalyticAt ℂ (fun w : Fin (Fintype.card σ) → ℂ => fun j => w (e j))
        (fun i => polyCoord Φ y (e.symm i)) := by
      rw [analyticAt_pi_iff]
      intro j
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card σ) => ℂ)
        (e j)).analyticAt _
    have hpt : (fun j => polyCoord Φ y (e.symm (e j))) = polyCoord Φ y :=
      funext fun j => by rw [Equiv.symm_apply_apply]
    exact AnalyticAt.comp (g := f) (by rw [hpt]; exact hf) hL
  · exact Eventually.of_forall fun y' => by
      simp only [Function.comp_apply, complexLocalValue_top_X, Equiv.symm_apply_apply]

/-- A holomorphic function on the complex points is analytic in the polynomial coordinates. -/
theorem analyticAt_comp_polyCoord_symm {g : complexPoints X → ℂ} {x : σ → ℂ}
    (hg : IsComplexAnalyticAt g ((polyCoord Φ).symm x)) :
    AnalyticAt ℂ (g ∘ (polyCoord Φ).symm) x := by
  obtain ⟨U, hU, m, a, F, hF, hf⟩ := hg
  let z : (σ → ℂ) → RationalPoint ℂ X := fun w =>
    (rationalPointEquiv ℂ X).symm ((polyCoord Φ).symm w)
  have hz : ContinuousAt z x := by
    refine Continuous.continuousAt (continuous_induced_rng.2 ?_)
    have he : (rationalPointEquiv ℂ X) ∘ z = (polyCoord Φ).symm := by
      funext w
      exact (rationalPointEquiv ℂ X).apply_symm_apply _
    rw [he]
    change Continuous[_, schemePointTopology ℂ X ℂ] _
    exact (polyCoord Φ).symm.continuous
  have hglob : ∀ b : Γ(X.left, ⊤), AnalyticAt ℂ (fun w => localValue X ⊤ b (z w)) x := by
    intro b
    have hb : (fun w => localValue X ⊤ b (z w)) = fun w => MvPolynomial.aeval w (Φ.symm b) := by
      funext w
      have := complexLocalValue_top_eq_aeval Φ b ((polyCoord Φ).symm w)
      rw [Homeomorph.apply_symm_apply] at this
      exact this
    rw [hb]
    exact analyticAt_aeval_pi _ x
  have hcoord : AnalyticAt ℂ
      (fun w => fun i => complexLocalValue X U (a i) ((polyCoord Φ).symm w)) x := by
    rw [analyticAt_pi_iff]
    intro i
    exact analyticAt_localValue_of_forall_top hz hglob (a i) hU
  refine (hF.comp hcoord).congr ?_
  have h2 := (polyCoord Φ).symm.continuous.continuousAt.eventually hf
  filter_upwards [h2] with w hw
  exact hw.symm

/-- The global holomorphic chart given by polynomial coordinates. -/
def holChartOfPoly : HolChart X σ where
  Y := ⊤
  range := ⊤
  toFun := (polyCoord Φ).symm
  invFun := polyCoord Φ
  toFun_mem _ _ := trivial
  invFun_mem _ _ := trivial
  left_inv x _ := (polyCoord Φ).apply_symm_apply x
  right_inv y _ := (polyCoord Φ).symm_apply_apply y
  continuousOn_toFun := (polyCoord Φ).symm.continuous.continuousOn
  continuousOn_invFun := (polyCoord Φ).continuous.continuousOn
  isComplexAnalyticAt_comp _ _ _ hf := isComplexAnalyticAt_comp_polyCoord Φ hf
  analyticAt_comp _ _ _ hg := analyticAt_comp_polyCoord_symm Φ hg

end Langlands.Analysis.SeveralComplex.CartanCube
