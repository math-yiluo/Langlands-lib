import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularPointCharts
import Langlands.AlgebraicGeometry.PointManifold.Analytic.UnramifiedDifferential
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Etale

/-! # Charts adapted to smooth morphisms on complex points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

variable {S Y : Over (Spec (CommRingCat.of ℂ))} {m r : ℕ}

/-- Values of a local function along the inverse of a point chart of an affine open are regular
evaluations of the corresponding global function of the open subscheme. -/
theorem PointChart.localValue_ofCoord {d : ℕ} (c : PointChart Y d) (b : Γ(Y.left, c.U))
    (z : Fin d → ℂ) :
    localValue Y c.U b (c.ofCoord z) =
      Analytic.regularEvaluation (c.chart.homeomorph.symm z)
        (c.U.ι.appLE c.U ⊤ c.U.ι_preimage_self.ge b) := by
  have h := localValue_openOver c.U c.U le_rfl b
    ((rationalPointEquiv ℂ _).symm (c.chart.homeomorph.symm z))
  rw [Equiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **Submersion charts.** Let `ρ : Y → S` be smooth of relative dimension `r` and `S` smooth
of relative dimension `m` over `ℂ`. Through every complex point `y` of `Y` lying over the source
of a point chart `cS` of `S`, there is a regular chart of the complex points of `Y` with values in
`ℂ^m × ℂ^r` whose first coordinate is `cS` composed with `ρ`. -/
theorem exists_submersionChart [SmoothOfRelativeDimension m S.hom] (ρ : Y ⟶ S)
    [SmoothOfRelativeDimension r ρ.left] (cS : PointChart S m) (y : RationalPoint ℂ Y)
    (hy : y ≫ ρ ∈ cS.source) :
    ∃ ψ : OpenPartialHomeomorph (RationalPoint ℂ Y) ((Fin m → ℂ) × (Fin r → ℂ)),
      y ∈ ψ.source ∧ IsRegularChart ψ ∧
        ∀ x ∈ ψ.source, x ≫ ρ ∈ cS.source ∧ (ψ x).1 = cS.toCoord (x ≫ ρ) := by
  classical
  -- an étale coordinate
  obtain ⟨U₀, _, W₀, hW₀, hyW, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := r) (f := ρ.left)
      (y.left (IsLocalRing.closedPoint ℂ))
  obtain ⟨g, hgC, hg⟩ := hstd.exists_etale_mvPolynomial
  have : IsAffine W₀ := hW₀
  -- the dimension of `W₀` over `ℂ`
  have hdim : SmoothOfRelativeDimension (m + r) (openOver ℂ Y W₀).hom := by
    show SmoothOfRelativeDimension (m + r) (W₀.ι ≫ Y.hom)
    rw [← Over.w ρ, ← Category.assoc]
    have h1 : SmoothOfRelativeDimension (0 + r + m) ((W₀.ι ≫ ρ.left) ≫ S.hom) := inferInstance
    rwa [show 0 + r + m = m + r by omega] at h1
  -- a point chart of `Y` on `W₀`
  obtain ⟨y', hy'⟩ := exists_rationalPoint_lift W₀ y hyW
  let atlas := Analytic.smoothAffineRegularAtlas ℂ (openOver ℂ Y W₀) (m + r) hdim
  let c : PointChart Y (m + r) :=
    { U := W₀
      chart := atlas.chartAt (rationalPointEquiv ℂ _ y')
      base := y' }
  have hyc : y ∈ c.source := by
    refine ⟨hyW, ?_⟩
    have hl : c.lift y = y' := by
      rw [← hy']
      exact c.lift_comp y'
    rw [hl]
    exact atlas.mem_source _
  -- the coordinate map
  let β := W₀.ι.appLE W₀ ⊤ W₀.ι_preimage_self.ge
  let φ : MvPolynomial (Fin r) Γ(S.left, U₀) →+* AffineCoordinateRing ℂ (openOver ℂ Y W₀) :=
    β.hom.comp g
  have hφ : φ.FormallyUnramified :=
    hg.formallyUnramified.comp
      (RingHom.FormallyUnramified.of_surjective (ConcreteCategory.bijective_of_isIso β).2)
  let q : (Fin (m + r) → ℂ) → (AffineCoordinateRing ℂ (openOver ℂ Y W₀) →ₐ[ℂ] ℂ) :=
    fun z => Analytic.regularEvaluation (c.chart.homeomorph.symm z)
  have hqβ : ∀ z b, q z (β b) = localValue Y W₀ b (c.ofCoord z) := fun z b =>
    (c.localValue_ofCoord b z).symm
  let F₁ : (Fin (m + r) → ℂ) → (Fin m → ℂ) := fun z => cS.toCoord (c.ofCoord z ≫ ρ)
  let F₂ : (Fin (m + r) → ℂ) → (Fin r → ℂ) := fun z i => q z (φ (MvPolynomial.X i))
  let h : (Fin (m + r) → ℂ) → (Fin m → ℂ) × (Fin r → ℂ) := fun z => (F₁ z, F₂ z)
  let z₀ := c.toCoord y
  have hz₀t : z₀ ∈ c.chart.homeomorph.target := c.toCoord_mem_target hyc
  have hcz₀ : c.ofCoord z₀ = y := c.ofCoord_toCoord hyc
  -- the open set where `h` is defined and `C²`
  let O : Set (Fin (m + r) → ℂ) :=
    c.chart.homeomorph.target ∩ (fun z => c.ofCoord z ≫ ρ) ⁻¹' cS.source
  have hOopen : IsOpen O :=
    ((continuous_rationalSchemePointMap ℂ ρ).comp_continuousOn c.continuousOn_ofCoord
      ).isOpen_inter_preimage c.chart.homeomorph.open_target cS.isOpen_source
  have hz₀O : z₀ ∈ O := ⟨hz₀t, by show c.ofCoord z₀ ≫ ρ ∈ cS.source; rw [hcz₀]; exact hy⟩
  have hqd : ∀ z ∈ c.chart.homeomorph.target, ∀ a,
      ContDiffAt ℂ 2 (fun z' => q z' a) z := fun z hz a =>
    (c.chart.contDiffAt_inverse_evaluation hz a).of_le le_top
  have hF₁ : ∀ z ∈ O, ContDiffAt ℂ 2 F₁ z := fun z hz =>
    ((c.regularC2At_ofCoord hz.1).comp_hom ρ).contDiffAt_toCoord cS hz.2
  have hF₂ : ∀ z ∈ O, ContDiffAt ℂ 2 F₂ z := fun z hz =>
    contDiffAt_pi.2 fun i => hqd z hz.1 _
  have hhO : ContDiffOn ℂ 2 h O := fun z hz => ((hF₁ z hz).prodMk (hF₂ z hz)).contDiffWithinAt
  -- the derivative at `z₀` is injective
  have hdq : ∀ a, DifferentiableAt ℂ (fun z => q z a) z₀ := fun a =>
    (hqd z₀ hz₀t a).differentiableAt (by norm_num)
  have hdF₁ : DifferentiableAt ℂ F₁ z₀ := (hF₁ z₀ hz₀O).differentiableAt (by norm_num)
  have hdF₂ : DifferentiableAt ℂ F₂ z₀ := (hF₂ z₀ hz₀O).differentiableAt (by norm_num)
  have hinj : Function.Injective (fderiv ℂ h z₀) := by
    change Function.Injective (fderiv ℂ h z₀).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : fderiv ℂ h z₀ v = 0 := hv
    have hprod : fderiv ℂ h z₀ = (fderiv ℂ F₁ z₀).prod (fderiv ℂ F₂ z₀) :=
      DifferentiableAt.fderiv_prodMk hdF₁ hdF₂
    rw [hprod, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv'
    obtain ⟨hv₁, hv₂⟩ := hv'
    have hX : ∀ i, fderiv ℂ (fun z => q z (φ (MvPolynomial.X i))) z₀ v = 0 := by
      intro i
      have hpi : fderiv ℂ F₂ z₀ = ContinuousLinearMap.pi
          (fun i => fderiv ℂ (fun z => q z (φ (MvPolynomial.X i))) z₀) :=
        fderiv_pi (fun i => hdq _)
      have := congrFun (congrArg (fun L : (Fin (m + r) → ℂ) →L[ℂ] (Fin r → ℂ) => L v) hpi) i
      simp only [ContinuousLinearMap.pi_apply] at this
      rw [← this, hv₂]
      rfl
    have hC : ∀ a₀, fderiv ℂ (fun z => q z (φ (MvPolynomial.C a₀))) z₀ v = 0 := by
      intro a₀
      let G : (Fin m → ℂ) → ℂ := fun w => localValue S U₀ a₀ (cS.ofCoord w)
      have hF₁z₀ : F₁ z₀ = cS.toCoord (y ≫ ρ) := by
        show cS.toCoord (c.ofCoord z₀ ≫ ρ) = _
        rw [hcz₀]
      have hU : (cS.ofCoord (F₁ z₀)).left (IsLocalRing.closedPoint ℂ) ∈ U₀ := by
        rw [hF₁z₀, cS.ofCoord_toCoord hy]
        exact e hyW
      have hG : DifferentiableAt ℂ G (F₁ z₀) :=
        ((cS.regularC2At_ofCoord (by rw [hF₁z₀]; exact cS.toCoord_mem_target hy)).contDiffAt
          a₀ hU).differentiableAt (by norm_num)
      have hgCa : g (MvPolynomial.C a₀) = ρ.left.appLE U₀ W₀ e a₀ := by
        rw [← RingHom.comp_apply, hgC]
      have heq : (fun z => q z (φ (MvPolynomial.C a₀))) =ᶠ[𝓝 z₀] G ∘ F₁ := by
        filter_upwards [hOopen.mem_nhds hz₀O] with z hz
        show q z (β (g (MvPolynomial.C a₀))) = G (F₁ z)
        have hzW : (c.ofCoord z).left (IsLocalRing.closedPoint ℂ) ∈ W₀ :=
          (c.ofCoord_mem_source hz.1).1
        rw [hqβ, hgCa, localValue_appLE ρ e a₀ hzW]
        show localValue S U₀ a₀ (c.ofCoord z ≫ ρ) =
          localValue S U₀ a₀ (cS.ofCoord (cS.toCoord (c.ofCoord z ≫ ρ)))
        rw [cS.ofCoord_toCoord hz.2]
      rw [heq.fderiv_eq, fderiv_comp z₀ hG hdF₁, ContinuousLinearMap.comp_apply, hv₁, map_zero]
    let := Analytic.pointAlgebra (q z₀)
    let D := Analytic.evaluationDerivation q z₀ v hdq
    have hzero : ∀ a, fderiv ℂ (fun z => q z (φ a)) z₀ v = 0 := by
      intro a
      change D (φ a) = 0
      induction a using MvPolynomial.induction_on with
      | C a₀ => exact hC a₀
      | add p p' hp hp' =>
        rw [φ.map_add, D.map_add, hp, hp', add_zero]
      | mul_X p i hp =>
        have hXi : D (φ (MvPolynomial.X i)) = 0 := hX i
        rw [φ.map_mul, D.leibniz, hp, hXi, smul_zero, smul_zero, add_zero]
    exact c.chart.tangent_eq_zero hz₀t
      (fderiv_eq_zero_of_formallyUnramified φ hφ q z₀ v hdq hzero)
  -- the derivative is invertible
  have hdim' : Module.finrank ℂ (Fin (m + r) → ℂ) =
      Module.finrank ℂ ((Fin m → ℂ) × (Fin r → ℂ)) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective (fderiv ℂ h z₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
      (f := (fderiv ℂ h z₀).toLinearMap)).1 hinj
  let L : (Fin (m + r) → ℂ) ≃L[ℂ] (Fin m → ℂ) × (Fin r → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ h z₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : (Fin (m + r) → ℂ) →L[ℂ] (Fin m → ℂ) × (Fin r → ℂ)) z₀ := by
    have hcoe : (L : (Fin (m + r) → ℂ) →L[ℂ] (Fin m → ℂ) × (Fin r → ℂ)) = fderiv ℂ h z₀ := by
      ext1 v
      rfl
    rw [hcoe]
    exact ((hhO z₀ hz₀O).contDiffAt (hOopen.mem_nhds hz₀O)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  obtain ⟨E, hEh, hz₀E, hEO, hEsymm⟩ :=
    exists_openPartialHomeomorph_of_contDiffOn hOopen hhO hz₀O hL
  have hEcont : ContDiffOn ℂ 2 E E.source := by
    rw [hEh]
    exact hhO.mono hEO
  refine ⟨c.toOpenPartialHomeomorph.trans E, ?_, c.isRegularChart.trans hEcont hEsymm, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, PointChart.toOpenPartialHomeomorph_source]
    refine ⟨hyc, ?_⟩
    rw [mem_preimage, PointChart.toOpenPartialHomeomorph_apply]
    exact hz₀E
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, PointChart.toOpenPartialHomeomorph_source,
      mem_inter_iff, mem_preimage, PointChart.toOpenPartialHomeomorph_apply] at hx
    have hxO := hEO hx.2
    have hcx : c.ofCoord (c.toCoord x) = x := c.ofCoord_toCoord hx.1
    have hxρ : x ≫ ρ ∈ cS.source := by
      have := hxO.2
      simp only [mem_preimage] at this
      rwa [hcx] at this
    refine ⟨hxρ, ?_⟩
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      PointChart.toOpenPartialHomeomorph_apply, hEh]
    show cS.toCoord (c.ofCoord (c.toCoord x) ≫ ρ) = cS.toCoord (x ≫ ρ)
    rw [hcx]

end Langlands.AlgebraicGeometry.PointManifold
