import Langlands.Representation.RealReductive.CartanPolar

/-! # The Cartan decomposition with its exponential charts -/

noncomputable section

open Filter Function
open scoped ContDiff Manifold Topology

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

/-- A homeomorphism is smooth in both directions for the charts it transports. -/
private theorem contMDiff_homeomorph_chartedSpace {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] (e : M ≃ₜ N) (n : WithTop ℕ∞) :
    letI := e.chartedSpace (H := E)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n e ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm := by
  let := e.chartedSpace (H := E)
  let I := 𝓘(ℝ, E)
  have hpre (y : N) : e.surjective.hasRightInverse.choose y = e.symm y :=
    e.injective ((e.surjective.hasRightInverse.choose_spec y).trans (e.apply_symm_apply y).symm)
  have hchart (x : M) : chartAt E (e x) =
      (e.isLocalHomeomorph.localInverseAt x).trans (chartAt E x) := by
    change (e.isLocalHomeomorph.localInverseAt
      (e.surjective.hasRightInverse.choose (e x))).trans
      (chartAt E (e.surjective.hasRightInverse.choose (e x))) = _
    rw [hpre, e.symm_apply_apply]
  constructor
  · intro x
    rw [contMDiffAt_iff_target]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hid : ContMDiffAt I I n (id : M → M) x := contMDiffAt_id
    have h := (contMDiffAt_iff_target.mp hid).2
    refine h.congr_of_eventuallyEq ?_
    let l := e.isLocalHomeomorph.localInverseAt x
    have hl := l.open_target.mem_nhds e.isLocalHomeomorph.self_mem_localInverseAt_target
    filter_upwards [hl] with y hy
    have hy' : l (e y) = y := by
      simpa only [l, IsLocalHomeomorph.localInverseAt_symm] using l.right_inv hy
    change I (chartAt E (e x) (e y)) = I (chartAt E x y)
    rw [hchart, OpenPartialHomeomorph.trans_apply]
    change I (chartAt E x (l (e y))) = I (chartAt E x y)
    rw [hy']
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [contMDiffAt_iff_source]
    have hs : ⇑(extChartAt I (e x)).symm = e ∘ (extChartAt I x).symm := by
      simp only [extChartAt_coe_symm, hchart, OpenPartialHomeomorph.coe_trans_symm,
        IsLocalHomeomorph.localInverseAt_symm, Function.comp_assoc]
    have heq : extChartAt I (e x) (e x) = extChartAt I x x := by
      change I (chartAt E (e x) (e x)) = I (chartAt E x x)
      rw [hchart, OpenPartialHomeomorph.trans_apply,
        IsLocalHomeomorph.localInverseAt_apply_self]
    have hid : ContMDiffAt I I n (id : M → M) x := contMDiffAt_id
    rw [hs, heq, ← Function.comp_assoc, e.symm_comp_self]
    exact contMDiffAt_iff_source.mp hid

namespace RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private def cartanVector (g : G) : R.pSpace :=
  (2 : ℝ)⁻¹ •
    ⟨⟨R.logGram g, R.logGram_mem_lieAlgebra g⟩, R.mem_pSpace.mpr (R.dagger_logGram g)⟩

private theorem cartanVector_val (g : G) :
    ((R.cartanVector g : R.lieAlgebra) : A) = (2 : ℝ)⁻¹ • R.logGram g :=
  rfl

private theorem dagger_exp_toUnits (X : R.pSpace) :
    R.dagger.units (R.toUnits (R.exp (X : R.lieAlgebra))) =
      R.toUnits (R.exp (X : R.lieAlgebra)) := by
  apply Units.ext
  rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp,
    R.mem_pSpace.mp X.property]

private theorem cartanVector_square (g : G) :
    R.toUnits (R.exp (R.cartanVector g : R.lieAlgebra)) *
        R.toUnits (R.exp (R.cartanVector g : R.lieAlgebra)) =
      R.dagger.units (R.toUnits g) * R.toUnits g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, R.coe_toUnits_exp, AlgebraInvolution.units_val]
  rw [← exp_add_of_commute' (Commute.refl _), ← two_smul ℝ, R.cartanVector_val, smul_smul]
  simpa using R.exp_logGram g

private def cartanKFactor (g : G) : R.maximalCompact := by
  let X := R.cartanVector g
  let a := R.toUnits g
  let u := R.toUnits (R.exp (X : R.lieAlgebra))
  refine ⟨g * (R.exp (X : R.lieAlgebra))⁻¹, (R.mem_maximalCompact_iff_dagger_mul_self _).mpr ?_⟩
  have hku : R.toUnits (g * (R.exp (X : R.lieAlgebra))⁻¹) = a * u⁻¹ := by simp [a, u]
  rw [hku]
  change ((R.dagger.units (a * u⁻¹) * (a * u⁻¹) : Aˣ) : A) = 1
  apply congrArg Units.val (show _ = (1 : Aˣ) from ?_)
  rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_inv, R.dagger_exp_toUnits X]
  calc
    _ = u⁻¹ * (R.dagger.units a * a) * u⁻¹ := by simp only [u, mul_assoc]
    _ = 1 := by
      rw [← R.cartanVector_square g]
      simp [u, X]

private theorem cartanVector_cartanMap (k : R.maximalCompact) (X : R.pSpace) :
    R.cartanVector (R.cartanMap (k, X)) = X := by
  let x := ((X : R.lieAlgebra) : A)
  let z := R.cartanMap (k, X)
  have hσ : R.dagger x = x := R.mem_pSpace.mp X.property
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  have hsq :
      R.dagger (R.toUnits z : A) * (R.toUnits z : A) = NormedSpace.exp ((2 : ℝ) • x) := by
    dsimp only [z]
    simp only [R.cartanMap_apply, map_mul, Units.val_mul, R.coe_toUnits_exp]
    change R.dagger ((R.toUnits (k : G) : A) * NormedSpace.exp x) *
      ((R.toUnits (k : G) : A) * NormedSpace.exp x) = _
    rw [R.dagger.apply_mul, involution_apply_exp, hσ, two_smul ℝ,
      exp_add_of_commute' (Commute.refl x)]
    calc
      _ = NormedSpace.exp x * (R.dagger (R.toUnits (k : G) : A) * (R.toUnits (k : G) : A)) *
          NormedSpace.exp x := by simp only [mul_assoc]
      _ = _ := by rw [hk, mul_one]
  have hlog := R.logGram_eq_of_exp z (x := (2 : ℝ) • x)
    (by rw [R.dagger.apply_smul, hσ]) hsq.symm
  apply Subtype.ext
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • R.logGram z = x
  rw [hlog, smul_smul]
  norm_num

private def cartanEquiv : (R.maximalCompact × R.pSpace) ≃ G where
  toFun := R.cartanMap
  invFun g := (R.cartanKFactor g, R.cartanVector g)
  left_inv := by
    rintro ⟨k, X⟩
    have hX := R.cartanVector_cartanMap k X
    apply Prod.ext
    · apply Subtype.ext
      change R.cartanMap (k, X) * (R.exp (R.cartanVector (R.cartanMap (k, X)) : R.lieAlgebra))⁻¹
        = (k : G)
      rw [hX]
      simp
    · exact hX
  right_inv := by
    intro g
    change (g * (R.exp (R.cartanVector g : R.lieAlgebra))⁻¹) *
      R.exp (R.cartanVector g : R.lieAlgebra) = g
    simp

private def cartanDiffeomorph :
    letI := R.expChartedSpace
    letI := R.compactChartedSpace
    Diffeomorph (𝓘(ℝ, R.compactLieAlgebra).prod 𝓘(ℝ, R.pSpace)) 𝓘(ℝ, R.lieAlgebra)
      (R.maximalCompact × R.pSpace) G ∞ := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.rangeChartedSpace
  let eK := rangeHomeomorph R.isClosedEmbedding_compactToUnits
  let hK : IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
    isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range
  let := hK.chartedSpace
  let I := 𝓘(ℝ, R.lieAlgebra)
  let J := 𝓘(ℝ, R.compactLieAlgebra)
  let P := 𝓘(ℝ, R.pSpace)
  obtain ⟨hG, hGsymm⟩ := R.contMDiff_rangeEquiv_and_symm ∞
  obtain ⟨hKsymm, hKrange⟩ :=
    contMDiff_homeomorph_chartedSpace (E := R.compactLieAlgebra) eK.toHomeomorph.symm ∞
  have hKinv : ContMDiff J J ∞ eK.symm := hKsymm
  have hvalG : ContMDiff I 𝓘(ℝ, A) ∞ (fun g : G => (R.toUnits g : A)) :=
    (R.isExpLieAlgebra.contMDiff_val ∞).comp hG
  have hvalK : ContMDiff J 𝓘(ℝ, A) ∞ (fun k : R.maximalCompact => (R.toUnits (k : G) : A)) :=
    (hK.contMDiff_val ∞).comp hKrange
  let inclusion := R.lieAlgebra.toSubmodule.subtypeL.comp R.pSpace.subtypeL
  refine ⟨R.cartanEquiv, ?_, ?_⟩
  · change ContMDiff (J.prod P) I ∞ R.cartanMap
    have h₁ : ContMDiff (J.prod P) 𝓘(ℝ, A) ∞
        (fun q : R.maximalCompact × R.pSpace => (R.toUnits (q.1 : G) : A)) :=
      hvalK.comp contMDiff_fst
    have h₂ : ContMDiff (J.prod P) 𝓘(ℝ, A) ∞
        (fun q : R.maximalCompact × R.pSpace => NormedSpace.exp (inclusion q.2)) :=
      ((contDiff_exp A).comp inclusion.contDiff).comp_contMDiff contMDiff_snd
    have hprod := contDiff_mul.comp_contMDiff (h₁.prodMk_space h₂)
    have h : ContMDiff (J.prod P) I ∞ (R.rangeEquiv ∘ R.cartanMap) := by
      intro q
      apply R.isExpLieAlgebra.contMDiffAt_of_val
      convert hprod q using 1
      funext y
      change (R.toUnits (R.cartanMap y) : A) = _
      simp only [cartanMap, map_mul, Units.val_mul, coe_toUnits_exp]
      rfl
    convert hGsymm.comp h using 1
    funext q
    exact (R.rangeEquiv.symm_apply_apply _).symm
  · have hvector : ContMDiff I P ∞ R.cartanVector := by
      intro g
      obtain ⟨f, hf, he⟩ := R.exists_logGram_extension g
      let projectP : R.lieAlgebra →L[ℝ] R.pSpace :=
        (R.pSpace.projectionOnto _ (Submodule.exists_isCompl R.pSpace).choose_spec).toContinuousLinearMap
      let project := projectP.comp (subspaceProj R.lieAlgebra.toSubmodule)
      have hproject : ContDiff ℝ ∞ (fun a : A => (2 : ℝ)⁻¹ • project a) :=
        ((2 : ℝ)⁻¹ • project).contDiff
      refine ((hproject.contDiffAt.comp _ hf).contMDiffAt.comp g (hvalG g)).congr_of_eventuallyEq ?_
      filter_upwards [he] with y hy
      change R.cartanVector y = (2 : ℝ)⁻¹ • project (f (R.toUnits y : A))
      rw [hy]
      let X : R.pSpace :=
        ⟨⟨R.logGram y, R.logGram_mem_lieAlgebra y⟩, R.mem_pSpace.mpr (R.dagger_logGram y)⟩
      change (2 : ℝ)⁻¹ • X =
        (2 : ℝ)⁻¹ • projectP (subspaceProj R.lieAlgebra.toSubmodule ((X : R.lieAlgebra) : A))
      have hX : projectP (X : R.lieAlgebra) = X := Submodule.projectionOnto_apply_left _ X
      rw [subspaceProj_coe, hX]
    have hneg : ContDiff ℝ ∞ (fun X : R.pSpace => NormedSpace.exp (-inclusion X)) :=
      (contDiff_exp A).comp inclusion.contDiff.neg
    have hprod := contDiff_mul.comp_contMDiff (hvalG.prodMk_space (hneg.comp_contMDiff hvector))
    have h : ContMDiff I J ∞ (eK ∘ R.cartanKFactor) := by
      intro g
      apply hK.contMDiffAt_of_val
      convert hprod g using 1
      funext y
      change (R.toUnits ((R.cartanKFactor y : R.maximalCompact) : G) : A) = _
      simp only [cartanKFactor, map_mul, map_inv, Units.val_mul, toUnits_exp, coe_expUnit_inv]
      rfl
    have hfactor : ContMDiff I J ∞ R.cartanKFactor := by
      convert hKinv.comp h using 1
      funext y
      exact (eK.symm_apply_apply _).symm
    exact hfactor.prodMk hvector

end RealReductiveGroup

/-- The Cartan map is a homeomorphism and a smooth diffeomorphism for the specified
exponential charts (Wallach 1988, Lemma 2.1.5 and Theorem 2.1.8(1)). -/
theorem cartanDecomposition : CartanDecompositionStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  let := R.expChartedSpace
  let := R.compactChartedSpace
  exact ⟨⟨R.cartanDiffeomorph.toHomeomorph, rfl⟩, ⟨R.cartanDiffeomorph, rfl⟩⟩

end Langlands.RealReductive
