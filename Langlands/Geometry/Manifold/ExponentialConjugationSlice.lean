import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Langlands.Geometry.Manifold.BoundarylessExponential

/-! # Conjugation coordinates using the Lie group exponential -/

open Function Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompleteSpace E] [T2Space G] [FiniteDimensional ℝ E]

local notation "D" => conjugationDifference I
local notation "Slice(" g ")" => LinearMap.range (D g) × LinearMap.ker (D g)

/-- Conjugate the translated exponential of the fixed parameter by the
    exponential of the transverse parameter. -/
def exponentialConjugationSlice (g : G) (z : Slice(g)) : G :=
  let a := boundarylessExponential I (z.1 : E)
  let b := boundarylessExponential I (z.2 : E)
  a * (g * b) * a⁻¹

@[simp]
theorem exponentialConjugationSlice_zero (g : G) : exponentialConjugationSlice I g 0 = g := by
  simp [exponentialConjugationSlice]

theorem contMDiff_exponentialConjugationSlice (g : G) :
    ContMDiff 𝓘(ℝ, Slice(g)) I ∞ (exponentialConjugationSlice I g) := by
  let L : Slice(g) →L[ℝ] E :=
    (LinearMap.range (D g)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let M : Slice(g) →L[ℝ] E :=
    (LinearMap.ker (D g)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have ha := (contMDiff_boundarylessExponential (G := G) I).comp L.contDiff.contMDiff
  have hb := (contMDiff_boundarylessExponential (G := G) I).comp M.contDiff.contMDiff
  exact (ha.mul (contMDiff_const.mul hb)).mul ha.inv

private theorem mfderiv_exponentialConjugationSlice_eq (g : G) :
    mfderiv 𝓘(ℝ, Slice(g)) I (exponentialConjugationSlice I g) 0 =
      mfderiv 𝓘(ℝ, Slice(g)) I (boundarylessConjugationSlice I g) 0 := by
  let L : Slice(g) →L[ℝ] E :=
    (LinearMap.range (D g)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let M : Slice(g) →L[ℝ] E :=
    (LinearMap.ker (D g)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let a (z : Slice(g)) : G := boundarylessExponential I (L z)
  let b (z : Slice(g)) : G := boundarylessExponential I (M z)
  have ha : HasMFDerivAt 𝓘(ℝ, Slice(g)) I a 0 L := by
    have h := (hasMFDerivAt_boundarylessExponential_zero (G := G) I).comp 0 L.hasFDerivAt.hasMFDerivAt
    exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hb : HasMFDerivAt 𝓘(ℝ, Slice(g)) I b 0 M := by
    have h := (hasMFDerivAt_boundarylessExponential_zero (G := G) I).comp 0 M.hasFDerivAt.hasMFDerivAt
    exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  let a' (z : Slice(g)) : G := subspaceParameterProduct I (LinearMap.range (D g)) z.1
  let b' (z : Slice(g)) : G := subspaceParameterProduct I (LinearMap.ker (D g)) z.2
  have ha' : HasMFDerivAt 𝓘(ℝ, Slice(g)) I a' 0 L := by
    let F := ContinuousLinearMap.fst ℝ (LinearMap.range (D g)) (LinearMap.ker (D g))
    have h := (hasMFDerivAt_subspaceParameterProduct I (G := G) (LinearMap.range (D g))).comp
      (0 : Slice(g)) (F.hasFDerivAt.hasMFDerivAt)
    exact h
  have hb' : HasMFDerivAt 𝓘(ℝ, Slice(g)) I b' 0 M := by
    let F := ContinuousLinearMap.snd ℝ (LinearMap.range (D g)) (LinearMap.ker (D g))
    have h := (hasMFDerivAt_subspaceParameterProduct I (G := G) (LinearMap.ker (D g))).comp
      (0 : Slice(g)) (F.hasFDerivAt.hasMFDerivAt)
    exact h
  let m (p : G × G) := p.1 * (g * p.2) * p.1⁻¹
  have hm : ContMDiff (I.prod I) I ∞ m :=
    (contMDiff_fst.mul (contMDiff_const.mul contMDiff_snd)).mul contMDiff_fst.inv
  let K := (mfderiv (I.prod I) I m (1, 1)).comp (L.prod M)
  have hcomp {u v : Slice(g) → G}
      (hu : HasMFDerivAt 𝓘(ℝ, Slice(g)) I u 0 L)
      (hv : HasMFDerivAt 𝓘(ℝ, Slice(g)) I v 0 M)
      (hu₀ : u 0 = 1) (hv₀ : v 0 = 1) :
      HasMFDerivAt 𝓘(ℝ, Slice(g)) I (fun z => m (u z, v z)) 0 K := by
    have h : HasMFDerivAt (I.prod I) I m (u 0, v 0) (mfderiv (I.prod I) I m (1, 1)) := by
      rw [hu₀, hv₀]
      exact (hm.mdifferentiable (by simp) _).hasMFDerivAt
    exact h.comp 0 (hu.prodMk hv)
  have he := hcomp ha hb (by simp [a]) (by simp [b])
  have hp := hcomp ha' hb' (by simp [a']) (by simp [b'])
  exact he.mfderiv.trans hp.mfderiv.symm

omit [CompleteSpace E] [T2Space G] [FiniteDimensional ℝ E] in
private theorem localDiffeomorph_of_invertible_mfderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : F → G} {x : F} {A : F ≃L[ℝ] E}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f)
    (hd : HasMFDerivAt 𝓘(ℝ, F) I f x A.toContinuousLinearMap) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f x := by
  let c := (chartAt H (f x)).trans I.toHomeomorph.toOpenPartialHomeomorph
  let ψ : F → E := c ∘ f
  let U := f ⁻¹' c.source
  have hx : f x ∈ c.source := ⟨mem_chart_source H (f x), mem_univ _⟩
  have hU : IsOpen U := c.open_source.preimage hf.continuous
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    ((contMDiffOn_extChartAt (I := I) (x := f x)).comp hf.contMDiffOn (fun _ hz => hz.1)).contDiffOn
  have hdψ : HasFDerivAt ψ A.toContinuousLinearMap x := by
    have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (f x))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at hc
    have h := (hc.comp x hd).hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at h
    exact h
  let V := U ∩ (fderiv ℝ ψ) ⁻¹' {L | ContinuousLinearMap.IsInvertible L}
  have hV : IsOpen V := (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    change (fderiv ℝ ψ x).IsInvertible
    rw [hdψ.fderiv]
    exact ⟨A, rfl⟩
  have hs := hψ.contDiffAt (hU.mem_nhds hx)
  let e := (hs.toOpenPartialHomeomorph ψ hdψ (by simp)).restrOpen V hV
  let chart := e.trans c.symm
  have hxe : x ∈ e.source := ⟨hs.mem_toOpenPartialHomeomorph_source hdψ (by simp), hxV⟩
  have hxc : x ∈ chart.source := ⟨hxe, c.map_source hx⟩
  have hforward : EqOn f chart chart.source := fun _ hy => (c.left_inv hy.1.2.1).symm
  have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e.symm e.target := by
    intro y hy
    have hv : e.symm y ∈ V := (e.map_target hy).2
    obtain ⟨B, hB⟩ := hv.2
    have hdiff := hψ.contDiffAt (hU.mem_nhds hv.1)
    have hder : HasFDerivAt e B.toContinuousLinearMap (e.symm y) :=
      ((hdiff.differentiableAt (by simp)).hasFDerivAt).congr_fderiv hB.symm
    exact (e.contDiffAt_symm hy hder hdiff).contMDiffAt.contMDiffWithinAt
  refine ⟨{ toPartialEquiv := chart.toPartialEquiv
            open_source := chart.open_source
            open_target := chart.open_target
            contMDiffOn_toFun := hf.contMDiffOn.congr (fun y hy => (hforward hy).symm)
            contMDiffOn_invFun := ?_ }, hxc, hforward⟩
  exact hinv.comp ((contMDiffOn_extChartAt (I := I) (x := f x)).mono
    (fun _ hy => hy.1.1)) (fun _ hy => hy.2)

/-- A split adjoint element admits local conjugation coordinates with the
    genuine translated exponential in its fixed directions. -/
theorem isLocalDiffeomorphAt_exponentialConjugationSlice (g : G)
    (hg : IsCompl (LinearMap.range (D g)) (LinearMap.ker (D g))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Slice(g)) I ∞ (exponentialConjugationSlice I g) 0 := by
  let : CompleteSpace (Slice(g)) := FiniteDimensional.complete ℝ _
  have hinv := (isLocalDiffeomorphAt_boundarylessConjugationSlice I g hg).isInvertible_mfderiv
    (by simp)
  rw [← mfderiv_exponentialConjugationSlice_eq I g] at hinv
  obtain ⟨A, hA⟩ := hinv
  have h := contMDiff_exponentialConjugationSlice I g
  have hd := (h.mdifferentiable (by simp) 0).hasMFDerivAt
  exact localDiffeomorph_of_invertible_mfderiv I h (hd.congr_mfderiv hA.symm)

end Langlands.Geometry.Manifold
