import Langlands.Global.InfiniteAdelicChartFormula
import Langlands.Global.InfinitePlaceMatrixRealization
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Dynamic.GeneralLinearTranslation
import Langlands.Analysis.PolynomialTranslateApproximation
import Langlands.Analysis.ChartFormulaSmoothExtension

/-! # Polynomial translate approximation on the infinite adelic point group

For a connected reductive group `G` over a number field `F`, choose at every infinite place `v`
a closed matrix realization of the base change `G_v`. The real and imaginary parts of the matrix
entries and inverse-matrix entries give a closed embedding of `G(F ⊗ ℝ)` into a real vector
space. In these coordinates, left translation by a group element is linear in the coordinates of
that element, and the charts of the published atlas are rational functions. A smooth compactly
supported function on `G(F ⊗ ℝ)` therefore has uniform approximations by functions whose left
translates by a compact subgroup span spaces of polynomially bounded dimension.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme Langlands.GroupScheme.General Langlands.GroupScheme.GeneralLinear
open Langlands.AlgebraicGeometry.PointManifold.General

section Helpers

/-- A real linear functional on `M → ℝ` is a complex polynomial of total degree at most one in
the coordinates. -/
private theorem exists_mvPolynomial_of_linearMap {M : Type} [Fintype M] [DecidableEq M]
    (u : (M → ℝ) →ₗ[ℝ] ℝ) :
    ∃ Q : MvPolynomial M ℂ, Q.totalDegree ≤ 1 ∧
      ∀ x : M → ℝ, ((u x : ℝ) : ℂ) = Q.eval fun m => (x m : ℂ) := by
  refine ⟨∑ m, MvPolynomial.C ((u fun j => if m = j then 1 else 0 : ℝ) : ℂ) *
    MvPolynomial.X m, ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  · rw [u.pi_apply_eq_sum_univ x, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_eq_mul, Complex.ofReal_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    ring

/-- Polynomials in smooth functions are smooth. -/
private theorem contDiff_aeval {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Type*}
    (z : σ → V → 𝕜) (hz : ∀ s, ContDiff ℝ ∞ (z s)) (P : MvPolynomial σ 𝕜) :
    ContDiff ℝ ∞ fun x => MvPolynomial.aeval (fun s => z s x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hz s)

end Helpers

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

set_option synthInstance.checkSynthOrder false in
attribute [local instance] InfinitePlaceGroupPoints.completionRCLike

/-- Index set of the real realization coordinates: an infinite place, a matrix entry or
inverse-matrix entry, and the real part (`false`) or imaginary part (`true`). -/
abbrev RealizationIndex (N : InfinitePlace F → ℕ) : Type :=
  Σ v : InfinitePlace F, Coordinate (Fin (N v)) × Bool

/-- The matrix entries and inverse-matrix entries of place-wise realizations. -/
def realizationValues {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (g : InfiniteAdelicGroupPoints F G) (v : InfinitePlace F) (s : Coordinate (Fin (N v))) :
    v.Completion :=
  values (InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v) (atPlace F G v g)) s

/-- The real and imaginary parts of the realization values. -/
def realizationCoordinates {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (g : InfiniteAdelicGroupPoints F G) : RealizationIndex F N → ℝ := fun j =>
  if j.2.2 then RCLike.im (realizationValues F G ρ g j.1 j.2.1)
  else RCLike.re (realizationValues F G ρ g j.1 j.2.1)

/-- A realization value recombined from its real and imaginary coordinates. -/
def recombine {N : InfinitePlace F → ℕ} (v : InfinitePlace F) (s : Coordinate (Fin (N v))) :
    (RealizationIndex F N → ℝ) →L[ℝ] v.Completion :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealizationIndex F N => ℝ)
      ⟨v, s, false⟩).smulRight (1 : v.Completion) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealizationIndex F N => ℝ)
      ⟨v, s, true⟩).smulRight (RCLike.I : v.Completion)

omit [NumberField F] in
/-- Explicit form of the recombination map. -/
theorem recombine_apply {N : InfinitePlace F → ℕ} (v : InfinitePlace F)
    (s : Coordinate (Fin (N v))) (x : RealizationIndex F N → ℝ) :
    recombine F v s x =
      (x ⟨v, s, false⟩ : v.Completion) + (x ⟨v, s, true⟩ : v.Completion) * RCLike.I := by
  simp [recombine, RCLike.real_smul_eq_coe_mul]

omit [NumberField F] in
/-- Recombining the real coordinates of a point gives back its realization values. -/
theorem recombine_realizationCoordinates {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (g : InfiniteAdelicGroupPoints F G) (v : InfinitePlace F) (s : Coordinate (Fin (N v))) :
    recombine F v s (realizationCoordinates F G ρ g) = realizationValues F G ρ g v s := by
  rw [recombine_apply]
  simp only [realizationCoordinates, Bool.false_eq_true, ↓reduceIte]
  exact RCLike.re_add_im _

omit [NumberField F] in
/-- The realization values of `k⁻¹ * y`, as matrix products. -/
theorem realizationValues_inv_mul {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (k y : InfiniteAdelicGroupPoints F G) (v : InfinitePlace F) (i j : Fin (N v)) :
    realizationValues F G ρ (k⁻¹ * y) v (.entry i j) =
        ∑ l, realizationValues F G ρ k v (.inverseEntry i l) *
          realizationValues F G ρ y v (.entry l j) ∧
      realizationValues F G ρ (k⁻¹ * y) v (.inverseEntry i j) =
        ∑ l, realizationValues F G ρ y v (.inverseEntry i l) *
          realizationValues F G ρ k v (.entry l j) := by
  simp only [realizationValues, map_mul, map_inv, values]
  constructor
  · rw [Units.val_mul, Matrix.mul_apply]
  · rw [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_apply]

omit [NumberField F] in
/-- Each realization value of `k⁻¹ * y` is a real-linear function of the coordinates of `k`. -/
theorem exists_linearMap_realizationValues_inv_mul {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (y : InfiniteAdelicGroupPoints F G) (v : InfinitePlace F) (s : Coordinate (Fin (N v))) :
    ∃ u : (RealizationIndex F N → ℝ) →ₗ[ℝ] v.Completion, ∀ k : InfiniteAdelicGroupPoints F G,
      realizationValues F G ρ (k⁻¹ * y) v s = u (realizationCoordinates F G ρ k) := by
  cases s with
  | entry i j =>
    refine ⟨∑ l, realizationValues F G ρ y v (.entry l j) •
      (recombine F v (.inverseEntry i l)).toLinearMap, fun k => ?_⟩
    rw [(realizationValues_inv_mul F G ρ k y v i j).1, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, recombine_realizationCoordinates,
      smul_eq_mul, mul_comm]
  | inverseEntry i j =>
    refine ⟨∑ l, realizationValues F G ρ y v (.inverseEntry i l) •
      (recombine F v (.entry l j)).toLinearMap, fun k => ?_⟩
    rw [(realizationValues_inv_mul F G ρ k y v i j).2, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, recombine_realizationCoordinates,
      smul_eq_mul]

/-- Each real coordinate of `k⁻¹ * y` is a complex polynomial of total degree at most one in the
coordinates of `k`. -/
theorem exists_mvPolynomial_realizationCoordinates_inv_mul {N : InfinitePlace F → ℕ}
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (y : InfiniteAdelicGroupPoints F G) (j : RealizationIndex F N) :
    ∃ Q : MvPolynomial (RealizationIndex F N) ℂ, Q.totalDegree ≤ 1 ∧
      ∀ k : InfiniteAdelicGroupPoints F G,
        ((realizationCoordinates F G ρ (k⁻¹ * y) j : ℝ) : ℂ) =
          Q.eval fun m => (realizationCoordinates F G ρ k m : ℂ) := by
  classical
  obtain ⟨v, s, b⟩ := j
  obtain ⟨u, hu⟩ := exists_linearMap_realizationValues_inv_mul F G ρ y v s
  obtain ⟨Q, hQ, hQu⟩ := exists_mvPolynomial_of_linearMap
    (((if b then RCLike.imLm else RCLike.reLm) : v.Completion →ₗ[ℝ] ℝ).comp u)
  refine ⟨Q, hQ, fun k => ?_⟩
  rw [← hQu]
  cases b <;> simp [realizationCoordinates, hu, RCLike.reLm_coe, RCLike.imLm_coe]

omit [NumberField F] in
/-- The realization of a closed representation is a closed embedding. -/
theorem isClosedEmbedding_realizationMatrix {N : InfinitePlace F → ℕ}
    [∀ v, IsAffine (InfinitePlaceGroupPoints.completionBaseChange F G v).X.left]
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (hρ : ∀ v, IsClosedSubgroup (ρ v)) (v : InfinitePlace F) :
    IsClosedEmbedding (InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v)) := by
  let := (InfinitePlaceGroupPoints.completionBaseChange F G v).affinePointsTopologicalSpace
    (CommAlgCat.of v.Completion v.Completion)
  exact ((ρ v).isClosedEmbedding_affineMatrix (CommAlgCat.of v.Completion v.Completion)
      (hρ v)).comp
    (InfinitePlaceGroupPoints.completionBaseChangeHomeomorph F G v).toHomeomorph.isClosedEmbedding

omit [NumberField F] in
/-- The realization coordinates are continuous. -/
theorem continuous_realizationCoordinates {N : InfinitePlace F → ℕ}
    [∀ v, IsAffine (InfinitePlaceGroupPoints.completionBaseChange F G v).X.left]
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (hρ : ∀ v, IsClosedSubgroup (ρ v)) :
    Continuous (realizationCoordinates F G ρ) := by
  refine continuous_pi fun j => ?_
  obtain ⟨v, s, b⟩ := j
  have hR : Continuous fun g : InfiniteAdelicGroupPoints F G =>
      InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v) (atPlace F G v g) :=
    (isClosedEmbedding_realizationMatrix F G ρ hρ v).continuous.comp (atPlace F G v).continuous
  have hs : Continuous fun g => realizationValues F G ρ g v s := by
    cases s with
    | entry i j =>
      exact (Units.continuous_val.comp hR).matrix_elem i j
    | inverseEntry i j =>
      exact (Units.continuous_coe_inv.comp hR).matrix_elem i j
  cases b
  · exact RCLike.continuous_re.comp hs
  · exact RCLike.continuous_im.comp hs

omit [NumberField F] in
/-- The realization coordinates are a topological embedding. -/
theorem isEmbedding_realizationCoordinates {N : InfinitePlace F → ℕ}
    [∀ v, IsAffine (InfinitePlaceGroupPoints.completionBaseChange F G v).X.left]
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (hρ : ∀ v, IsClosedSubgroup (ρ v)) :
    IsEmbedding (realizationCoordinates F G ρ) := by
  let r : (RealizationIndex F N → ℝ) → ((v : InfinitePlace F) →
      Matrix (Fin (N v)) (Fin (N v)) v.Completion ×
        (Matrix (Fin (N v)) (Fin (N v)) v.Completion)ᵐᵒᵖ) := fun x v =>
    (Matrix.of fun i j => recombine F v (.entry i j) x,
      MulOpposite.op (Matrix.of fun i j => recombine F v (.inverseEntry i j) x))
  have hr : Continuous r := by
    refine continuous_pi fun v => Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · exact continuous_pi fun i => continuous_pi fun j => (recombine F v (.entry i j)).continuous
    · exact continuous_pi fun i => continuous_pi fun j =>
        (recombine F v (.inverseEntry i j)).continuous
  let e : InfiniteAdelicGroupPoints F G → ((v : InfinitePlace F) →
      Matrix (Fin (N v)) (Fin (N v)) v.Completion ×
        (Matrix (Fin (N v)) (Fin (N v)) v.Completion)ᵐᵒᵖ) := fun g v =>
    Units.embedProduct _ (InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v) (atPlace F G v g))
  have he : r ∘ realizationCoordinates F G ρ = e := by
    funext g v
    simp only [Function.comp_apply, r, e, recombine_realizationCoordinates]
    rfl
  have heEmb : IsEmbedding e := by
    have h1 : IsEmbedding (Pi.map fun v (h : InfinitePlaceGroupPoints F G v) =>
        Units.embedProduct _ (InfinitePlaceGroupPoints.realizationMatrix F G v (ρ v) h)) :=
      IsEmbedding.piMap fun v =>
        Units.isEmbedding_embedProduct.comp (isClosedEmbedding_realizationMatrix F G ρ hρ v).isEmbedding
    exact h1.comp (completions F G).toHomeomorph.isEmbedding
  rw [← he] at heEmb
  exact IsEmbedding.of_comp (continuous_realizationCoordinates F G ρ hρ) hr heEmb

/-- **Chart formula.** Every chart of `G(F ⊗ ℝ)` is, on its source, a smooth function of the
realization coordinates, defined on an open set containing their image. -/
theorem exists_chartFormula {N : InfinitePlace F → ℕ}
    [∀ v, IsAffine (InfinitePlaceGroupPoints.completionBaseChange F G v).X.left]
    (ρ : ∀ v, MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v)
      (Fin (N v)))
    (hρ : ∀ v, IsClosedSubgroup (ρ v)) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (y : InfiniteAdelicGroupPoints F G) :
    letI := smoothChartedSpace F G hsmooth
    ∃ (W : Set (RealizationIndex F N → ℝ)) (Ψ : (RealizationIndex F N → ℝ) → smoothModel F d),
      IsOpen W ∧ ContDiffOn ℝ ∞ Ψ W ∧
      ∀ w ∈ (chartAt (smoothModel F d) y).source, realizationCoordinates F G ρ w ∈ W ∧
        chartAt (smoothModel F d) y w = Ψ (realizationCoordinates F G ρ w) := by
  let := smoothChartedSpace F G hsmooth
  classical
  have hpoly : ∀ (v : InfinitePlace F)
      (b : Γ((InfinitePlaceGroupPoints.completionBaseChange F G v).X.left, ⊤)),
      ∃ P : MvPolynomial (Coordinate (Fin (N v))) v.Completion,
        ∀ g : InfiniteAdelicGroupPoints F G,
          regularEvaluation (affineBaseChangePointHomeomorph F v.Completion G (atPlace F G v g)) b =
            MvPolynomial.aeval (fun s => recombine F v s (realizationCoordinates F G ρ g)) P := by
    intro v b
    obtain ⟨P, hP⟩ := MatrixRepresentation.exists_polynomial_affinePointEvaluation (ρ v) (hρ v) b
    refine ⟨P, fun g => ?_⟩
    rw [regularEvaluation_affineBaseChangePointHomeomorph, hP]
    simp only [recombine_realizationCoordinates]
    rfl
  choose P hP using hpoly
  let c := fun v => placeRegularChart F G hsmooth v (atPlace F G v y)
  let num := fun (v : InfinitePlace F) (k : Fin d) (x : RealizationIndex F N → ℝ) =>
    MvPolynomial.aeval (fun s => recombine F v s x) (P v ((c v).numerator k))
  let den := fun (v : InfinitePlace F) (k : Fin d) (x : RealizationIndex F N → ℝ) =>
    MvPolynomial.aeval (fun s => recombine F v s x) (P v ((c v).denominator k))
  have hsm : ∀ (v : InfinitePlace F)
      (b : Γ((InfinitePlaceGroupPoints.completionBaseChange F G v).X.left, ⊤)),
      ContDiff ℝ ∞ fun x : RealizationIndex F N → ℝ =>
        MvPolynomial.aeval (fun s => recombine F v s x) (P v b) := fun v b =>
    contDiff_aeval _ (fun s => (recombine F v s).contDiff) _
  refine ⟨{x | ∀ v k, den v k x ≠ 0}, fun x v k => num v k x / den v k x, ?_, ?_,
    fun w hw => ?_⟩
  · have : {x | ∀ v k, den v k x ≠ 0} = ⋂ v, ⋂ k, {x | den v k x ≠ 0} := by
      ext
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun (hsm v _).continuous continuous_const
  · refine contDiffOn_pi.2 fun v => contDiffOn_pi.2 fun k => ?_
    simp only [div_eq_mul_inv]
    exact (hsm v _).contDiffOn.mul ((hsm v _).contDiffOn.inv fun x hx => hx v k)
  · have hmem := (mem_extChartAt_source_iff F G hsmooth y w).mp (by rwa [extChartAt_source])
    refine ⟨Set.mem_ofPred.mpr fun v k => ?_, ?_⟩
    · have h := (c v).denominator_ne_zero _ (hmem v) k
      rwa [hP] at h
    · have hc : chartAt (smoothModel F d) y w =
          extChartAt 𝓘(ℝ, smoothModel F d) y w := rfl
      rw [hc, extChartAt_apply]
      funext v k
      have h := (c v).apply_eq _ (hmem v) k
      rw [hP, hP] at h
      exact h

/-- **Polynomial translate approximation on `G(F ⊗ ℝ)`.** Let `K` be a compact subgroup of the
infinite adelic points of a connected reductive group `G`, and `f` a smooth compactly supported
function. There is an exponent `e` such that for every `r` there are measurable approximants
`a n`, equal to `f` off a fixed compact set `S`, with `‖f - a n‖ ≤ C / (n + 1) ^ r`, whose left
`K`-translates `k ↦ a n (k⁻¹ * y)` lie in a space `E n` of dimension at most `B (n + 1) ^ e`. -/
theorem exists_translateApproximation [MeasurableSpace (InfiniteAdelicGroupPoints F G)]
    [OpensMeasurableSpace (InfiniteAdelicGroupPoints F G)]
    (hG : IsConnectedReductive G) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (K : Subgroup (InfiniteAdelicGroupPoints F G))
    (hK : IsCompact (K : Set (InfiniteAdelicGroupPoints F G)))
    (f : InfiniteAdelicGroupPoints F G → ℂ)
    (hf : letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f) :
    ∃ e : ℕ, ∀ r : ℕ, ∃ (B C : ℝ) (S : Set (InfiniteAdelicGroupPoints F G))
      (a : ℕ → InfiniteAdelicGroupPoints F G → ℂ) (E : ℕ → Submodule ℂ (K → ℂ)),
      0 ≤ B ∧ 0 ≤ C ∧ IsCompact S ∧ (∀ n, Measurable (a n)) ∧
      (∀ n y, y ∉ S → f y = a n y) ∧ (∀ n y, ‖f y - a n y‖ ≤ C / ((n : ℝ) + 1) ^ r) ∧
      (∀ n, FiniteDimensional ℂ (E n)) ∧
      (∀ n, (Module.finrank ℂ (E n) : ℝ) ≤ B * ((n : ℝ) + 1) ^ e) ∧
      (∀ n y, (fun k : K => a n ((k : InfiniteAdelicGroupPoints F G)⁻¹ * y)) ∈ E n) := by
  classical
  let := smoothChartedSpace F G hsmooth
  have : IsManifold 𝓘(ℝ, smoothModel F d) ∞ (InfiniteAdelicGroupPoints F G) :=
    smoothIsManifold F G hsmooth
  have : IsTopologicalGroup (InfiniteAdelicGroupPoints F G) :=
    G.affinePointsIsTopologicalGroup (CommAlgCat.of F (InfiniteAdeleRing F))
  have hH (v : InfinitePlace F) :
      IsConnectedReductive (InfinitePlaceGroupPoints.completionBaseChange F G v) :=
    InfinitePlaceGroupPoints.isConnectedReductive_completionBaseChange F G hG v
  let (v : InfinitePlace F) :
      IsAffine (InfinitePlaceGroupPoints.completionBaseChange F G v).X.left :=
    let : IsAffineHom (InfinitePlaceGroupPoints.completionBaseChange F G v).X.hom :=
      (hH v).isAffineHom
    isAffine_of_isAffineHom (InfinitePlaceGroupPoints.completionBaseChange F G v).X.hom
  have hρ (v : InfinitePlace F) : ∃ (n : ℕ)
      (ρ : MatrixRepresentation (InfinitePlaceGroupPoints.completionBaseChange F G v) (Fin n)),
      IsClosedSubgroup ρ := by
    let : Smooth (InfinitePlaceGroupPoints.completionBaseChange F G v).X.hom := (hH v).smooth
    exact affineLinearEmbeddingStatement v.Completion _ (hH v).isAffineHom inferInstance
  choose N ρ hρ using hρ
  have hemb := isEmbedding_realizationCoordinates F G ρ hρ
  have : T2Space (InfiniteAdelicGroupPoints F G) := hemb.t2Space
  obtain ⟨Φ, hΦ, hfΦ⟩ := Langlands.Analysis.exists_contDiff_extension_of_chartFormula
    (realizationCoordinates F G ρ) hemb.isInducing
    (fun y => exists_chartFormula F G ρ hρ hsmooth y) f hf hfc
  choose Q hQdeg hQ using fun y j => exists_mvPolynomial_realizationCoordinates_inv_mul F G ρ y j
  let S : Set (InfiniteAdelicGroupPoints F G) :=
    (fun p => p.1 * p.2) '' ((K : Set (InfiniteAdelicGroupPoints F G)) ×ˢ tsupport f)
  have hS : IsCompact S := (hK.prod hfc).image continuous_mul
  have hSinv : ∀ (k : K) (y : InfiniteAdelicGroupPoints F G),
      (k : InfiniteAdelicGroupPoints F G)⁻¹ * y ∈ S ↔ y ∈ S := by
    intro k y
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
      refine ⟨((k : InfiniteAdelicGroupPoints F G) * a, b), ⟨K.mul_mem k.2 ha, hb⟩, ?_⟩
      simp only at hab ⊢
      rw [mul_assoc, hab, mul_inv_cancel_left]
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
      refine ⟨((k : InfiniteAdelicGroupPoints F G)⁻¹ * a, b),
        ⟨K.mul_mem (K.inv_mem k.2) ha, hb⟩, ?_⟩
      simp only at hab ⊢
      rw [mul_assoc, hab]
  have hfS : ∀ y, y ∉ S → f y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    exact hy ⟨(1, y), ⟨K.one_mem, hy'⟩, one_mul y⟩
  obtain ⟨e, he⟩ := Langlands.Analysis.exists_polynomialTranslateApproximation
    (K := K) (fun k y => (k : InfiniteAdelicGroupPoints F G)⁻¹ * y)
    (realizationCoordinates F G ρ) hemb.continuous
    (fun k => realizationCoordinates F G ρ k) 1 Q hQdeg (fun k y j => hQ y j k)
    f Φ hΦ hfΦ S hS hSinv hfS
  refine ⟨e, fun r => ?_⟩
  obtain ⟨B, C, a, E, hB, hC, ha, haS, hfa, hE, hEdim, haE⟩ := he r
  exact ⟨B, C, S, a, E, hB, hC, hS, ha, haS, hfa, hE, hEdim, haE⟩

end Langlands.Global.InfiniteAdelicGroupPoints
