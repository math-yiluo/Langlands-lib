import Langlands.Stabilization.Ordinary.RealizedTests
import Langlands.Analysis.LocalSmoothCutoff
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Global.InfinitePlaceRealizationSmooth
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.Representation.Plancherel.RationalMatrixNormComparison

/-! # Smoothness of ordinary transfer tensors on the height domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.RestrictedTensor
open scoped CategoryTheory.MonObj Classical Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Ordinary.RealizedTests

open Langlands.LinearLieGroup

/-- Recover points near `x` by a map on the whole ambient algebra whose matrix
values are smooth. The cutoff is applied before exponentiating. -/
private theorem recoverClosedGroup {A H : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A] [Group H] [TopologicalSpace H]
    (r : H →* Aˣ) (hr : IsClosedEmbedding r) (x : H) :
    ∃ p : A → H, ContDiff ℝ ∞ (fun z => (r (p z)).val) ∧
      ∀ᶠ y in 𝓝 x, p (r y).val = y := by
  let G := r.range
  have hc : IsClosed (G : Set Aˣ) := hr.isClosed_range
  let L := lieSubmodule G hc
  have h : IsExpLieAlgebra G L := isExpLieAlgebra_of_isClosed G hc
  obtain ⟨K, hK, h1, hsub⟩ := exists_compact_subset h.isOpen_nhdOne h.one_mem_nhdOne
  obtain ⟨a, -, ha, -, hs⟩ := Langlands.Analysis.exists_contDiff_cutoff_smul
    h.isOpen_nhdOne hK hsub ((contDiffOn_expPartialHomeomorph_symm A).mono h.nhdOne_subset_target)
  let u (z : A) := ((r x)⁻¹).val * z
  let v (z : A) := subspaceProj L (a (u z) • (expPartialHomeomorph A).symm (u z))
  have hv : ContDiff ℝ ∞ v := (subspaceProj L).contDiff.comp
    (hs.comp (contDiff_const.mul contDiff_id))
  have hm (z : A) : r x * expUnit A (v z).val ∈ r.range :=
    G.mul_mem ⟨x, rfl⟩ (h.expUnit_mem _ (v z).property)
  choose p hp using fun z => show ∃ y, r y = r x * expUnit A (v z).val from hm z
  refine ⟨p, ?_, ?_⟩
  · simp only [hp, Units.val_mul]
    exact contDiff_const.mul ((contDiff_exp A).comp (L.subtypeL.contDiff.comp hv))
  · have ht : Tendsto (fun y => u (r y).val) (𝓝 x) (𝓝 1) := by
      have hcont : Continuous (fun y => u (r y).val) :=
        continuous_const.mul (Units.continuous_val.comp hr.continuous)
      simpa [u] using hcont.tendsto x
    have he : ∀ᶠ y in 𝓝 x, u (r y).val ∈ K := ht (mem_interior_iff_mem_nhds.mp h1)
    filter_upwards [he] with y hy
    let b : G := ⟨(r x)⁻¹ * r y, G.mul_mem (G.inv_mem ⟨x, rfl⟩) ⟨y, rfl⟩⟩
    have hb : (b.val : A) ∈ h.nhdOne := hsub hy
    have hvy : (v (r y).val).val = (expPartialHomeomorph A).symm (b.val : A) := by
      dsimp only [v]
      rw [show a (u (r y).val) = 1 from ha hy, one_smul]
      exact subspaceProj_of_mem (h.symm_mem_lie hb)
    apply hr.injective
    rw [hp, hvy, show expUnit A ((expPartialHomeomorph A).symm (b.val : A)) = b.val from
      Units.ext (h.exp_symm hb)]
    exact mul_inv_cancel_left _ _

attribute [local instance] Component.pointTopology GeometricTests.partTopology

/-- Smoothness of the matrix guarantees the required regular-coordinate
condition, including the rational to affine point comparison. -/
private theorem plotOfMatrix {k : Type} [RCLike k] (C : Component k)
    (c : k →+* ℂ) (hc : Isometry c) {n : ℕ} (ρ : MatrixRepresentation C.G (Fin n))
    (hρ : IsClosedSubgroup ρ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → C.points)
    (hp : ContDiff ℝ ∞ (fun z => (ρ.rationalMatrix (p z) : Matrix (Fin n) (Fin n) k))) :
    C.G.CoordinateSmooth (CommAlgCat.of k k) c 𝓘(ℝ, E)
      (fun z => GaloisPointComparison.rationalCoeffEquiv k C.G (p z)) := by
  let : CompleteSpace (Matrix (Fin n) (Fin n) k) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → k))
  let q := fun z => GaloisPointComparison.rationalCoeffEquiv k C.G (p z)
  have hq : C.G.CoordinateSmooth (CommAlgCat.of k k) (RingHom.id k) 𝓘(ℝ, E) q := by
    apply ρ.coordinateSmooth_of_postcomp hρ
    apply (GeneralLinear.coordinateSmooth_iff_contMDiff (Fin n) (CommRingCat.of k)
      (CommAlgCat.of k k) (RingHom.id k) 𝓘(ℝ, E) (fun z => q z ≫ ρ.hom.hom)).mpr
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    have he (z : E) : ρ.rationalMatrix (p z) = ρ.affineMatrix (CommAlgCat.of k k) (q z) := by
      rw [Langlands.Plancherel.rationalMatrix_eq_affineMatrix, show q z = _ from
        GaloisPointComparison.rationalCoeffEquiv_eq k C.G (p z)]
    simp_rw [he] at hp
    exact hp.contMDiff
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  exact fun a => L.contDiff.contMDiff.comp (hq a)

/-- A plot on all complex matrix entries that recovers the component locally. -/
private theorem recoverComponent {k : Type} [RCLike k] (C : Component k)
    (c : k →+* ℂ) (hc : Isometry c) (x : C.points) :
    ∃ (n : ℕ) (ρ : MatrixRepresentation C.G (Fin n)) (p : (Fin n × Fin n → ℂ) → C.points),
      C.G.CoordinateSmooth (CommAlgCat.of k k) c 𝓘(ℝ, Fin n × Fin n → ℂ)
        (fun z => GaloisPointComparison.rationalCoeffEquiv k C.G (p z)) ∧
      ∀ᶠ y in 𝓝 x, p (fun i => c ((ρ.rationalMatrix y).val i.1 i.2)) = y := by
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  obtain ⟨r, hr⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hc.injective)
  let : FiniteDimensional ℝ k := FiniteDimensional.of_injective L.toLinearMap hc.injective
  let := C.reductive.isAffineHom
  let : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  let : Smooth C.G.X.hom := C.reductive.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k C.G C.reductive.isAffineHom inferInstance
  let : CompleteSpace (Matrix (Fin n) (Fin n) k) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → k))
  let : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) k) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin n → k))
  obtain ⟨q, hq, he⟩ := recoverClosedGroup (H := C.points) (A := Matrix (Fin n) (Fin n) k)
    ρ.rationalMatrix (ρ.isClosedEmbedding_rationalMatrix hρ) x
  let R : (Fin n × Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) k :=
    { toFun := fun z => Matrix.of fun i j => r (z (i,j))
      map_add' := by intro z w; ext i j; exact map_add r _ _
      map_smul' := by intro t z; ext i j; exact map_smul r _ _ }
  refine ⟨n, ρ, q ∘ R, plotOfMatrix C c hc ρ hρ (q ∘ R)
    (hq.comp R.toContinuousLinearMap.contDiff), ?_⟩
  filter_upwards [he] with y hy
  have hR : R (fun i => c ((ρ.rationalMatrix y).val i.1 i.2)) = (ρ.rationalMatrix y).val := by
    ext i j
    exact LinearMap.congr_fun hr ((ρ.rationalMatrix y).val i j)
  rw [Function.comp_apply, hR, hy]

variable {F : Type} [Field F] [NumberField F]

/-- A joint plot-smooth function is locally a globally smooth function of
matrix entries from all the infinite places together. -/
theorem jointSmoothCoordinates (A : InfiniteData F) (j : A.Label) (f : A.Points j → ℂ)
    (hf : f ∈ A.smooth j) (x : A.Points j) :
    ∃ (n : NumberField.InfinitePlace F → ℕ)
      (ρ : ∀ w, MatrixRepresentation ((A w).C (j w)).G (Fin (n w)))
      (φ : ((Σ w, Fin (n w) × Fin (n w)) → ℂ) → ℂ),
      ContDiff ℝ ∞ φ ∧ ∀ᶠ y in 𝓝 x, f y = φ (fun i =>
        NumberField.InfinitePlace.Completion.extensionEmbedding i.1
          (((ρ i.1).rationalMatrix (y i.1)).val i.2.1 i.2.2)) := by
  let (w : NumberField.InfinitePlace F) : RCLike w.Completion :=
    InfinitePlaceGroupPoints.completionRCLike F w
  choose n ρ p hp he using fun w : NumberField.InfinitePlace F =>
    recoverComponent (k := w.Completion) ((A w).C (j w))
      (NumberField.InfinitePlace.Completion.extensionEmbedding w)
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w) (x w)
  let I := Σ w, Fin (n w) × Fin (n w)
  let π (w : NumberField.InfinitePlace F) (z : I → ℂ) : Fin (n w) × Fin (n w) → ℂ :=
    fun i => z ⟨w, i⟩
  let P (z : I → ℂ) : A.Points j := fun w => p w (π w z)
  have hP : A.IsPlot (E := I → ℂ) j P := by
    intro w
    have hπ : ContDiff ℝ ∞ (π w) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I => ℂ) ⟨w, i⟩
    exact fun a => (hp w a).comp hπ.contMDiff
  refine ⟨n, ρ, f ∘ P, contMDiff_iff_contDiff.mp (hf (I → ℂ) (I → ℂ) P hP), ?_⟩
  filter_upwards [eventually_all.mpr fun w => ((continuous_apply w).tendsto x).eventually
    (he w)] with y hy
  exact congrArg f (funext fun w => (hy w).symm)

open LocalLabels

variable (F)

/-- The restriction of an elementary tensor of ordinary transfer tests to the
height domain is smooth in archimedean matrix coordinates. -/
theorem smooth (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character)
    (Lv : TransferLevels G) (V : Finset (Place F)) : SmoothStatement F G Z ζ Lv V := by
  intro harch f j x
  let lab : (Lv.tests ζ).infinite.Label := fun w => j ⟨.inl w, harch w⟩
  let arch : Z.domain V j → (Lv.tests ζ).infinite.Points lab :=
    fun y w => y.val ⟨Sum.inl w, harch w⟩
  have proj (v : ↥V) : Continuous (fun y : Z.domain V j => y.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  have harch' : Continuous arch := continuous_pi fun w => proj ⟨.inl w, harch w⟩
  let g := f ⟨none, none_mem_blocks V⟩ lab
  obtain ⟨n, ρ, φ, hφ, he⟩ := jointSmoothCoordinates (Lv.tests ζ).infinite lab
    g.val g.property.1 (arch x)
  let I := Σ w, Fin (n w) × Fin (n w)
  let c (i : I) (y : Z.domain V j) := NumberField.InfinitePlace.Completion.extensionEmbedding i.1
    (((ρ i.1).rationalMatrix (arch y i.1)).val i.2.1 i.2.2)
  have hc (i : I) : GeometricTests.ArchEntry (c i) := by
    refine ⟨i.1, harch i.1, 1, n i.1, ρ i.1, i.2.1, i.2.2, fun y => ?_⟩
    rw [one_mul]
    rfl
  let fin (y : Z.domain V j) (p : ↥V.toRight) :=
    (ofLevels Lv ζ).block harch j y.val ⟨some p.1, (some_mem_blocks V p.1).mpr
      (Finset.mem_toRight.mp p.2)⟩
      (f ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩)
  have hf : ∀ᶠ y in 𝓝 x, ∀ p, fin y p = fin x p := by
    refine eventually_all.mpr fun p => ?_
    let v : ↥V := ⟨Sum.inr p.1, Finset.mem_toRight.mp p.2⟩
    let t : (Lv.tests ζ (.inr p.1)).Test :=
      f ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩
    have ht : IsLocallyConstant (t (j v)).val := (t (j v)).property.1
    exact ((proj v).tendsto x).eventually (ht.eventually_eq (x.val v))
  refine ⟨I, inferInstance, c, fun z => φ z * ∏ p, fin x p, hc, hφ.mul contDiff_const, ?_⟩
  filter_upwards [(harch'.tendsto x).eventually he, hf] with y hy hyf
  rw [geometric_tprod, prod_blocks]
  change g.val (arch y) * (∏ p, fin y p) = φ (fun i => c i y) * ∏ p, fin x p
  exact congrArg₂ (· * ·) hy (Finset.prod_congr rfl fun p _ => hyf p)

end Langlands.Stabilization.Ordinary.RealizedTests
