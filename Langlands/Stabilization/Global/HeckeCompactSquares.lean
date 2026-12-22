import Langlands.TraceFormula.TwistedDiscrete.AdaptedFrame

/-! # Finitely many compact sums of squares on a Hecke type -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff TensorProduct
open Langlands.Global Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Archimedean

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe v

private theorem exists_derivativeExtension :
    ∃ D : (ℝ → ℂ) →ₗ[ℂ] ℂ, ∀ f, DifferentiableAt ℝ f 0 → D f = deriv f 0 := by
  let U : Submodule ℂ (ℝ → ℂ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      zero_mem' := differentiableAt_const _
      smul_mem' := fun a _ hf => DifferentiableAt.const_smul hf a }
  let d : U →ₗ[ℂ] ℂ :=
    { toFun := fun f => deriv f.val 0
      map_add' := fun f g => deriv_add f.property g.property
      map_smul' := fun a f => deriv_const_smul a f.property }
  obtain ⟨D, hD⟩ := d.exists_extend
  exact ⟨D, fun f hf => DFunLike.congr_fun hD (⟨f, hf⟩ : U)⟩

private def curveAction {H : Type*} [Group H] (D : (ℝ → ℂ) →ₗ[ℂ] ℂ) (c : ℝ → H) :
    Module.End ℂ (H → ℂ) where
  toFun f k := D (fun t => f ((c t)⁻¹ * k))
  map_add' f g := funext fun k =>
    map_add D (fun t => f ((c t)⁻¹ * k)) (fun t => g ((c t)⁻¹ * k))
  map_smul' a f := funext fun k => map_smul D a (fun t => f ((c t)⁻¹ * k))

private theorem finite_spectrum_on {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : Module.End ℂ U) (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    {s : ℂ | ∃ f : W, T.HasEigenvector s f.val}.Finite := by
  let S := {s : ℂ | ∃ f : W, T.HasEigenvector s f.val}
  choose f hf using (fun s : S => s.property)
  have hi := T.eigenvectors_linearIndependent S (fun s => (f s).val) hf
  exact Set.finite_coe_iff.mp (LinearIndependent.finite
    (show LinearIndependent ℂ f from LinearIndependent.of_comp W.subtype hi))

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {X : Fin n → smoothModel F d}
  {J : Finset (Fin n)} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I" => 𝓘(ℝ, smoothModel F d)

/-- Sum of the squares in the specified compact directions, without a sign change. -/
def compactSquares (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (J : Finset (Fin n)) (π : M →* (V →L[ℂ] V)) (y : V) : V :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  ∑ i ∈ J, lieDerivative I π (X i) (lieDerivative I π (X i) y)

private def profile (K : Subgroup M) (π : M →* (V →L[ℂ] V)) (w y : V) : K → ℂ :=
  fun k => ⟪π (k.val)⁻¹ y, w⟫_ℂ

private theorem curveAction_profile (D : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    (hD : ∀ f, DifferentiableAt ℝ f 0 → D f = deriv f 0)
    (π : M →* (V →L[ℂ] V)) (w y : V) (hy : y ∈ smoothDomain hs π)
    (c : ℝ → K) (h0 : (c 0).val = 1) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    let path := fun t => (c t).val
    ContMDiff 𝓘(ℝ) I ∞ path →
      curveAction D c (profile K π w y) =
        profile K π w (lieDerivative I π (mfderiv 𝓘(ℝ) I path 0 (1 : ℝ)) y) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let path := fun t => (c t).val
  dsimp only
  intro hc
  funext k
  let L : V →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    (((innerSL ℂ w).comp (π (k.val)⁻¹)).restrictScalars ℝ)
  have hL (z : V) : L z = ⟪π (k.val)⁻¹ z, w⟫_ℂ := inner_conj_symm _ _
  have he : (fun t => profile K π w y ((c t)⁻¹ * k)) = L ∘ (orbitMap π y ∘ path) := by
    funext t
    simp only [Function.comp_apply, hL, profile, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_rev, inv_inv, map_mul]
    rfl
  have hf : ContMDiff I 𝓘(ℝ, V) ∞ (orbitMap π y) := hy
  have hcomp := hf.comp hc
  have hd := L.differentiableAt.mdifferentiableAt.comp (0 : ℝ)
    (hcomp.mdifferentiableAt (by simp))
  change D (fun t => profile K π w y ((c t)⁻¹ * k)) = _
  have hder (f : ℝ → ℂ) : deriv f 0 = mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f 0 (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he, hD _ (mdifferentiableAt_iff_differentiableAt.mp hd), hder]
  erw [mfderiv_comp_apply 0 L.differentiableAt.mdifferentiableAt
      (hcomp.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq,
    mfderiv_comp_apply 0 (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  change L (mfderiv I 𝓘(ℝ, V) (orbitMap π y) ((c 0).val) _) = _
  rw [h0]
  exact hL _

/-- Possible eigenvalues of the compact sum of squares detected by a fixed
finite-dimensional coefficient space, uniformly in the representation.
The coefficient space need not be stable under translations. -/
theorem AdaptedFrame.exists_compactSpectrum (hX : AdaptedFrame hs K X J)
    (B : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ B] :
    ∃ S : Finset ℂ, ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (π : M →* (V →L[ℂ] V)) (w y : V) (z : ℂ), y ∈ smoothDomain hs π →
      (fun k : K => ⟪π (k.val)⁻¹ y, w⟫_ℂ) ∈ B → ⟪y, w⟫_ℂ ≠ 0 →
      compactSquares hs X J π y = z • y → z ∈ S := by
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨D, hD⟩ := exists_derivativeExtension
  choose c hc h0 hk hdir using (fun i : J => hX.2.1 i i.property)
  let p := fun i t => (⟨c i t, hk i t⟩ : K)
  let A := fun i => curveAction D (p i)
  let T := ∑ i : J, A i * A i
  have hfin := finite_spectrum_on T B
  refine ⟨hfin.toFinset.image star, ?_⟩
  intro V _ _ π w y z hy hB hne hz
  have hd (i : J) (x : V) (hx : x ∈ smoothDomain hs π) :
      A i (profile K π w x) = profile K π w (lieDerivative I π (X i.val) x) := by
    rw [← hdir i]
    exact curveAction_profile D hD π w x hx (p i) (h0 i) (hc i)
  have ht : T (profile K π w y) = star z • profile K π w y := by
    funext k
    have hsum : compactSquares hs X J π y =
        ∑ i : J, lieDerivative I π (X i.val) (lieDerivative I π (X i.val) y) := by
      exact (Finset.sum_attach J (fun i => lieDerivative I π (X i)
        (lieDerivative I π (X i) y))).symm.trans (by simp only [Finset.univ_eq_attach])
    calc
      _ = profile K π w (compactSquares hs X J π y) k := by
        rw [hsum]
        simp only [T, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
          hd _ _ hy, hd _ _ (isSmoothVector_lieDerivative I π _ hy)]
        simp only [profile, map_sum, sum_inner]
      _ = _ := by rw [hz]; simp only [profile, map_smul, inner_smul_left,
        Pi.smul_apply, smul_eq_mul, Complex.star_def]
  have hf : profile K π w y ≠ 0 := by
    intro h
    exact hne (by simpa [profile] using congrFun h 1)
  exact Finset.mem_image.mpr ⟨star z, hfin.mem_toFinset.mpr
    ⟨⟨_, hB⟩, Module.End.mem_eigenspace_iff.mpr ht, hf⟩, star_star z⟩

/-- The elliptic eigenvector equation determines the compact sum on that
vector from the scalar of the central signed sum. -/
theorem compactSquares_eq_of_signed (π : M →* (V →L[ℂ] V)) (y : V)
    (hy : y ∈ smoothDomain hs π) (a s : ℂ) (he : ellipticVector hs X π y = s • y)
    (ha :
      letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hs
      letI := smoothLieGroup F G hs
      letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
      (SmoothVectorManifold.envelopingAction I π (signedSquares hs X J) ⟨y, hy⟩ : V) = a • y) :
    compactSquares hs X J π y = ((1 - a - s) / 2) • y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let L := fun i => lieDerivative I π (X i)
  have hι (i : Fin n) (u : Langlands.Archimedean.smoothVectors I π) :
      (SmoothVectorManifold.envelopingAction I π
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X i : GroupLieAlgebra I M))) u : V) =
      L i u.val := by
    exact (SmoothVectorManifold.envelopingAction_ι_tmul I π 1 (X i) u).trans (one_smul _ _)
  have h : (∑ i, L i (L i y)) - (2 : ℂ) • compactSquares hs X J π y = a • y := by
    simp only [signedSquares, map_sub, map_sum, map_smul, pow_two, map_mul, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub,
      Submodule.coe_sum, Submodule.coe_smul, hι] at ha
    exact ha
  change y - (∑ i, L i (L i y)) = s • y at he
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [sub_smul, sub_smul, one_smul, ← h, ← he]
  abel

/-- The same upper bound works in all representations and for all central
scalars with a given lower bound on their real part. -/
theorem AdaptedFrame.exists_ellipticBound (hX : AdaptedFrame hs K X J)
    (B : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ B] (C : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (π : M →* (V →L[ℂ] V)) (w y : V) (a s : ℂ), y ∈ smoothDomain hs π →
      (fun k : K => ⟪π (k.val)⁻¹ y, w⟫_ℂ) ∈ B → ⟪y, w⟫_ℂ ≠ 0 →
      compactSquares hs X J π y = ((1 - a - s) / 2) • y →
      -C ≤ a.re → star s = s → 1 ≤ s.re → ‖s‖ ≤ R := by
  obtain ⟨S, hS⟩ := hX.exists_compactSpectrum.{v} B
  obtain ⟨R, hR⟩ := (S.finite_toSet.image (fun z => 1 + C - 2 * z.re)).bddAbove
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  intro V _ _ π w y a s hy hB hn hq ha hs hr
  have h := hR (Set.mem_image_of_mem _ (hS π w y _ hy hB hn hq))
  have him : s.im = 0 := by
    have hu := congrArg Complex.im hs
    rw [Complex.star_def, Complex.conj_im] at hu
    linarith
  have he : (s.re : ℂ) = s := Complex.ext rfl him.symm
  have hn' : ‖s‖ = s.re := (congrArg norm he).symm.trans (Complex.norm_of_nonneg (by linarith))
  simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re] at h
  apply le_max_of_le_right
  linarith

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
