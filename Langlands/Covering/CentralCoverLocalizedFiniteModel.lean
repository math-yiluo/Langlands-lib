import Langlands.Covering.CentralCoverLocalizedConvolution
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverTwistedConvolution
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Localized compact-finite convolution equations on finite models -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open InfiniteCompact

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "Af" => FiniteAdelicGroupPoints F G

include hcalc in
private theorem exists_injective_coverRightConvolution_of_approximation
    (S : Submodule ℂ C(E, ℂ)) [FiniteDimensional ℂ S] (kernels : (E → ℂ) → Prop)
    (hApprox : ∀ {m : ℕ} (v : Fin m → S) {C : Set E}, IsCompact C →
      ∀ ε : ℝ, 0 < ε → ∃ h : E → ℂ, IsCoverTestFunction π h ∧ kernels h ∧
        ∀ i x, x ∈ C →
          ‖coverRightConvolution hπ h (v i : C(E, ℂ)) x - (v i : C(E, ℂ)) x‖ ≤ ε)
    (hStable : ∀ (h : E → ℂ) (hh : IsCoverTestFunction π h), kernels h →
      ∀ v ∈ S, coverRightConvolutionEnd hπ hsmooth hcalc hh v ∈ S) :
    ∃ (h : E → ℂ) (hh : IsCoverTestFunction π h) (hk : kernels h),
      Function.Injective ((coverRightConvolutionEnd hπ hsmooth hcalc hh).restrict (hStable h hh hk)) := by
  let embed : S →ₗ[ℂ] (E → ℂ) := (ContinuousMap.coeFnLinearMap ℂ).comp S.subtype
  have hembed : Function.Injective embed := by
    intro v w hvw
    apply S.injective_subtype
    ext x
    exact congrFun hvw x
  obtain ⟨nodes, coord, hcoord⟩ :=
    EisensteinJet.exists_evaluationEquiv (𝕜 := ℂ) (V := S) (X := E) embed hembed
  let m := Module.finrank ℂ S
  let basis (j : Fin m) := coord.symm (Pi.single j 1)
  let Mat := Fin m → Fin m → ℂ
  let idMat : Mat := (1 : Matrix (Fin m) (Fin m) ℂ)
  let invertible : Set Mat := {M | (Matrix.of M).det ≠ 0}
  have hdet : Continuous (fun M : Mat => (Matrix.of M).det) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun j _ => (continuous_apply j).comp (continuous_apply (σ j)))
  have hOpen : IsOpen invertible := isClosed_singleton.isOpen_compl.preimage hdet
  have hOne : idMat ∈ invertible := by
    change (1 : Matrix (Fin m) (Fin m) ℂ).det ≠ 0
    simp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOpen idMat hOne
  obtain ⟨h, hh, hk, hClose⟩ := hApprox basis (Set.finite_range nodes).isCompact (ε / 2)
    (half_pos hε)
  let D := (coverRightConvolutionEnd hπ hsmooth hcalc hh).restrict (hStable h hh hk)
  let D' := coord.toLinearMap.comp (D.comp coord.symm.toLinearMap)
  let M := D'.toMatrix'
  have hentry (i j : Fin m) :
      M i j = coverRightConvolution hπ h (basis j : C(E, ℂ)) (nodes i) := by
    simp only [M, D', LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hcoord (D (basis j)) i]
    rfl
  have hid (i j : Fin m) : idMat i j = (basis j : C(E, ℂ)) (nodes i) := by
    change idMat i j = embed (basis j) (nodes i)
    rw [← hcoord (basis j) i]
    simp only [basis, idMat, LinearEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
  have hdist : dist (fun i j : Fin m => M i j) idMat ≤ ε / 2 := by
    refine (dist_pi_le_iff (half_pos hε).le).2 fun i =>
      (dist_pi_le_iff (half_pos hε).le).2 fun j => ?_
    rw [dist_eq_norm, hentry, hid]
    exact hClose j (nodes i) (Set.mem_range_self i)
  have hM : M.det ≠ 0 := hball (hdist.trans_lt (half_lt_self hε))
  refine ⟨h, hh, hk, ?_⟩
  intro v w hvw
  apply coord.injective
  apply Matrix.mulVec_injective_of_det_ne_zero hM
  rw [← Matrix.toLin'_apply, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  change D v = D w at hvw
  simp only [D', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hvw]

variable (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  [CompactSpace (infiniteSubgroupPreimage π Kinf)]
  [MeasurableSpace (infiniteSubgroupPreimage π Kinf)] [BorelSpace (infiniteSubgroupPreimage π Kinf)]
  (measure : Measure (infiniteSubgroupPreimage π Kinf)) [measure.IsHaarMeasure]

local notation "K̃" => infiniteSubgroupPreimage π Kinf

/-- Averaging over the lift of an infinite subgroup preserves the finite projection bound. -/
theorem hasCoverFiniteProjectionSupport_averaged {L : Subgroup Af} {h : E → ℂ}
    (hs : HasCoverFiniteProjectionSupport (π := π) L h) (a b : C(K̃, ℂ)) :
    HasCoverFiniteProjectionSupport (π := π) L
      (coverLeftCompactKernelAverage K̃ measure a (coverRightCompactKernelAverage K̃ measure b h)) := by
  have hfin (k : K̃) : finite F G (π (k : E)) = 1 := by
    obtain ⟨k', _, hk'⟩ := k.property
    change ofInfinite F G k' = π (k : E) at hk'
    rw [← hk', finite_ofInfinite]
  intro x hx
  by_contra hxL
  apply hx
  unfold coverLeftCompactKernelAverage
  apply integral_eq_zero_of_ae
  filter_upwards with k
  apply mul_eq_zero_of_right
  unfold coverRightCompactKernelAverage
  apply integral_eq_zero_of_ae
  filter_upwards with l
  apply mul_eq_zero_of_right
  by_contra hne
  apply hxL
  have hval := hs ((k : E)⁻¹ * x * l) hne
  simpa only [map_mul, map_inv, hfin, inv_one, one_mul, mul_one] using hval

/-- Output averaging imposes the prescribed compact profiles after transport by the twist. -/
theorem hasCoverCompactProfiles_coverTwistedConvolutionEnd_leftCompactKernelAverage
    (hKi : ∀ k : K̃, π k.val ∈ K) (V : Submodule ℂ (K̃ → ℂ))
    (a : C(K̃, ℂ)) (hproject : ∀ f : C(E, ℂ), HasCoverCompactProfiles Kinf V
      (fun x => ∫ k : K̃, a k * f (x * k) ∂measure))
    {h : E → ℂ} (hh : IsCoverTestFunction π h) (lam : ComplexCharacterParameter F P)
    (f : C(E, ℂ)) :
    HasCoverCompactProfiles Kinf V (coverTwistedConvolutionEnd hK hπ hsmooth hcalc
      (isCoverTestFunction_coverLeftCompactKernelAverage hπ K̃ measure hsmooth hcalc a hh) lam f) := by
  let twist := coverContinuousParameterTwist hK hπ lam
  let v := twist f
  let w := coverRightConvolutionEnd hπ hsmooth hcalc hh v
  let havg := isCoverTestFunction_coverLeftCompactKernelAverage hπ K̃ measure hsmooth hcalc a hh
  let output := coverTwistedConvolutionEnd hK hπ hsmooth hcalc havg lam f
  apply (hasCoverCompactProfiles_parameterTwist_iff Kinf hK hKi V lam output).mp
  have hout : twist output = coverRightConvolutionEnd hπ hsmooth hcalc havg v :=
    twist.apply_symm_apply _
  have heq : parameterTwist hK π output lam =
      fun x => ∫ k : K̃, a k * w (x * k) ∂measure := by
    change (twist output : E → ℂ) = _
    rw [hout]
    funext x
    exact coverRightConvolution_leftCompactKernelAverage hπ K̃ measure a hh.1.1 hh.2.1 v.continuous x
  rw [heq]
  exact hproject w

/-- A fixed finite-dimensional model gives an entire convolution equation if every
localized kernel with the prescribed output profiles preserves the model after twisting. -/
def CoverConvolutionEquationFromLocalizedModelStatement : Prop :=
  have := ‹CompactSpace K̃›
  have := ‹BorelSpace K̃›
  have := ‹measure.IsHaarMeasure›
  (∀ k : K̃, π k.val ∈ K) →
  ∀ {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ)
    (f : C(E, ℂ)) (S : Submodule ℂ C(E, ℂ)) [FiniteDimensional ℂ S], f ∈ S →
    ∀ (V : Submodule ℂ (K̃ → ℂ)) [FiniteDimensional ℂ V],
      (∀ v : V, Continuous v.val) →
      (∀ (k : K̃) (v : V), (fun t => v.val (k⁻¹ * t)) ∈ V) →
      (∀ v : S, HasCoverCompactProfiles Kinf V v.val) →
      ∀ (L : Subgroup Af), IsOpen (L : Set Af) →
        (∀ (h : E → ℂ) (hh : IsCoverTestFunction π h), HasCoverFiniteProjectionSupport (π := π) L h →
          ∀ s : Fin n → ℂ,
            (∀ w : C(E, ℂ), HasCoverCompactProfiles Kinf V
              (coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s) w)) →
            ∀ v ∈ S, coverTwistedConvolutionEnd hK hπ hsmooth hcalc hh (e s) v ∈ S) →
        HasCoverConvolutionEquationAt hπ Kinf (fun s => parameterTwist hK π f (e s)) s₀

theorem coverConvolutionEquationAt_of_localizedModel :
    CoverConvolutionEquationFromLocalizedModelStatement hK hπ hsmooth hcalc Kinf measure := by
  intro hKi n e s₀ f S _ hf V _ hV hleft hprofile L hL hStable
  obtain ⟨a, b, haFinite, hbFinite, ha, hb, hproject⟩ :=
    exists_reproducing_coverCompactProfileWeights Kinf hπ measure V hV hleft
  let twist := coverContinuousParameterTwist hK hπ (e s₀)
  let W := S.map twist.toLinearMap
  let equiv : S ≃ₗ[ℂ] W := twist.submoduleMap S
  let filtered (h : E → ℂ) :=
    coverLeftCompactKernelAverage K̃ measure a (coverRightCompactKernelAverage K̃ measure b h)
  let kernels (g : E → ℂ) :=
    ∃ h : E → ℂ, IsCoverTestFunction π h ∧ HasCoverFiniteProjectionSupport (π := π) L h ∧ filtered h = g
  have hrighttest {h : E → ℂ} (hh : IsCoverTestFunction π h) :=
    isCoverTestFunction_coverRightCompactKernelAverage hπ K̃ measure hsmooth hcalc b hh
  have hfilteredtest {h : E → ℂ} (hh : IsCoverTestFunction π h) :
      IsCoverTestFunction π (filtered h) :=
    isCoverTestFunction_coverLeftCompactKernelAverage hπ K̃ measure hsmooth hcalc a (hrighttest hh)
  have hInvariant {h : E → ℂ} (hh : IsCoverTestFunction π h)
      (hsupp : HasCoverFiniteProjectionSupport (π := π) L h) (s : Fin n → ℂ) :
      ∀ v ∈ S, coverTwistedConvolutionEnd hK hπ hsmooth hcalc (hfilteredtest hh) (e s) v ∈ S :=
    hStable _ (hfilteredtest hh) (hasCoverFiniteProjectionSupport_averaged Kinf measure hsupp a b) s
      (hasCoverCompactProfiles_coverTwistedConvolutionEnd_leftCompactKernelAverage
        hK hπ hsmooth hcalc Kinf measure hKi V a hproject (hrighttest hh) (e s))
  have hconjugate {h : E → ℂ} (hh : IsCoverTestFunction π h) (v : C(E, ℂ)) :
      twist (coverTwistedConvolutionEnd hK hπ hsmooth hcalc (hfilteredtest hh) (e s₀) v) =
        coverRightConvolutionEnd hπ hsmooth hcalc (hfilteredtest hh) (twist v) :=
    twist.apply_symm_apply _
  have hpreserve (g : E → ℂ) (hg : IsCoverTestFunction π g) (hker : kernels g)
      (v : C(E, ℂ)) (hv : v ∈ W) : coverRightConvolutionEnd hπ hsmooth hcalc hg v ∈ W := by
    obtain ⟨h, hh, hSupp, rfl⟩ := hker
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨coverTwistedConvolutionEnd hK hπ hsmooth hcalc (hfilteredtest hh) (e s₀) u,
      hInvariant hh hSupp s₀ u hu, hconjugate hh u⟩
  let : FiniteDimensional ℂ W := inferInstanceAs (FiniteDimensional ℂ (S.map twist.toLinearMap))
  have hExists :=
    exists_injective_coverRightConvolution_of_approximation hπ hsmooth hcalc W kernels (by
      intro m g C hC ε hε
      let values (i : Fin m) : C(E, ℂ) := g i
      have hvalues (i : Fin m) : HasCoverCompactProfiles Kinf V (values i) := by
        obtain ⟨v, hv⟩ := equiv.surjective (g i)
        have heq : values i = twist v := (congrArg Subtype.val hv).symm
        rw [heq]
        exact (hasCoverCompactProfiles_parameterTwist_iff Kinf hK hKi V (e s₀) v.val).2 (hprofile v)
      obtain ⟨h, hh, hsupp, hclose⟩ :=
        exists_coverAveragedRightConvolution_approximation_of_finite_support hπ hsmooth hcalc K̃ measure
          values a b (fun i x => congrFun (ha _ (hvalues i)) x)
          (fun i x => congrFun (hb _ (hvalues i)) x) L hL hC hε
      exact ⟨filtered h, hfilteredtest hh, ⟨h, hh, hsupp, rfl⟩, hclose⟩) hpreserve
  obtain ⟨g, hg, hker, hinj⟩ := hExists
  obtain ⟨h, hh, hSupp, rfl⟩ := hker
  let gRight : C(E, ℂ) := ⟨coverRightCompactKernelAverage K̃ measure b h, (hrighttest hh).1.1⟩
  have hright : IsInfiniteSubgroupFinite π Kinf (filtered h) :=
    isInfiniteSubgroupFinite_coverLeftCompactKernelAverage Kinf measure a gRight
      (isInfiniteSubgroupFinite_coverRightCompactKernelAverage Kinf measure b ⟨h, hh.1.1⟩ hbFinite)
  have hleft : IsInfiniteSubgroupFinite π Kinf (fun x => filtered h x⁻¹) :=
    isInfiniteSubgroupFinite_coverLeftCompactKernelAverage_inv Kinf measure a gRight haFinite
  refine coverConvolutionEquationAt_of_finiteModel hK hπ hsmooth hcalc e s₀ Kinf _
    (hfilteredtest hh) hright hleft f S hf (hInvariant hh hSupp) ?_
  let U := (coverRightConvolutionEnd hπ hsmooth hcalc hg).restrict
    (hpreserve (filtered h) hg ⟨h, hh, hSupp, rfl⟩)
  let D := (coverTwistedConvolutionEnd hK hπ hsmooth hcalc (hfilteredtest hh) (e s₀)).restrict
    (hInvariant hh hSupp s₀)
  have hrel (v : S) : equiv (D v) = U (equiv v) :=
    Subtype.ext (hconjugate hh (v : C(E, ℂ)))
  intro v w hvw
  apply equiv.injective
  apply hinj
  change U (equiv v) = U (equiv w)
  rw [← hrel, ← hrel]
  exact congrArg equiv hvw

end Langlands.Covering.CentralCover
