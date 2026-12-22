import Langlands.TraceFormula.TwistedDiscrete.DiscreteEigenrowDensity
import Langlands.TraceFormula.TwistedDiscrete.SelectionFixedVectors

/-! # Detecting vectors at a fixed level by smooth elliptic eigenvectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Analysis Langlands.FiniteVectors
open Langlands.Archimedean Langlands.Archimedean.CompactSmoothFiniteDensity
open Langlands.Archimedean.DerivativeSmoothVectors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {K : Subgroup (InfiniteAdelicGroupPoints F G)}
  {X : Fin n → smoothModel F d} {J : Finset (Fin n)}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)

local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "I" => 𝓘(ℝ, smoothModel F d)
local notation "R" => archimedeanAction ρ hρ ιi

/-- The signed sum acts by one scalar on ambient smooth vectors in the
subspace. This is the single central element needed for the elliptic estimate. -/
def SignedAction (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (J : Finset (Fin n)) (π : M →* (E →L[ℂ] E)) (Y : Submodule ℂ E) (a : ℂ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  ∀ u : Langlands.Archimedean.smoothVectors I π, u.val ∈ Y →
    (SmoothVectorManifold.envelopingAction I π (signedSquares hs X J) u : E) = a • u.val

theorem SignedAction.stable (hX : AdaptedFrame hs K X J)
    {π : M →* (E →L[ℂ] E)} {Y : Submodule ℂ E} {a : ℂ}
    (ha : SignedAction hs X J π Y a)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hle : W ≤ Y)
    (hw : W ≤ smoothDomain hs π) (hk : ∀ k ∈ K, ∀ x ∈ W, π k x ∈ W)
    (x : E) (hx : x ∈ W) : ellipticVector hs X π x ∈ W := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let L := fun i => lieDerivative I π (X i)
  have hL (i) (hi : i ∈ J) (y : E) (hy : y ∈ W) : L i y ∈ W := by
    obtain ⟨c, hc, h0, hK, hci⟩ := hX.2.1 i hi
    have h := compact_direction_mem (B := smoothModel F d) π W hw hk c hK h0 y hy hc
    rw [hci] at h
    exact h
  have hι (i : Fin n) (u : Langlands.Archimedean.smoothVectors I π) :
      (SmoothVectorManifold.envelopingAction I π
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X i : GroupLieAlgebra I M))) u : E) =
      L i u.val :=
    (SmoothVectorManifold.envelopingAction_ι_tmul I π 1 (X i) u).trans (one_smul _ _)
  have he : (∑ i, L i (L i x)) - (2 : ℂ) • ∑ i ∈ J, L i (L i x) = a • x := by
    have h := ha ⟨x, hw hx⟩ (hle hx)
    simp only [signedSquares, map_sub, map_sum, map_smul, pow_two, map_mul, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub,
      Submodule.coe_sum, Submodule.coe_smul, hι] at h
    exact h
  have hsum : (2 : ℂ) • ∑ i ∈ J, L i (L i x) ∈ W :=
    W.smul_mem _ (W.sum_mem fun i hi => hL i hi _ (hL i hi _ hx))
  exact W.sub_mem hx ((W.sub_mem_iff_left hsum).mp (he.symm ▸ W.smul_mem a hx))

private theorem exists_invariant_smooth [LocallyOfFiniteType G.X.hom] [CompleteSpace E]
    (hs : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set M))
    (hc : ∀ x, Continuous fun g : M => R g x)
    (Y : Submodule ℂ E) [CompleteSpace Y] (hi : ∀ g, ∀ x ∈ Y, R g x ∈ Y)
    (w : E) (hw : w ∈ Y) (hne : w ≠ 0) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ W ≤ Y ∧ W ≤ smoothDomain hs R ∧
      (∀ k ∈ K, ∀ x ∈ W, R k x ∈ W) ∧ ∃ z ∈ W, ⟪z, w⟫_ℂ ≠ 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have hd := dense_compactSmoothSet hs hG hK R (fun g x => hρ (ιi g) x) hc
  obtain ⟨y, hy, hn⟩ := hd.exists_mem_open (U := {z : E | ⟪z, w⟫_ℂ ≠ 0})
    (isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const)
    ⟨w, inner_self_ne_zero.mpr hne⟩
  let σ := restrictedRepresentation R (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* M)
  let U := orbitSpan σ y
  have : FiniteDimensional ℂ U := hy.2
  have hu : U ≤ smoothDomain hs R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Langlands.Archimedean.isSmoothVector_apply I R hy.1 k.val
  have hcomm (g : M) (x : E) : Y.starProjection (R g x) = R g (Y.starProjection x) :=
    starProjection_map_comm (ρ.comp ιi) (fun g x => hρ (ιi g) x) hi g x
  refine ⟨U.map Y.starProjection.toLinearMap, inferInstance, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact Y.starProjection_apply_mem _
  · rintro _ ⟨z, hz, rfl⟩
    exact isSmoothVector_of_twistedIntertwining I R R (MulEquiv.refl _) contMDiff_id
      Y.starProjection hcomm (hu hz)
  · rintro k hk _ ⟨z, hz, rfl⟩
    exact ⟨R k z, (orbitSubrepresentation σ y).apply_mem_toSubmodule ⟨k, hk⟩ hz, hcomm k z⟩
  · refine ⟨Y.starProjection y, ⟨y, self_mem_orbitSpan σ y, rfl⟩, ?_⟩
    rw [Y.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    exact hn

private theorem detecting_eigenvector {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (T : Module.End ℂ U) (hT : T.IsSymmetric)
    (f : U →ₗ[ℂ] ℂ) (hf : ∃ x, f x ≠ 0) :
    ∃ s : ℂ, ∃ y : U, T y = s • y ∧ ‖y‖ = 1 ∧ f y ≠ 0 := by
  have htop := Submodule.orthogonal_eq_bot_iff.mp hT.orthogonalComplement_iSup_eigenspaces_eq_bot
  have h : ∃ s : ℂ, ∃ y ∈ Module.End.eigenspace T s, f y ≠ 0 := by
    by_contra! hn
    have hle : (⨆ s : ℂ, Module.End.eigenspace T s) ≤ LinearMap.ker f :=
      iSup_le fun s y hy => LinearMap.mem_ker.mpr (hn s y hy)
    obtain ⟨x, hx⟩ := hf
    rw [htop] at hle
    exact hx (LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := x))))
  obtain ⟨s, y, hy, hn⟩ := h
  have hn' : y ≠ 0 := fun he => hn (he ▸ map_zero f)
  let b : ℂ := (‖y‖ : ℂ)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn'))
  refine ⟨s, b • y, Module.End.mem_eigenspace_iff.mp
    ((Module.End.eigenspace T s).smul_mem b hy), ?_, ?_⟩
  · rw [norm_smul, show ‖b‖ = ‖y‖⁻¹ by
      unfold b
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y)]]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')
  · rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hb hn

private theorem exists_in_smooth_space [LocallyOfFiniteType G.X.hom]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (hw : W ≤ smoothDomain hs R) (ht : ∀ x ∈ W, ellipticVector hs X R x ∈ W)
    (w : E) (hne : ∃ z ∈ W, ⟪z, w⟫_ℂ ≠ 0) :
    ∃ s : ℂ, ∃ y ∈ W, ellipticVector hs X R y = s • y ∧ ‖y‖ = 1 ∧ ⟪y, w⟫_ℂ ≠ 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let T : W →ₗ[ℂ] W := {
    toFun := fun y => ⟨ellipticVector hs X R y, ht y y.property⟩
    map_add' := by
      intro x y
      have hx : Langlands.Archimedean.IsSmoothVector I R x := hw x.property
      have hy : Langlands.Archimedean.IsSmoothVector I R y := hw y.property
      apply Subtype.ext
      simp only [Submodule.coe_add, ellipticVector, lieDerivative_add I R _ hx hy,
        lieDerivative_add I R _ (isSmoothVector_lieDerivative I R _ hx)
          (isSmoothVector_lieDerivative I R _ hy), Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro a x
      have hx : Langlands.Archimedean.IsSmoothVector I R x := hw x.property
      apply Subtype.ext
      simp only [RingHom.id_apply, Submodule.coe_smul, ellipticVector,
        lieDerivative_smul I R _ _ hx,
        lieDerivative_smul I R _ _ (isSmoothVector_lieDerivative I R _ hx),
        smul_sub, Finset.smul_sum] }
  have hT : T.IsSymmetric := by
    intro x y
    change ⟪ellipticVector hs X R x, y.val⟫_ℂ = ⟪x.val, ellipticVector hs X R y⟫_ℂ
    have hrow := (ellipticValue_row X hρ (LinearIsometry.id) (π := R)
      (fun _ _ => rfl) (hw x.property) y.val).2
    change ellipticValue hs X (twistedOrbit ρ 1 x.val y.val) =
      ⟪ellipticVector hs X R x, y.val⟫_ℂ at hrow
    rw [← hrow]
    have he : twistedOrbit ρ 1 x.val y.val = fun g => innerSL ℂ x.val (R g y.val) := by
      funext g
      simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
      rfl
    rw [he]
    exact ellipticValue_moving X (innerSL ℂ x.val) (hw y.property)
  let f := (innerSL ℂ w).toLinearMap.comp W.subtype
  have hf : ∃ x, f x ≠ 0 := by
    obtain ⟨z, hz, hn⟩ := hne
    exact ⟨⟨z, hz⟩, fun h => hn (inner_eq_zero_symm.mp h)⟩
  obtain ⟨s, y, he, hy, hn⟩ := detecting_eigenvector T hT f hf
  exact ⟨s, y, y.property, congrArg Subtype.val he, hy, fun h => hn (inner_eq_zero_symm.mp h)⟩

/-- Every nonzero vector in a closed subspace stable at infinity detects a
smooth unit eigenvector there, provided the signed sum acts by a scalar. -/
theorem AdaptedFrame.exists_detectingEigenvector [LocallyOfFiniteType G.X.hom] [CompleteSpace E]
    (hX : AdaptedFrame hs K X J) (hG : IsConnectedReductive G) (hK : IsCompact (K : Set M))
    (hc : ∀ x, Continuous fun g : M => R g x)
    (Y : Submodule ℂ E) [CompleteSpace Y] (hi : ∀ g, ∀ x ∈ Y, R g x ∈ Y)
    {a : ℂ} (ha : SignedAction hs X J R Y a) (w : E) (hw : w ∈ Y) (hne : w ≠ 0) :
    ∃ s : ℂ, ∃ y ∈ Y, y ∈ smoothDomain hs R ∧
      ellipticVector hs X R y = s • y ∧ ‖y‖ = 1 ∧ ⟪y, w⟫_ℂ ≠ 0 := by
  obtain ⟨W, hW, hle, hsm, hk, hz⟩ := exists_invariant_smooth hρ hs hG hK hc Y hi w hw hne
  obtain ⟨s, y, hy, he⟩ := exists_in_smooth_space hρ W hsm
    (ha.stable hX W hle hsm hk) w hz
  exact ⟨s, y, hle hy, hsm hy, he⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
