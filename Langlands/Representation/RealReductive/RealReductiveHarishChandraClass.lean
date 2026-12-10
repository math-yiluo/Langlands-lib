import Langlands.Representation.Archimedean.HarishChandraAdjointExponential
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof
import Langlands.Representation.RealReductive.Regular

/-!
# Linear real reductive groups of inner type are of Harish-Chandra's class

With its exponential charts, a linear real reductive group `G` of inner type is a Lie group of
Harish-Chandra's class (`Langlands.Archimedean.IsHarishChandraClass`): its Lie algebra has
central radical, it has finitely many connected components (Cartan decomposition), its complex
adjoint action is inner (inner type), and the derived group of `G⁰` has finite centre. Every
element of `G` that is regular for the Weyl discriminant `D_ℓ` is regular in the sense of
Harish-Chandra (the generalized eigenspace of `Ad g` for the eigenvalue `1` has least dimension).
-/

noncomputable section

open Langlands.Archimedean Langlands.Geometry.Manifold
open scoped ContDiff Manifold Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.IsPositiveAdjointForm

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  {B : LinearMap.BilinForm ℝ L} {θ : L → L}

/-- A positive adjoint-invariant form transported along an isomorphism of Lie algebras. -/
theorem lieEquiv (h : IsPositiveAdjointForm B θ) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsPositiveAdjointForm (B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap)
      (fun x => e (θ (e.symm x))) where
  pos x hx := h.pos _ (fun h0 => hx (by simpa using congrArg e h0))
  symm x y := h.symm _ _
  lie x y z := by
    have h1 : e.symm ⁅x, y⁆ = ⁅e.symm x, e.symm y⁆ := e.symm.map_lie x y
    have h2 : e.symm ⁅e (θ (e.symm x)), z⁆ = ⁅θ (e.symm x), e.symm z⁆ := by
      rw [e.symm.map_lie, e.symm_apply_apply]
    change B (e.symm ⁅x, y⁆) (e.symm z) = B (e.symm y) (e.symm ⁅e (θ (e.symm x)), z⁆)
    rw [h1, h2]
    exact h.lie _ _ _
  invol x := by simp [h.invol]

end Langlands.Algebra.IsPositiveAdjointForm

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

include R in
/-- A linear real reductive group has finitely many connected components: by the Cartan
decomposition every `g` is `k exp X` with `k` in the compact group `K` and `exp X ∈ G⁰`, so
the compact group `K` meets every component, and the components are open. -/
theorem finite_connectedComponents : Finite (ConnectedComponents G) := by
  have := R.locallyConnectedSpace
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := cartanDecomposition 𝔸 G R
  have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hsurj : Function.Surjective
      (fun k : R.maximalCompact => (ConnectedComponents.mk (k : G))) := by
    intro c
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨k, X⟩, hkX⟩ := Φ.surjective g
    refine ⟨k, ?_⟩
    rw [hΦ, cartanMap_apply] at hkX
    have hmem : (k : G) * R.exp (X : R.lieAlgebra) ∈ (k : G) • connectedComponent (1 : G) :=
      ⟨_, R.exp_mem_connectedComponentOfOne _, rfl⟩
    rw [smul_connectedComponent, mul_one, hkX] at hmem
    exact (ConnectedComponents.coe_eq_coe'.mpr hmem).symm
  have : CompactSpace (ConnectedComponents G) :=
    hsurj.compactSpace (ConnectedComponents.continuous_coe.comp continuous_subtype_val)
  exact finite_of_compact_of_discrete

section LieGroup

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

/-- The tangent Lie algebra at the identity of `G` has central radical. -/
theorem hasCentralRadical_groupLieAlgebra :
    LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra I G) :=
  (R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm.lieEquiv R.expChartLieEquiv).hasCentralRadical

/-- The complexification of `R.expChartLieEquiv`, as a complex linear equivalence. -/
private def complexExpChartEquiv :
    R.complexLieAlgebra ≃ₗ[ℂ] ComplexGroupLieAlgebra I G :=
  R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _

private theorem complexExpChartEquiv_lie (X Y : R.complexLieAlgebra) :
    R.complexExpChartEquiv ⁅X, Y⁆ = ⁅R.complexExpChartEquiv X, R.complexExpChartEquiv Y⁆ := by
  let φ := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) R.expChartLieEquiv.toLieHom
  have hφ (Z : R.complexLieAlgebra) : R.complexExpChartEquiv Z = φ Z := by
    induction Z using TensorProduct.inductionOn with
    | tmul a Z => rfl
    | add Z Z' hZ hZ' => rw [map_add, map_add, hZ, hZ']
  rw [hφ, hφ, hφ, LieHom.map_lie]

private theorem complexExpChartEquiv_conj_ad (X : R.complexLieAlgebra) :
    R.complexExpChartEquiv.conj (LieAlgebra.ad ℂ _ X) =
      LieAlgebra.ad ℂ _ (R.complexExpChartEquiv X) := by
  ext Y
  simp [LinearEquiv.conj_apply, R.complexExpChartEquiv_lie]

private theorem complexExpChartEquiv_conj_complexAdjoint (g : G) :
    R.complexExpChartEquiv.conj
        ((R.complexAdjoint g : R.complexLieAlgebra ≃ₗ[ℂ] R.complexLieAlgebra) :
          Module.End ℂ R.complexLieAlgebra) =
      complexGroupAdjoint I g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z Y
  exact congrArg (fun v : GroupLieAlgebra I G => z ⊗ₜ[ℝ] v)
    (R.groupTangentConjugation_eq_adjoint g Y).symm

/-- **The complex adjoint action of a group of inner type is inner**: in a complex basis of
the complexified tangent Lie algebra, every `Ad(g)` is a finite product of exponentials of
operators `ad X`. -/
theorem hasInnerComplexAdjoint (hR : R.IsInnerType) : HasInnerComplexAdjoint (G := G) I := by
  classical
  unfold HasInnerComplexAdjoint
  intro b'
  let T := R.complexExpChartEquiv
  let b := b'.map R.complexExpChartEquiv.symm
  have hmat (f : Module.End ℂ R.complexLieAlgebra) :
      LinearMap.toMatrix b b f = LinearMap.toMatrix b' b' (R.complexExpChartEquiv.conj f) := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
  have hexp (X : R.complexLieAlgebra) :
      LinearMap.toMatrix b b (expAd R.complexLieAlgebra X) =
        NormedSpace.exp (LinearMap.toMatrix b' b'
          (LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I G) (T X))) := by
    rw [toMatrix_expAd, hmat, R.complexExpChartEquiv_conj_ad]
  have key : ∀ u ∈ innerAutomorphismGroup R.complexLieAlgebra,
      ∃ Xs : List (ComplexGroupLieAlgebra I G),
        LinearMap.toMatrix b b (u : Module.End ℂ R.complexLieAlgebra) =
          (Xs.map fun X => NormedSpace.exp (LinearMap.toMatrix b' b'
            (LieAlgebra.ad ℂ (ComplexGroupLieAlgebra I G) X))).prod := by
    intro u hu
    rw [innerAutomorphismGroup, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hu
    induction hu using Submonoid.closure_induction with
    | mem u hu =>
      rcases hu with ⟨X, hX⟩ | ⟨X, hX⟩
      · exact ⟨[T X], by simp [hX, hexp]⟩
      · refine ⟨[T (-X)], ?_⟩
        have hinv : LinearMap.toMatrix b b ((u⁻¹ : (Module.End ℂ R.complexLieAlgebra)ˣ) :
            Module.End ℂ R.complexLieAlgebra) * LinearMap.toMatrix b b u = 1 := by
          rw [← LinearMap.toMatrix_mul, Units.inv_mul, LinearMap.toMatrix_one]
        rw [hX, hexp] at hinv
        rw [(Matrix.inv_eq_right_inv hinv).symm, ← Matrix.exp_neg]
        simp [map_neg]
    | one => exact ⟨[], by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨Xs, hXs⟩ := hu
      obtain ⟨Ys, hYs⟩ := hv
      exact ⟨Xs ++ Ys, by simp [LinearMap.toMatrix_mul, hXs, hYs]⟩
  intro g
  obtain ⟨Xs, hXs⟩ := key _ (hR g)
  refine ⟨Xs, ?_⟩
  rw [← R.complexExpChartEquiv_conj_complexAdjoint, ← hmat]
  exact hXs

/-- **A linear real reductive group of inner type is of Harish-Chandra's class** for its
exponential charts. -/
theorem isHarishChandraClass (hR : R.IsInnerType) : IsHarishChandraClass (G := G) I :=
  ⟨(R.hasCentralRadical_groupLieAlgebra).radical_eq_center, R.finite_connectedComponents,
    R.hasInnerComplexAdjoint hR, R.finite_center_identityComponentDerivedSubgroup⟩

private theorem weylDiscriminantCoefficients_eq_coeff (x : G) (j : ℕ) :
    R.weylDiscriminantCoefficients x j = (shiftedAdjointCharpoly I x).coeff j := by
  have h := LinearMap.charpoly_sub_smul (R.adjoint x).toLinearMap 1
  rw [one_smul] at h
  have hA : (groupTangentConjugation I x).toLinearMap - 1 =
      R.expChartLieEquiv.toLinearEquiv.conj ((R.adjoint x).toLinearMap - 1) := by
    ext X
    exact congrArg (· - X) (R.groupTangentConjugation_eq_adjoint x X)
  rw [weylDiscriminantCoefficients, shiftedAdjointCharpoly, hA, LinearEquiv.charpoly_conj, h]

/-- **A regular element is regular in the sense of Harish-Chandra**: if the Weyl discriminant
`D_ℓ(g)` is nonzero, the generalized eigenspace of `Ad g` for the eigenvalue `1` has the least
dimension among all elements of `G`. Harish-Chandra regular elements exist in `G⁰`
(`exists_isHarishChandraRegular_in_connectedComponent`, using inner type), so the least such
dimension is the index `ℓ` of the first coefficient `D_j` not vanishing on `G⁰`. -/
theorem isHarishChandraRegular_of_isRegular [T2Space G] (hR : R.IsInnerType) {g : G}
    (hg : R.IsRegular g) : IsHarishChandraRegular I g := by
  obtain ⟨b, hb1, hbreg⟩ := exists_isHarishChandraRegular_in_connectedComponent I
    (R.hasInnerComplexAdjoint hR) (exists_complexAdjointMatrix_eq_exp I) 1
  have key : ∀ (inst : DecidablePred fun j =>
      ∃ x ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients x j ≠ 0)
      (h : ∃ j, ∃ x ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients x j ≠ 0),
      R.weylDiscriminantCoefficients g (@Nat.find _ inst h) ≠ 0 →
        IsHarishChandraRegular I g := by
    intro inst h hgh x
    have hle : @Nat.find _ inst h ≤ adjointGeneralizedFixedDimension I b := by
      refine Nat.find_min' h ⟨b, hb1, ?_⟩
      rw [R.weylDiscriminantCoefficients_eq_coeff,
        adjointGeneralizedFixedDimension_eq_natTrailingDegree]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
    have hg' : adjointGeneralizedFixedDimension I g ≤ @Nat.find _ inst h := by
      rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree]
      exact Polynomial.natTrailingDegree_le_of_ne_zero
        (by rwa [← R.weylDiscriminantCoefficients_eq_coeff])
    exact hg'.trans (hle.trans (hbreg x))
  exact key _ _ hg

end LieGroup

end Langlands.RealReductive.RealReductiveGroup
