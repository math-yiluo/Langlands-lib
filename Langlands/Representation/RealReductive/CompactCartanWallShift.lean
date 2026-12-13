import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.WeylWallRoundTrip
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.CompactCartanTensorParameters
import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.RegularCartanOrbitProjection

/-! # Unique shifts of a compact Cartan parameter in the complex Weyl orbit -/
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
-- remove : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSliceSubalgebra 𝔱

local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

/-- Extension of complex-valued real linear forms to the complex Cartan in chart coordinates. -/
def cartanSliceFormEquiv (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    (𝔥 →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (R.cartanSliceSubalgebra 𝔥 →ₗ[ℂ] ℂ) :=
  (LinearMap.liftBaseChangeEquiv ℂ).trans
    ((R.cartanSliceEquiv 𝔥).toLinearEquiv.arrowCongr (LinearEquiv.refl ℂ ℂ))

@[simp] theorem cartanSliceFormEquiv_apply (η : 𝔱 →ₗ[ℝ] ℂ) :
    R.cartanSliceFormEquiv 𝔱 η = R.cartanSliceForm 𝔱 η := rfl

open private toWeightBasis_rho from
  Langlands.Representation.RealReductive.CompactCartanSliceChamber

/-- The parameter character of the slice agrees with the compact Cartan character. -/
theorem cartanSliceParameterCharacter_form (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) (η : 𝔱 →ₗ[ℝ] ℂ) :
    R.cartanSliceParameterCharacter h𝔱.1 (R.cartanSliceForm 𝔱 η) =
      R.compactCartanCentralCharacter h𝔱 hΔ η := by
  obtain ⟨X₀, hX₀, he⟩ := hΔ
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₀ hX₀
  apply AlgHom.ext
  intro z
  have h := highestWeightParameterCharacter_eq_verma
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1) B.isRealRegular B.toWeightBasis
    (R.cartanSliceForm 𝔱 η) (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  rw [toWeightBasis_rho R B X₀ h𝔱, ← he,
    ← show R.cartanSliceForm 𝔱 (η - rho Δ) = R.cartanSliceForm 𝔱 η - R.cartanSliceForm 𝔱 (rho Δ)
      from map_sub (R.cartanSliceFormEquiv 𝔱) _ _] at h
  exact h.trans (R.highestWeightVermaCentralCharacter_cartanSlice h𝔱 ⟨X₀,hX₀,he⟩ he B η z)

namespace FiniteDimensionalCartanTraceData

variable {R} {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {ν₀ : 𝔱 →ₗ[ℝ] ℂ}
  (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ ν₀)

local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "e" => R.finiteDimensionalHarishChandraEquiv F
local notation "dF" => harishChandraLieAction R F.toFrechet

/-- Differentiating the exponential action recovers the simultaneous Lie weights. -/
theorem mem_weight (i : ι) : (e).symm (D.basis i) ∈ R.compactCartanWeightSpace dF (D.weight i) := by
  apply R.mem_compactCartanWeightSpace.mpr
  intro X
  apply (e).injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  have hd := hasDerivAt_action_exp_smul F (hasLieDerivativeFrechet_dπ
    (isHarishChandraModuleOf_harishChandra R F.toFrechet) (X : R.lieAlgebra)
    ((e).symm (D.basis i))) 0
  rw [zero_smul, R.exp_zero, map_one] at hd
  apply hd.unique
  change HasDerivAt (fun t : ℝ => F.action (R.exp ((t • X : 𝔱) : R.lieAlgebra))
    (e ((e).symm (D.basis i)))) _ 0
  simp_rw [LinearEquiv.apply_symm_apply, D.action_exp, map_smul]
  have he (a : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp
  exact (he _).smul_const (D.basis i)

/-- The same basis diagonalizes the Cartan in exponential chart coordinates. -/
theorem weight_slice (i : ι) (Y : H) :
    ((dF).comp (e𝔤).symm.toLieHom) Y ((e).symm (D.basis i)) =
      R.cartanSliceForm 𝔱 (D.weight i) Y • (e).symm (D.basis i) := by
  obtain ⟨Z, rfl⟩ := (eH).surjective Y
  change dF ((e𝔤).symm ((e𝔤) Z)) _ = R.cartanSliceForm 𝔱 (D.weight i) ((eH) Z) • _
  rw [R.cartanSliceForm_apply_transport (𝔱 := 𝔱) (D.weight i) Z, LieEquiv.symm_apply_apply]
  exact mem_lieHomWeightSpace.mp
    (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (D.weight i) ▸ D.mem_weight i) Z

/-- The complex Weyl group permutes the finite factor's weights with multiplicities. -/
theorem exists_perm_slice (h𝔱 : R.IsCompactCartan 𝔱) (s : rootReflectionGroup H) :
    ∃ p : Equiv.Perm ι, ∀ i, R.cartanSliceForm 𝔱 (D.weight (p i)) =
      s.val (R.cartanSliceForm 𝔱 (D.weight i)) :=
  exists_perm_weightBasis (D.basis.map (e).symm) (fun i => R.cartanSliceForm 𝔱 (D.weight i))
    (d := (dF).comp (e𝔤).symm.toLieHom) (D.weight_slice)
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1) s

/-- At each Weyl translate of the seed there is exactly one weight index
reaching the wall orbit. -/
theorem uniqueWallShift {mu lam : 𝔱 →ₗ[ℝ] ℂ}
    (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ (-mu))
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam) :
    IsUniqueWallShift (rootReflectionGroup H) (R.cartanSliceForm 𝔱 lam)
      (R.cartanSliceForm 𝔱 (lam + mu)) (fun i => R.cartanSliceForm 𝔱 (D.weight i)) := by
  have hsum (i : ι) : R.cartanSliceForm 𝔱 (D.tensorParameter lam i) =
      R.cartanSliceForm 𝔱 (lam + mu) + R.cartanSliceForm 𝔱 (D.weight i) :=
    map_add (R.cartanSliceFormEquiv 𝔱) _ _
  refine isUniqueWallShift_of_perm _ _ _ _ (D.exists_perm_slice h𝔱) D.lowest ?_ ?_
  · rw [← hsum, D.tensorParameter_lowest]
  · intro j hj
    apply D.eq_lowest_of_tensorCentralCharacter_eq h𝔱 hΔ hlam hdom
    rw [← R.cartanSliceParameterCharacter_form h𝔱 hΔ,
      ← R.cartanSliceParameterCharacter_form h𝔱 hΔ, R.cartanSliceParameterCharacter_eq_iff, hsum]
    exact hj

end FiniteDimensionalCartanTraceData
end Langlands.RealReductive.RealReductiveGroup
