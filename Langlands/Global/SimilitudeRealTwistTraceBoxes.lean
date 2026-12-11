import Langlands.Global.SimilitudeRealKernelDensity

/-! # Matching real trace boxes under hermitian twisting -/

noncomputable section

open Filter Function Metric Set
open scoped Pointwise TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B)

local notation "A" => ℝ ⊗[ℚ] B
local notation "Z" s:max => AlgebraInvolution.realCentralSkew s
local notation "S" s:max => Submodule.baseChange ℝ (AlgebraInvolution.rationalSpecialUnitaryLie s)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A

variable {d e e' : ℕ}

/-- The central part of a real split exponential box in basis coordinates. -/
def realCentralTraceBox (b : Module.Basis (Fin d) ℝ (Z σ)) (ε : ℝ) : Set σ.realSlice :=
  σ.realCentralExp '' {z | ∀ i, |b.repr z i| < ε}

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => σ.hermitianTwist a ha

/-- A central skew basis transported along the equality of central subspaces. -/
def realTwistCentralTraceBasis (b : Module.Basis (Fin d) ℝ (Z σ)) :
    Module.Basis (Fin d) ℝ (Z τ) :=
  b.map (LinearEquiv.ofEq _ _ (σ.realCentralSkew_hermitianTwist a ha).symm)

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
private theorem realTwistCentralTraceBasis_repr (b : Module.Basis (Fin d) ℝ (Z σ)) (z : Z σ) :
    let l := LinearEquiv.ofEq (Z σ) (Z τ) (σ.realCentralSkew_hermitianTwist a ha).symm
    (σ.realTwistCentralTraceBasis a ha b).repr (l z) = b.repr z := by
  intro l
  change b.repr (l.symm (l z)) = b.repr z
  rw [l.symm_apply_apply]

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
theorem realCentralSkewTraceForm_toMatrix_twist (b : Module.Basis (Fin d) ℝ (Z σ)) :
    (τ).realCentralSkewTraceForm.toMatrix (σ.realTwistCentralTraceBasis a ha b) =
      σ.realCentralSkewTraceForm.toMatrix b := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, realCentralSkewTraceForm,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, realTwistCentralTraceBasis,
    Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]

variable (hσ : σ.IsSecondKind)

local notation "f" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "f'" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice τ))

/-- The central exponential boxes of the two involutions have the same image in
the common real norm-multiplier torus. -/
theorem image_realCentralTraceBox_twist (b : Module.Basis (Fin d) ℝ (Z σ)) (ε : ℝ) :
    f '' σ.realCentralTraceBox b ε =
      f' '' (τ).realCentralTraceBox (σ.realTwistCentralTraceBasis a ha b) ε := by
  let l := LinearEquiv.ofEq (Z σ) (Z τ) (σ.realCentralSkew_hermitianTwist a ha).symm
  have hbox (z : Z σ) :
      (∀ i, |(σ.realTwistCentralTraceBasis a ha b).repr (l z) i| < ε) ↔
        ∀ i, |b.repr z i| < ε := by
    rw [σ.realTwistCentralTraceBasis_repr a ha b z]
  have hmap (z : Z σ) : f (σ.realCentralExp z) = f' ((τ).realCentralExp (l z)) :=
    σ.rationalNormMultiplierMap_realCentralExp_hermitianTwist hσ a ha z
  simp only [realCentralTraceBox, image_image]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨l z, (hbox z).mpr hz, (hmap z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z, rfl⟩ := l.surjective z
    exact ⟨z, (hbox z).mp hz, hmap z⟩

private theorem image_realSliceExponentialBox_of_special_unitary {T : Type*} [Group T]
    (p : σ.realSlice →* T) (hp : ∀ x : S σ, p (σ.realSpecialUnitarySliceExp x) = 1)
    (bZ : Module.Basis (Fin d) ℝ (Z σ)) (bS : Module.Basis (Fin e) ℝ (S σ))
    {ε : ℝ} (hε : 0 < ε) :
    p '' σ.realSliceExponentialBox (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε =
      p '' σ.realCentralTraceBox bZ ε := by
  rw [σ.realSliceExponentialBox_prod bZ bS hε, Set.image_mul]
  have h : p '' (σ.realSpecialUnitarySliceExp '' {x | ∀ i, |bS.repr x i| < ε}) = (1 : Set T) := by
    rw [Set.image_image, ← Set.singleton_one]
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨0, fun _ => by simpa using hε, hp 0⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hp x
  rw [h, mul_one, realCentralTraceBox]

/-- The special unitary factors disappear under the real norm-multiplier maps.
The images of the two split boxes therefore agree with the same central basis. -/
theorem image_realSliceExponentialBox_twist
    (bZ : Module.Basis (Fin d) ℝ (Z σ))
    (bS : Module.Basis (Fin e) ℝ (S σ)) (bS' : Module.Basis (Fin e') ℝ (S τ))
    {ε : ℝ} (hε : 0 < ε) :
    let bZ' := σ.realTwistCentralTraceBasis a ha bZ
    f '' σ.realSliceExponentialBox
        (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε =
      f' '' (τ).realSliceExponentialBox
        (((bZ'.prod bS').map (τ).realSkewSumEquiv).reindex finSumFinEquiv) ε := by
  intro bZ'
  rw [σ.image_realSliceExponentialBox_of_special_unitary f
      (fun x => σ.realSpecialUnitarySliceExp_mem_ker hσ x) bZ bS hε,
    (τ).image_realSliceExponentialBox_of_special_unitary f'
      (fun x => σ.realSpecialUnitarySliceExp_twist_mem_ker hσ a ha x) bZ' bS' hε]
  exact σ.image_realCentralTraceBox_twist a ha hσ bZ ε

/-- The central factor is an injective section of the real norm-multiplier map
on all sufficiently small coordinate boxes. -/
theorem eventually_injOn_realCentralTraceBox (b : Module.Basis (Fin d) ℝ (Z σ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      InjOn f (σ.realCentralTraceBox b ε) ∧
      InjOn f' ((τ).realCentralTraceBox (σ.realTwistCentralTraceBasis a ha b) ε) := by
  obtain ⟨U, hU, h0, hinj⟩ := σ.exists_isOpen_injOn_normMultiplier_realCentralExp hσ
  let E := b.equivFun.symm.toContinuousLinearEquiv
  have hnear : E ⁻¹' U ∈ 𝓝 (0 : Fin d → ℝ) :=
    (hU.preimage E.continuous).mem_nhds (by simpa only [mem_preimage, map_zero])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hsub (z : Z σ) (hz : ∀ i, |b.repr z i| < ε) : z ∈ U := by
    have hcoord : b.equivFun z ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      exact fun i => (hz i).trans hε.2
    simpa only [mem_preimage, E, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.symm_apply_apply] using hball hcoord
  have hZ : InjOn (fun z => f (σ.realCentralExp z)) {z | ∀ i, |b.repr z i| < ε} :=
    fun _ hz _ hw h => hinj (hsub _ hz) (hsub _ hw) h
  let l := LinearEquiv.ofEq (Z σ) (Z τ) (σ.realCentralSkew_hermitianTwist a ha).symm
  have hmap (z : Z σ) : f (σ.realCentralExp z) = f' ((τ).realCentralExp (l z)) :=
    σ.rationalNormMultiplierMap_realCentralExp_hermitianTwist hσ a ha z
  constructor
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg σ.realCentralExp (hZ hz hw h)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    obtain ⟨z, rfl⟩ := l.surjective z
    obtain ⟨w, rfl⟩ := l.surjective w
    change (∀ i, |(σ.realTwistCentralTraceBasis a ha b).repr (l z) i| < ε) at hz
    change (∀ i, |(σ.realTwistCentralTraceBasis a ha b).repr (l w) i| < ε) at hw
    rw [σ.realTwistCentralTraceBasis_repr a ha b z] at hz
    rw [σ.realTwistCentralTraceBasis_repr a ha b w] at hw
    exact congrArg ((τ).realCentralExp ∘ l) (hZ hz hw ((hmap z).trans (h.trans (hmap w).symm)))

end Langlands.Shimura.AlgebraInvolution
