import Langlands.Representation.RealReductive.CompactCartanBottomTensorCoordinate
import Langlands.Representation.RealReductive.CompactCartanKCasimirValue

/-! # The trace Casimir on the bottom compact highest weight tensor -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra

/-- The difference between the full trace Casimir action and its compact
summand. In a Cartan-adapted basis it is the sum of noncompact squares. -/
def traceCasimirNoncompactAction {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ E) : Module.End ℂ E :=
  UniversalEnvelopingAlgebra.lift ℂ d R.traceCasimir -
    UniversalEnvelopingAlgebra.lift ℂ (d.comp R.kAlgebra.incl) R.kAlgebraTraceCasimir

private theorem traceCasimirNoncompactAction_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ E) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra)) :
    R.traceCasimirNoncompactAction d = (2 : ℂ) • UniversalEnvelopingAlgebra.lift ℂ d
      (R.casimir Y (fun i => if sgn i = 1 then 1 else 0)) := by
  rw [traceCasimirNoncompactAction, ← R.lift_compactTraceCasimirSummand_eq d Y sgn hY hsgn,
    ← map_sub, compactTraceCasimirSummand, R.traceCasimir_sub_compact_sum_eq Y sgn hY hsgn,
    map_smul]

private theorem lieAction_commute_lift_center {M E : Type*} [LieRing M] [LieAlgebra ℂ M]
    [AddCommGroup E] [Module ℂ E] (d : M →ₗ⁅ℂ⁆ Module.End ℂ E)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ M)) (X : M) :
    Commute (d X) (UniversalEnvelopingAlgebra.lift ℂ d z) := by
  have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ d)
    ((Subalgebra.mem_center_iff.mp z.property) (UniversalEnvelopingAlgebra.ι ℂ X))
  simpa only [Commute, SemiconjBy, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h

private theorem mapsTo_compactCartanWeightSpace_of_commute {E : Type*} [AddCommGroup E] [Module ℂ E]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ E) (T : Module.End ℂ E) (h𝔱 : R.IsCompactCartan 𝔱)
    (hcomm : ∀ X ∈ R.kAlgebra, Commute (d X) T) (η : 𝔱 →ₗ[ℝ] ℂ) :
    Set.MapsTo T (R.compactCartanWeightSpace d η) (R.compactCartanWeightSpace d η) := by
  intro y hy
  apply R.mem_compactCartanWeightSpace.mpr
  intro Z
  have hZ : (R.complexCartanOne Z : L) ∈ R.kAlgebra :=
    R.complexCartanSubalgebra_le_kAlgebra h𝔱 (R.complexCartanOne Z).2
  have h := LinearMap.congr_fun (hcomm (R.complexCartanOne Z) hZ).eq y
  rw [R.coe_complexCartanOne, Module.End.mul_apply, Module.End.mul_apply,
    R.mem_compactCartanWeightSpace.mp hy Z, map_smul] at h
  exact h

private theorem mapsTo_compactCartanWeightSpace_noncompactAction
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ F) (h𝔱 : R.IsCompactCartan 𝔱) (η : 𝔱 →ₗ[ℝ] ℂ) :
    Set.MapsTo (R.traceCasimirNoncompactAction d)
      (R.compactCartanWeightSpace d η) (R.compactCartanWeightSpace d η) := by
  apply R.mapsTo_compactCartanWeightSpace_of_commute d _ h𝔱 _ η
  intro X hX
  exact (lieAction_commute_lift_center d R.traceCasimir X).sub_right
    (lieAction_commute_lift_center (d.comp R.kAlgebra.incl) R.kAlgebraTraceCasimir ⟨X, hX⟩)

private theorem traceCasimirNoncompactAction_tensor_apply_eq {N : ℕ}
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra))
    (x : V ⊗[ℂ] F)
    (hmixed : R.casimirMixedTensorAction Y (fun i => if sgn i = 1 then 1 else 0) dV dF x = 0) :
    R.traceCasimirNoncompactAction (tensorLieAction dV dF) x =
      TensorProduct.map (R.traceCasimirNoncompactAction dV) LinearMap.id x +
      TensorProduct.map LinearMap.id (R.traceCasimirNoncompactAction dF) x := by
  rw [R.traceCasimirNoncompactAction_eq _ Y sgn hY hsgn,
    R.traceCasimirNoncompactAction_eq _ Y sgn hY hsgn,
    R.traceCasimirNoncompactAction_eq _ Y sgn hY hsgn, R.lift_casimir_tensor_eq,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, hmixed, smul_zero, add_zero, smul_add]

private theorem cartanInvolution_commute_of_compact (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {J : Module.End ℂ F}
    (hJ : R.IsCartanInvolutionOn dF J) {X : L} (hX : X ∈ R.kAlgebra) :
    Commute (dF X) J := by
  change dF X * J = J * dF X
  apply LinearMap.ext
  intro f
  change dF X (J f) = J (dF X f)
  simpa only [R.mem_kAlgebra_iff_complexLieCartan.mp hX] using (hJ.2 X f).symm

private theorem mapsTo_compactHighestWeightSpace_tensorCartanInvolution
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (h𝔱 : R.IsCompactCartan 𝔱) {J : Module.End ℂ F} (hJ : R.IsCartanInvolutionOn dF J)
    (ν : 𝔱 →ₗ[ℝ] ℂ) :
    let W := R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF) ν
    Set.MapsTo (TensorProduct.map (LinearMap.id : Module.End ℂ V) J) (W : Set (V ⊗[ℂ] F)) W := by
  let T := TensorProduct.map (LinearMap.id : Module.End ℂ V) J
  have hcomm (X : L) (hX : X ∈ R.kAlgebra) : Commute (tensorLieAction dV dF X) T := by
    change tensorLieAction dV dF X * T = T * tensorLieAction dV dF X
    apply TensorProduct.ext'
    intro y f
    have h := LinearMap.congr_fun (R.cartanInvolution_commute_of_compact dF hJ hX).eq f
    simp only [T, Module.End.mul_apply, tensorLieAction_tmul, TensorProduct.map_tmul, map_add,
      LinearMap.id_apply] at h ⊢
    rw [h]
  dsimp only
  intro x hx
  obtain ⟨hxw, hxk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  refine R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mapsTo_compactCartanWeightSpace_of_commute _ T h𝔱 hcomm ν hxw, ?_⟩
  intro α hα X hX
  have h := LinearMap.congr_fun (hcomm X (hα.2.2 hX)).eq x
  change tensorLieAction dV dF X (T x) = 0
  rw [Module.End.mul_apply, Module.End.mul_apply, hxk α hα X hX, map_zero] at h
  exact h

/-- If the bottom compact highest weight occurs in the tensor, its full
Casimir scalar is its compact scalar plus the two noncompact factor scalars.
The first factor is evaluated on its lowest compact highest weight and the
second on its bottom weight line. -/
theorem lift_traceCasimir_apply_of_bottomTensorHighestWeight (h𝔱 : R.IsCompactCartan 𝔱)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ ν₀ dV)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (hν₀ : ∀ Z, (ν₀ Z).re = 0) (hν : ∀ Z, ((ν₀ + η₀) Z).re = 0)
    {a b : ℂ} (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y = a • y)
    (hb : R.traceCasimirNoncompactAction dF f = b • f)
    {x : V ⊗[ℂ] F} (hx₀ : x ≠ 0)
    (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
      (tensorLieAction dV dF) (ν₀ + η₀)) :
    let ρK := rho (R.compactPositiveRoots Δ)
    let c (ν : 𝔱 →ₗ[ℝ] ℂ) := (R.rootPairing 𝔱 (ν + 2 • ρK) ν : ℂ)
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      (c (ν₀ + η₀) + (a - c ν₀) + b) • x := by
  have ⟨X₀, _, hΔX₀⟩ := hΔ
  let W := R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
    (tensorLieAction dV dF) (ν₀ + η₀)
  obtain ⟨q, hqinj, hq, hqact⟩ := R.exists_bottomTensorWeightCoordinate X₀
    (fun α hα => (show α ∈ R.positiveRootsOf 𝔱 X₀ from hΔX₀ ▸ hα).2)
    (fun _ hα => hα.1) hV hF hf hline
  have hqx : q x ≠ 0 := fun h => hx₀ (hqinj hx W.zero_mem (h.trans q.map_zero.symm))
  have hV₀ : R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) dV ν₀ = ℂ ∙ q x :=
    eq_span_singleton_of_mem_of_finrank_eq_one hV.1 (hq hx) hqx
  have hW : W = ℂ ∙ x := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    intro y hy
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hV₀ ▸ hq hy)
    exact Submodule.mem_span_singleton.mpr
      ⟨t, hqinj (W.smul_mem t hx) hy ((q.map_smul t x).trans ht)⟩
  have hJx : TensorProduct.map LinearMap.id J x = ε • x := by
    apply hqinj (R.mapsTo_compactHighestWeightSpace_tensorCartanInvolution dV dF h𝔱 hJ _ hx)
      (W.smul_mem ε hx)
    rw [hqact _ _ (R.mapsTo_compactCartanWeightSpace_of_commute dF J h𝔱
      (fun X hX => R.cartanInvolution_commute_of_compact dF hJ hX)) ε hJf, LinearMap.id_apply,
      map_smul]
  obtain ⟨N, Y, sgn, hY, hsgn⟩ := R.exists_adapted_orthonormal_basis
  have hmixed := R.casimirMixedTensorAction_apply_eq_zero_of_highestWeightLine dV dF J
    Y sgn hY hsgn hJ hW hε hJx
  have hsplit := congrArg q
    (R.traceCasimirNoncompactAction_tensor_apply_eq dV dF Y sgn hY hsgn x hmixed)
  have hCV := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ hν₀ dV (hq hx)
  have hCW := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ hν
    (tensorLieAction dV dF) hx
  change q (R.traceCasimirNoncompactAction (tensorLieAction dV dF) x) =
    q (TensorProduct.map (R.traceCasimirNoncompactAction dV) LinearMap.id x +
      TensorProduct.map LinearMap.id (R.traceCasimirNoncompactAction dF) x) at hsplit
  rw [map_add, hqact _ _ (fun _ _ hy => hy) 1 (by simp),
    hqact _ _ (R.mapsTo_compactCartanWeightSpace_noncompactAction dF h𝔱) b hb,
    one_smul, LinearMap.id_apply] at hsplit
  simp only [traceCasimirNoncompactAction, LinearMap.sub_apply, hCW, hCV,
    ha, map_sub, map_smul, ← sub_smul, ← add_smul] at hsplit
  apply hqinj (R.envelopingCenter_apply_mem_compactCartanHighestWeightSpace
    (tensorLieAction dV dF) R.traceCasimir hx) (W.smul_mem _ hx)
  rw [sub_eq_iff_eq_add] at hsplit
  rw [hsplit, ← add_smul, map_smul]
  congr 1
  abel

end Langlands.RealReductive.RealReductiveGroup
