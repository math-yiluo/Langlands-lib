import Langlands.Representation.RealReductive.CompactCartanBottomTensorCasimir

/-! # The trace Casimir at a minimal compact weight of arbitrary multiplicity -/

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

open private exists_weightBasis_containing eq_or_im_lt_of_eq_add_rootSum from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight
open private tensorWeightCoordinate_tensorMap_apply from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorCoordinate
open private secondCartan_apply_tensorLieAction_of_compact cartan_apply_lieAction_of_noncompact from
  Langlands.Representation.RealReductive.NoncompactTensorCasimir
open private mapsTo_compactHighestWeightSpace_tensorCartanInvolution
  mapsTo_compactCartanWeightSpace_of_commute cartanInvolution_commute_of_compact
  traceCasimirNoncompactAction_tensor_apply_eq mapsTo_compactCartanWeightSpace_noncompactAction from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorCasimir

/-- The compact highest weights are bounded below at the chamber element `X₀`
by the value of `ν₀`. No multiplicity restriction is imposed. -/
def HasCompactHeightBound (P : Set (𝔱 →ₗ[ℝ] ℂ)) (X₀ : 𝔱) (ν₀ : 𝔱 →ₗ[ℝ] ℂ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ ν, R.compactCartanHighestWeightSpace P dV ν ≠ ⊥ → (ν₀ X₀).im ≤ (ν X₀).im

section Coordinate

variable {P : Set (𝔱 →ₗ[ℝ] ℂ)} {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F} {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}

theorem exists_minimalTensorWeightCoordinate (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im) (hP : P ⊆ Δ)
    (hV : R.HasCompactHeightBound P X₀ ν₀ dV)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f) :
    let W := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)
    let V₀ := R.compactCartanHighestWeightSpace P dV ν₀
    ∃ q : V ⊗[ℂ] F →ₗ[ℂ] V, Set.InjOn q W ∧ Set.MapsTo q W V₀ ∧
      ∀ (U : Module.End ℂ V) (T : Module.End ℂ F)
        (_ : ∀ η : 𝔱 →ₗ[ℝ] ℂ,
          Set.MapsTo T (R.compactCartanWeightSpace dF η) (R.compactCartanWeightSpace dF η))
        (a : ℂ) (_ : T f = a • f) (x : V ⊗[ℂ] F),
        q (TensorProduct.map U T x) = a • U (q x) := by
  classical
  have hfw : f ∈ R.compactCartanWeightSpace dF η₀ := hline.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨ι, b, wt, i, hbi, hb⟩ := exists_weightBasis_containing R hf hfw hF.1
  have hwi : wt i = η₀ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i) := hbi ▸ hb i
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (j : ι) (hj : wt j = η₀) : j = i := by
    by_contra hn
    have hmem : b j ∈ ℂ ∙ f := hline ▸ hj ▸ hb j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun y => b.repr y j) ha
    simp [← hbi, Finsupp.single_eq_of_ne hn] at he
  have horder (j : ι) : wt j = η₀ ∨ (η₀ X₀).im < (wt j X₀).im :=
    eq_or_im_lt_of_eq_add_rootSum R X₀ hpos
      (hF.2 _ (fun h => b.ne_zero j ((Submodule.mem_bot ℂ).mp (h ▸ hb j))))
  let e : V ⊗[ℂ] F ≃ₗ[ℂ] (ι →₀ V) := TensorProduct.equivFinsuppOfBasisRight b
  let W := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)
  let q : V ⊗[ℂ] F →ₗ[ℂ] V := tensorWeightCoordinate b i
  have hq (x : V ⊗[ℂ] F) (hx : x ∈ W) :
      q x ∈ R.compactCartanHighestWeightSpace P dV ν₀ := by
    have hm := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) hx i (fun j _ => by
        rw [hwi]
        exact (horder j).elim (fun h => le_of_eq (by rw [h])) le_of_lt)
    change e x i ∈ _
    simpa only [hwi, add_sub_cancel_right] using hm
  have hinj (x : V ⊗[ℂ] F) (hx : x ∈ W) (hqx : q x = 0) : x = 0 := by
    by_contra hn
    have hc : (e x).support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h => hn (e.map_eq_zero_iff.mp h))
    obtain ⟨j, hj, hjmin⟩ := (e x).support.exists_min_image (fun k => (wt k X₀).im) hc
    have hjw := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) hx j hjmin
    have hh := hV (ν₀ + η₀ - wt j)
      (fun h => (Finsupp.mem_support_iff.mp hj) ((Submodule.mem_bot ℂ).mp (h ▸ hjw)))
    rw [LinearMap.sub_apply, LinearMap.add_apply, Complex.sub_im, Complex.add_im] at hh
    have hji := hindex j ((horder j).resolve_right (by linarith))
    exact (Finsupp.mem_support_iff.mp (hji ▸ hj)) hqx
  refine ⟨q, ?_, hq, ?_⟩
  · intro x hx y hy he
    exact sub_eq_zero.mp (hinj (x - y) (W.sub_mem hx hy) (by rw [map_sub, he, sub_self]))
  · intro U T hT a ha x
    apply tensorWeightCoordinate_tensorMap_apply R b wt hb i
      (fun j hj => hindex j (hj.trans hwi)) U T hT (by rw [hbi, ha])

end Coordinate

section Mixed

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
variable (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
  (J : Module.End ℂ F)
private theorem mixed_zero_of_parity {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra))
    (hJ : R.IsCartanInvolutionOn dF J)
    {x : V ⊗[ℂ] F} {ε : ℂ}
    (hΩ : TensorProduct.map LinearMap.id J
      (UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (R.traceCasimir : U) x) =
      ε • UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF) (R.traceCasimir : U) x)
    (hε : ε ≠ 0) (hx : TensorProduct.map LinearMap.id J x = ε • x) :
    R.casimirMixedTensorAction Y (fun i => if sgn i = 1 then 1 else 0) dV dF x = 0 := by
  let K := TensorProduct.map (LinearMap.id : Module.End ℂ V) J
  let n (i : Fin N) : ℝ := if sgn i = 1 then 1 else 0
  let k (i : Fin N) : ℝ := if sgn i = -1 then -1 else 0
  let liftD := UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
  let Ω := liftD R.traceCasimir
  let C := liftD (R.casimir Y k)
  let D := liftD (R.casimir Y n)
  let M := R.casimirMixedTensorAction Y n dV dF
  have hp (i : Fin N) (hi : sgn i = 1) : Y i ∈ R.pSpace := by
    rcases hsgn i with h | h
    · exact h.2
    · have h' := hi.symm.trans h.1
      norm_num at h'
  have hk (i : Fin N) (hi : sgn i = -1) : Y i ∈ R.realKAlgebra := by
    rcases hsgn i with h | h
    · have h' := hi.symm.trans h.1
      norm_num at h'
    · exact h.2
  have hC (y : V ⊗[ℂ] F) : K (C y) = C (K y) := by
    simp only [C, liftD, R.lift_casimir, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul, Module.End.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : sgn i = -1
    · simp only [K, secondCartan_apply_tensorLieAction_of_compact R dV dF J hJ (hk i hi)]
    · simp [k, hi]
  have hD (y : V ⊗[ℂ] F) : (2 : ℂ) • D y = Ω y - (2 : ℂ) • C y := by
    have h := congrArg (fun z : U => liftD z y) (R.traceCasimir_sub_compact_sum_eq Y sgn hY hsgn)
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using h.symm
  have hDparity : K (D x) = ε • D x := by
    apply smul_right_injective (V ⊗[ℂ] F) (by norm_num : (2 : ℂ) ≠ 0)
    calc
      (2 : ℂ) • K (D x) = K ((2 : ℂ) • D x) := (K.map_smul _ _).symm
      _ = ε • (Ω x - (2 : ℂ) • C x) := by
        rw [hD, map_sub, map_smul, hΩ, hC, show K x = ε • x from hx, map_smul,
          smul_comm (2 : ℂ) ε, smul_sub]
      _ = (2 : ℂ) • (ε • D x) := by rw [← hD, smul_comm]
  let B₁ := TensorProduct.map (UniversalEnvelopingAlgebra.lift ℂ dV (R.casimir Y n))
    (LinearMap.id : Module.End ℂ F)
  let B₂ := TensorProduct.map (LinearMap.id : Module.End ℂ V)
    (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y n))
  have hB₁ (y : V ⊗[ℂ] F) : K (B₁ y) = B₁ (K y) := by
    have h : K.comp B₁ = B₁.comp K := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, B₁, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    exact LinearMap.congr_fun h y
  have hB₂ (y : V ⊗[ℂ] F) : K (B₂ y) = B₂ (K y) := by
    have h : K.comp B₂ = B₂.comp K := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, B₂, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      simp only [R.lift_casimir, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul, Module.End.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : sgn i = 1
      · rw [cartan_apply_lieAction_of_noncompact R dF J hJ (hp i hi),
          cartan_apply_lieAction_of_noncompact R dF J hJ (hp i hi), map_neg, neg_neg]
      · simp [n, hi]
    exact LinearMap.congr_fun h y
  have hM (y : V ⊗[ℂ] F) : K (M y) = -M (K y) := by
    have h : K.comp M = -(M.comp K) := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, M, casimirMixedTensorAction, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        LinearMap.neg_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : sgn i = 1
      · rw [cartan_apply_lieAction_of_noncompact R dF J hJ (hp i hi),
          TensorProduct.tmul_neg, smul_neg]
      · simp [n, hi]
    exact LinearMap.congr_fun h y
  have hsplit (y : V ⊗[ℂ] F) : D y = B₁ y + B₂ y + (2 : ℂ) • M y := by
    have h := R.lift_casimir_tensor_eq Y n dV dF
    simpa only [LinearMap.add_apply, LinearMap.smul_apply] using LinearMap.congr_fun h y
  have hOpp : (2 : ℂ) • (ε • M x) = -((2 : ℂ) • (ε • M x)) := by
    have h := hDparity
    rw [hsplit, map_add, map_add, map_smul, hB₁, hB₂, hM, show K x = ε • x from hx,
      map_smul, map_smul, map_smul, smul_neg, smul_add, smul_add, smul_comm ε (2 : ℂ)] at h
    exact (add_left_cancel h).symm
  have hzero : (2 : ℂ) • ((2 : ℂ) • (ε • M x)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hOpp]
    exact neg_add_cancel _
  by_contra hn
  exact (smul_ne_zero two_ne_zero (smul_ne_zero two_ne_zero (smul_ne_zero hε hn))) hzero

end Mixed

/-- Trace Casimir formula on the whole compact highest weight space for the
sum of a minimal compact highest weight and the bottom weight of the factor. -/
theorem lift_traceCasimir_apply_of_minimalTensor (h𝔱 : R.IsCompactCartan 𝔱)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}
    {X₀ : 𝔱} (hpos : ∀ α ∈ Δ, 0 < (α X₀).im)
    (hV : R.HasCompactHeightBound (R.compactPositiveRoots Δ) X₀ ν₀ dV)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (hν₀ : ∀ Z, (ν₀ Z).re = 0) (hν : ∀ Z, ((ν₀ + η₀) Z).re = 0)
    {a b : ℂ} (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y = a • y)
    (hb : R.traceCasimirNoncompactAction dF f = b • f)
    {x : V ⊗[ℂ] F}
    (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
      (tensorLieAction dV dF) (ν₀ + η₀)) :
    let ρK := rho (R.compactPositiveRoots Δ)
    let c (ν : 𝔱 →ₗ[ℝ] ℂ) := (R.rootPairing 𝔱 (ν + 2 • ρK) ν : ℂ)
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      (c (ν₀ + η₀) + (a - c ν₀) + b) • x := by
  let W := R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
    (tensorLieAction dV dF) (ν₀ + η₀)
  obtain ⟨q, hqinj, hq, hqact⟩ := exists_minimalTensorWeightCoordinate R X₀ hpos
    (fun _ hα => hα.1) hV hF hf hline
  have hJx (y : V ⊗[ℂ] F) (hy : y ∈ W) : TensorProduct.map LinearMap.id J y = ε • y := by
    apply hqinj (mapsTo_compactHighestWeightSpace_tensorCartanInvolution R dV dF h𝔱 hJ _ hy)
      (W.smul_mem ε hy)
    rw [hqact _ _ (mapsTo_compactCartanWeightSpace_of_commute R dF J h𝔱
      (fun X hX => cartanInvolution_commute_of_compact R dF hJ hX)) ε hJf, LinearMap.id_apply,
      map_smul]
  obtain ⟨N, Y, sgn, hY, hsgn⟩ := R.exists_adapted_orthonormal_basis
  have hmixed := mixed_zero_of_parity R dV dF J Y sgn hY hsgn hJ
    (hJx _ (R.envelopingCenter_apply_mem_compactCartanHighestWeightSpace
      (tensorLieAction dV dF) R.traceCasimir hx)) hε (hJx x hx)
  have hsplit := congrArg q
    (traceCasimirNoncompactAction_tensor_apply_eq R dV dF Y sgn hY hsgn x hmixed)
  have hCV := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ hν₀ dV (hq hx)
  have hCW := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ hν
    (tensorLieAction dV dF) hx
  change q (R.traceCasimirNoncompactAction (tensorLieAction dV dF) x) =
    q (TensorProduct.map (R.traceCasimirNoncompactAction dV) LinearMap.id x +
      TensorProduct.map LinearMap.id (R.traceCasimirNoncompactAction dF) x) at hsplit
  rw [map_add, hqact _ _ (fun _ _ hy => hy) 1 (by simp),
    hqact _ _ (mapsTo_compactCartanWeightSpace_noncompactAction R dF h𝔱) b hb,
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
