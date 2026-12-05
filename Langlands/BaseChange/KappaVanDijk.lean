import Langlands.BaseChange.KappaVanDijk.Kernel
import Langlands.BaseChange.TwistedVanDijk.BlockTrace
import Langlands.BaseChange.KappaVanDijkStatement

/-! # The `κ`-twisted van Dijk formula

`kappaVanDijk` proves `KappaVanDijkStatement` (Henniart–Lemaire 2010, 3.7, formula (*);
Henniart–Herb 1995, §4.6, Lemma 2). The trace of `π(φ) ∘ A` is computed on the
finite-dimensional space of vectors fixed by a level of `φ` on which `κ ∘ det` is trivial. There
the operator factors through functions on the cosets of the level, so by cyclicity of the trace it
becomes the trace of a block operator, whose diagonal entries add up to
`ρ(ψ) ∘ (A₁ ⊗ ⋯ ⊗ A_r)`, `ρ = π₁ ⊗ ⋯ ⊗ π_r`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.KappaVanDijk

open MeasureTheory Measure GeneralLinear HarmonicAnalysis TwistedVanDijk
open scoped ENNReal NNReal

universe u uV

section Assembly

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)}
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  parabolic_secondCountable parabolic_locallyCompact integralGL_compactSpace
  integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
  (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
  (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
  (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure]
  (μK : Measure (integralGL F n)) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]

/-- The `κ`-twisted van Dijk formula for normalized measures. -/
theorem twistedDistribution_inducedKappaIntertwiner
    (hG : μG (integralGL F n) = 1)
    (hM : μM {x | ∀ i, x i ∈ integralGL F (B.size i)} = 1)
    (hU : μU {y | (y : GeneralLinear n F) ∈ integralGL F n} = 1)
    (φ : SchwartzBruhat (GeneralLinear n F)) (ψ : SchwartzBruhat (B.Levi F))
    (hψ : ∀ x : B.Levi F, ψ x = ((LocalFieldData.ofInstances F).leviHalfModulus B x : ℂ) *
      ∫ y, ∫ k, φ ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F x *
        (y : GeneralLinear n F) * (k : GeneralLinear n F)) *
          ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) ∂μK ∂μU) :
    twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ)
        (inducedKappaIntertwiner B κ hκ π A hA) φ =
      twistedDistribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
        (leviTensorOperator B A) ψ := by
  classical
  obtain ⟨L, hL⟩ := exists_kappaLevel κ hκ φ
  set hπ' := isAdmissible_normalizedProductInduced B π hπ
  set hτ := FiniteTensor.isAdmissible_external π hπ
  let Wfix := fixedVectors ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
    (L.K' : Subgroup (GeneralLinear n F))
  have : FiniteDimensional ℂ Wfix := hπ'.2 L.K'
  have hbi : φ ∈ Hecke.TestFunction.biInvariant (L.K' : Subgroup (GeneralLinear n F))
      (L.K' : Subgroup (GeneralLinear n F)) :=
    ⟨fun k x => L.left k k.property x, fun l x => L.right x l l.property⟩
  let T0 := Hecke.integratedAction μG ((LocalFieldData.ofInstances F).normalizedProductInduced
    B π) hπ'.1 φ
  let ι := inducedKappaIntertwiner B κ hκ π A hA
  have hrange : (T0 ∘ₗ ι).range ≤ Wfix :=
    (LinearMap.range_comp_le_range _ _).trans
      (Hecke.integratedAction_range_le_fixedVectors μG _ hπ'.1 hbi)
  change FiniteRankEnd.trace ⟨T0 ∘ₗ ι, _⟩ = _
  rw [FiniteRankEnd.trace_eq_subspace _ Wfix hrange]
  -- The restriction to the fixed vectors factors through functions on the cosets.
  let R' : Wfix →ₗ[ℂ] (L.Cosets → PiTensorProduct ℂ V) :=
    { toFun := fun ξ x => Induction.eval (B.parabolic F)
          (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
            ((B.blockTensor π).comp (B.leviProjection F))) ξ.1 (L.rep x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S'' : (L.Cosets → PiTensorProduct ℂ V) →ₗ[ℂ] Wfix :=
    (kappaCompactOperator B μU κ μM hπ A μK L).codRestrict Wfix
      (kappaCompactOperator_mem_fixedVectors B μU κ μM hπ A μK L)
  have hfact : FiniteRankEnd.onSubspace (T0 ∘ₗ ι) Wfix hrange = S'' ∘ₗ R' := by
    apply LinearMap.ext
    intro ξ
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact eval_integratedAction_inducedKappaIntertwiner B hπ κ hκ A hA μG μM μU μK hG hM hU L
      hL ξ.1 ξ.2 g
  refine (congrArg (LinearMap.trace ℂ Wfix) hfact).trans ?_
  rw [← FiniteRankEnd.trace_ofFactorization S'' R']
  -- The block operator.
  let c : ℂ := (μK.real (L.inner : Set (integralGL F n)) : ℂ)
  let Kmat : L.Cosets → L.Cosets → finiteRankEnd (PiTensorProduct ℂ V) := fun x y =>
    c • ⟨kappaKernelOperator B μU κ μM hπ A L (L.rep x) (L.rep y),
      ((Character.finiteRankIntegratedAction μM (B.blockTensor π) hτ
        (kappaKernelTest B μU κ L (L.rep x) (L.rep y))).property.comp_right _)⟩
  have hblock : FiniteRankEnd.ofFactorization S'' R' = FiniteRankEnd.blockOperator Kmat := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    funext x
    rw [FiniteRankEnd.blockOperator_apply]
    rfl
  rw [hblock, FiniteRankEnd.trace_blockOperator, ← _root_.map_sum]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  -- The diagonal sum.
  have hdiag : (∑ x : L.Cosets, c • kappaKernelTest B μU κ L (L.rep x) (L.rep x)) = ψ := by
    apply Subtype.ext
    funext m
    rw [Submodule.coe_sum, Finset.sum_apply, hψ,
      ← sum_kappaKernelTest_diag B κ hκ μU μK L hL m]
    rfl
  rw [Submodule.coe_sum]
  calc (∑ x : L.Cosets, (Kmat x x).val) =
        ∑ x : L.Cosets, Hecke.integratedAction μM (B.blockTensor π) hτ.1
            (c • kappaKernelTest B μU κ L (L.rep x) (L.rep x)) ∘ₗ leviTensorOperator B A := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Kmat, Submodule.coe_smul, kappaKernelOperator, map_smul,
            LinearMap.smul_comp]
    _ = Hecke.integratedAction μM (B.blockTensor π) hτ.1
            (∑ x : L.Cosets, c • kappaKernelTest B μU κ L (L.rep x) (L.rep x)) ∘ₗ
          leviTensorOperator B A := by
          rw [_root_.map_sum]
          apply LinearMap.ext
          intro v
          simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    _ = _ := by
          rw [hdiag]
          rfl

end Assembly

end Langlands.BaseChange.KappaVanDijk

namespace Langlands.BaseChange

universe u uV

/-- **`κ`-twisted van Dijk formula** (Henniart–Lemaire 2010, 3.7, formula (*); Henniart–Herb
1995, §4.6, Lemma 2). -/
theorem kappaVanDijk : KappaVanDijkStatement.{u, uV} := by
  intro F _ _ _ _ n B V _ _ π hπ κ hκ A hA
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace (B.Levi F) := borel _
  have _ : BorelSpace (B.Levi F) := ⟨rfl⟩
  intro μG _ μM _ μU _ μK _ _ hG hM hU φ ψ hψ
  exact KappaVanDijk.twistedDistribution_inducedKappaIntertwiner B hπ κ hκ A hA μG μM μU μK
    hG hM hU φ ψ hψ

end Langlands.BaseChange
