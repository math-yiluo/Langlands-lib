import Langlands.BaseChange.InducedRotationCosetTrace
import Langlands.BaseChange.KappaVanDijk
import Langlands.BaseChange.CyclicRotationVanishing
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Group.GL.BlockDeterminant

/-! # The determinant-twisted trace of an induction on rotation cosets -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory HarmonicAnalysis JacquetLanglands
open RotationCosetTables RepeatedBlockShape MinimalRepresentativeTables BushnellKutzko
open BushnellKutzko.SplitTypeJacquet

universe u v

section Conjugation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- Conjugating the test multiplies the twisted trace by the eigenvalue of the
operator under conjugation by the representation. -/
theorem twistedDistribution_conjugation_of_measurePreserving (A : Module.End ℂ V)
    (g : G) (hg : MeasurePreserving (Distribution.conjugationHomeomorph g) μ μ)
    (c : ℂ) (hA : ∀ v, ρ g (A v) = c • A (ρ g v)) (f : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ A
      (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph g) f) =
        c * twistedDistribution μ ρ hρ A f := by
  let E : V ≃ₗ[ℂ] V :=
    { ρ g⁻¹ with
      invFun := ρ g
      left_inv := ρ.self_inv_apply g
      right_inv := ρ.inv_self_apply g }
  let T := Character.finiteRankIntegratedAction μ ρ hρ f
  let B : finiteRankEnd V := ⟨T.val.comp (c • A), T.property.comp_right _⟩
  have he :
      (⟨(Character.finiteRankIntegratedAction μ ρ hρ
        (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph g) f)).val.comp A,
        (Character.finiteRankIntegratedAction μ ρ hρ
          (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph g) f)).property.comp_right A⟩ :
        finiteRankEnd V) = FiniteRankEnd.conjugate E B := by
    apply Subtype.ext
    ext v
    simp only [LinearMap.comp_apply, Character.finiteRankIntegratedAction_coe,
      FiniteRankEnd.conjugate_apply]
    rw [Character.integratedAction_conjugation_of_measurePreserving μ ρ hρ g hg, hA]
    rfl
  calc
    _ = FiniteRankEnd.trace (FiniteRankEnd.conjugate E B) := by rw [twistedDistribution_apply, he]
    _ = twistedDistribution μ ρ hρ (c • A) f := FiniteRankEnd.trace_conjugate E B
    _ = _ := by rw [twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]

end Conjugation

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

section ConstantTerm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open ValuativeRel in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kappa_eq_one_of_integral {m : ℕ} (κ : Fˣ →* Circle)
    (hκ : ∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1)
    {g : GeneralLinear (m + 1) F} (hg : g ∈ standardMaximalCompact F (m + 1)) :
    κ (determinant g) = 1 := by
  rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup] at hg
  apply hκ
  exact CyclicRotationVanishing.valuation_det_of_mem_Kint ((mem_Kint_iff g).mpr
    ⟨fun i j => (Valuation.mem_integer_iff _ _).mp (hg.1 i j),
      fun i j => (Valuation.mem_integer_iff _ _).mp (hg.2 i j)⟩)

open Classical ValuativeRel in
set_option backward.isDefEq.respectTransparency false in
/-- The twisted trace on a repeated rotation coset is the sum of products of
block twisted traces over the tables of parabolic and parahoric shapes. -/
theorem twistedDistribution_normalizedProductInduced_rotationCoset
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m s k e : ℕ} (α : BlockShape s) (β : BlockShape k)
    (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}
    (hde : IsCoprime d (e : ℤ))
    {V : Fin β.length → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (π : ∀ j, Representation ℂ (GeneralLinear (e * β.size j) F) (V j))
    (hπ : ∀ j, IsAdmissible (π j)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (hκ₀ : ∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1)
    (A : ∀ j, Module.End ℂ (V j)) (hA : ∀ j, IsKappaIntertwiner κ (π j) (A j))
    [∀ N, MeasurableSpace (GeneralLinear N F)] [∀ N, BorelSpace (GeneralLinear N F)]
    (μi : ∀ j, Measure (GeneralLinear (e * β.size j) F)) [∀ j, (μi j).IsHaarMeasure]
    (hμi : ∀ j, μi j (standardMaximalCompact F (e * β.size j)) = 1)
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F (m + 1)) = 1) :
    let B := scaleShape β e (m + 1) hk he
    let φ := rotationCosetTest hϖ (repeatShape α e (m + 1) hN) (d * s)
    twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ)
        (inducedKappaIntertwiner B κ hκ π A hA) φ =
      ∑ a : Tables α β, ∏ j, twistedDistribution (μi j) (π j) (hπ j) (A j)
        (rotationCosetTest hϖ (periodicShape α β a e j) (d * β.size j)) := by
  intro B φ
  have : ∀ j : Fin β.length, SecondCountableTopology (GeneralLinear (e * β.size j) F) :=
    fun j => LocalFieldTopology.generalLinear_secondCountableTopology F (e * β.size j)
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F (m + 1)
  let D := twistedDistribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
    (leviTensorOperator B A)
  have hψ (x : B.Levi F) : normalizedParabolicConstantTerm F B φ x =
      ((LocalFieldData.ofInstances F).leviHalfModulus B x : ℂ) *
        ∫ y, ∫ k, φ ((k : GeneralLinear (m + 1) F)⁻¹ * B.leviEmbedding F x *
          (y : GeneralLinear (m + 1) F) * (k : GeneralLinear (m + 1) F)) *
            (κ (determinant (k : GeneralLinear (m + 1) F)) : ℂ) ∂μK ∂μU := by
    rw [← InducedRotationCosetTrace.kappaParabolicConstantTerm_one]
    refine (kappaParabolicConstantTerm_apply_unipotentSubgroup B 1
      (continuous_one_circle Fˣ) μU (orbitalDescentRadicalHaar_integral B) μK φ x).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    apply integral_congr_ae
    filter_upwards [] with k
    rw [MonoidHom.one_apply, kappa_eq_one_of_integral κ hκ₀ k.property]
  have hD (l : B.Levi F) (hl : B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1))
      (ψ : SchwartzBruhat (B.Levi F)) :
      D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ := by
    have hdet : determinant (B.leviEmbedding F l) = ∏ j, determinant (l j) := by
      rw [← B.leviInParabolic_val, determinant_blockParabolic, B.leviProjection_section]
    have hscalar : (∏ j, (κ (determinant (l j)) : ℂ)) = 1 := by
      have h := kappa_eq_one_of_integral κ hκ₀ hl
      rw [hdet, map_prod] at h
      exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun z : Circle => (z : ℂ)) h)
    have hcov (w : PiTensorProduct ℂ V) :
        B.blockTensor π l (leviTensorOperator B A w) =
          (1 : ℂ) • leviTensorOperator B A (B.blockTensor π l w) := by
      have h := blockTensor_leviTensorOperator B κ π A hA l w
      change _ = (∏ j, (κ (determinant (l j)) : ℂ)) • _ at h
      rw [hscalar] at h
      exact h
    have h := twistedDistribution_conjugation_of_measurePreserving μM
      (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ) (leviTensorOperator B A) l
      ((measurePreserving_mul_right μM l⁻¹).comp (measurePreserving_mul_left μM l)) 1 hcov ψ
    simpa only [D, one_mul] using h
  have hφ (x : GeneralLinear (m + 1) F) : φ x =
      if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) then
        (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
          (standardMaximalCompact F (m + 1))).index : ℂ) else 0 :=
    rotationCosetTest_apply hϖ _ _ x
  rw [KappaVanDijk.twistedDistribution_inducedKappaIntertwiner B hπ κ hκ A hA μG μM μU μK
    hμG (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) _ _ hψ]
  change D (normalizedParabolicConstantTerm F B φ) = _
  rw [distribution_constantTerm_eq_sum_tables hϖ α β hN hk he hde φ hφ D hD]
  have hμM : μM = Measure.pi μi := by
    apply (Measure.haarMeasure_eq_iff (leviIntegralCompacts F B) _).mpr
    rw [coe_leviIntegralCompacts,
      show {x : B.Levi F | ∀ i, x i ∈ standardMaximalCompact F (B.size i)} =
        Set.univ.pi (fun i => (standardMaximalCompact F (B.size i) : Set _)) by simp [Set.pi],
      Measure.pi_pi]
    simp [B, hμi]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hTensor (ν : Measure (B.Levi F)) [ν.IsHaarMeasure] (hν : ν = Measure.pi μi) :
      twistedDistribution ν (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
        (leviTensorOperator B A) (SchwartzBruhat.piTensor fun j =>
          rotationCosetTest hϖ (periodicShape α β a e j) (d * β.size j)) =
        ∏ j, twistedDistribution (μi j) (π j) (hπ j) (A j)
          (rotationCosetTest hϖ (periodicShape α β a e j) (d * β.size j)) := by
    subst ν
    exact twistedDistribution_external_piTensor μi π hπ A _
  exact hTensor μM hμM

end ConstantTerm

open Classical ValuativeRel in
/-- The determinant-twisted trace formula for normalized induction at a
rotation coset of a standard parahoric with repeated block sizes. -/
def CyclicInducedRotationTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m s k e : ℕ} (α : BlockShape s) (β : BlockShape k)
    (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}
    (_hde : IsCoprime d (e : ℤ))
    {V : Fin β.length → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (π : ∀ j, Representation ℂ (GeneralLinear (e * β.size j) F) (V j))
    (hπ : ∀ j, IsAdmissible (π j)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (_hκ₀ : ∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1)
    (A : ∀ j, Module.End ℂ (V j)) (hA : ∀ j, IsKappaIntertwiner κ (π j) (A j))
    [∀ N, MeasurableSpace (GeneralLinear N F)] [∀ N, BorelSpace (GeneralLinear N F)]
    (μi : ∀ j, Measure (GeneralLinear (e * β.size j) F)) [∀ j, (μi j).IsHaarMeasure]
    (_hμi : ∀ j, μi j (standardMaximalCompact F (e * β.size j)) = 1)
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (_hμG : μG (standardMaximalCompact F (m + 1)) = 1),
    let B := scaleShape β e (m + 1) hk he
    let φ := rotationCosetTest hϖ (repeatShape α e (m + 1) hN) (d * s)
    twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ)
        (inducedKappaIntertwiner B κ hκ π A hA) φ =
      ∑ a : Tables α β, ∏ j, twistedDistribution (μi j) (π j) (hπ j) (A j)
        (rotationCosetTest hϖ (periodicShape α β a e j) (d * β.size j))

theorem cyclicInducedRotationTrace : CyclicInducedRotationTraceStatement.{u, v} := by
  intro F _ _ _ _ ϖ hϖ m s k e α β hN hk he d hde V _ _ π hπ κ hκ hκ₀ A hA _ _ μi _ hμi μG _ hμG
  exact twistedDistribution_normalizedProductInduced_rotationCoset hϖ α β hN hk he hde
    π hπ κ hκ hκ₀ A hA μi hμi μG hμG

end Langlands.BaseChange
