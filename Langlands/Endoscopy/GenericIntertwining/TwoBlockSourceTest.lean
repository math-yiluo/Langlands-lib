import Langlands.Endoscopy.GenericIntertwining.TwoBlockCellMass
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCellGeometry
import Langlands.Endoscopy.GenericIntertwining.TwoBlockWhittakerComparison
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiJacquet
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-! # The source Jacquet family on a box section

For the two-block shape `(m+1, n+1)`, a section of the induced model supported, on Shahidi's
open cell, on a box of small rectangular coordinates compares the Jacquet family with the
Shahidi Jacquet integral: the proportionality constant between them is determined by its value
on the box section. -/

noncomputable section

open MeasureTheory Set

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels

universe u w

section Geometry

variable {m n : ℕ} (R : Type*) [CommRing R]

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)

/-- An element of the domain of the Jacquet cell of `(m+1, n+1)` has its off-diagonal entries in
a set containing `0` exactly when its rectangular coordinates lie in that set. -/
theorem offDiagonal_mem_iff_reverseCoordinates (S : Set R) (hS0 : (0 : R) ∈ S)
    {g : GeneralLinear (m + 1 + (n + 1)) R} (hg : g ∈ (B₀).reverse.unipotentSubgroup R) :
    (∀ x y, x ≠ y → g x y ∈ S) ↔ ∀ a b, reverseCoordinates R g a b ∈ S := by
  constructor
  · intro h a b
    refine h _ _ fun hab => ?_
    have h1 := congrArg Fin.val hab
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · intro h x y hxy
    rw [eq_intertwiningUnipotent_of_mem_reverse R hg]
    obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm (n + 1) (m + 1))).surjective x
    obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm (n + 1) (m + 1))).surjective y
    change Shahidi.upper (n + 1) (m + 1) R (reverseCoordinates R g) i j ∈ S
    have hij : i ≠ j := fun e => hxy (by rw [e])
    clear hxy
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rename_i a b
      rw [Shahidi.upper_first_first]
      split_ifs with hab
      · exact (hij (by rw [hab])).elim
      · exact hS0
    · rename_i a b
      rw [Shahidi.upper_first_second]
      exact h a b
    · rw [Shahidi.upper_second_first]
      exact hS0
    · rename_i a b
      rw [Shahidi.upper_second_second]
      split_ifs with hab
      · exact (hij (by rw [hab])).elim
      · exact hS0

/-- The radical of the reversed shape `(n+1, m+1)` has `(n+1)(m+1)` coordinates. -/
theorem twoBlocks_reverse_radicalEntryDimension :
    (B₀).reverse.radicalEntryDimension = (n + 1) * (m + 1) := by
  unfold BlockShape.radicalEntryDimension
  rw [Finset.sum_eq_single (⟨((0 : Fin 2), (1 : Fin 2)), show (0 : Fin 2) < (1 : Fin 2) by decide⟩ :
    (B₀).reverse.UpperPair)]
  · rfl
  · rintro ⟨⟨i, j⟩, hij⟩ _ hne
    exfalso
    apply hne
    have h1 : (i : ℕ) < j := hij
    have h2 : (j : ℕ) < 2 := j.isLt
    exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  · intro h
    exact absurd (Finset.mem_univ _) h

end Geometry

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local instance : MeasurableSpace F.Carrier := borel F.Carrier

local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ}

/-- The rectangular measure of the box of matrices with all entries in `S`. -/
theorem rectangularMeasure_box (μ : AdditiveHaarMeasure F.Carrier) (S : Set F.Carrier) :
    RankinSelberg.rectangularMeasure μ (n + 1) (m + 1)
        {X : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier | ∀ a b, X a b ∈ S} =
      μ.measure S ^ ((n + 1) * (m + 1)) := by
  have hS' : {X : Fin (n + 1) → Fin (m + 1) → F.Carrier | ∀ a b, X a b ∈ S} =
      univ.pi (fun _ : Fin (n + 1) => univ.pi (fun _ : Fin (m + 1) => S)) := by
    ext X
    simp [Set.mem_pi]
  have hm : (Measure.pi fun _ : Fin (m + 1) => μ.measure) (univ.pi fun _ => S) =
      μ.measure S ^ (m + 1) := by
    rw [Measure.pi_pi]
    simp
  unfold RankinSelberg.rectangularMeasure
  change (Measure.pi fun _ : Fin (n + 1) => Measure.pi fun _ : Fin (m + 1) => μ.measure)
    {X : Fin (n + 1) → Fin (m + 1) → F.Carrier | ∀ a b, X a b ∈ S} = _
  rw [hS', Measure.pi_pi]
  simp only [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

variable (π₀ : SmoothRep.{0, u, w} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, w} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁

set_option maxHeartbeats 4000000 in
/-- Let `κ` be the constant by which the Jacquet family `Ω` at `s` is the Levi source functional
built from the Shahidi Jacquet integrals `J` of `ℓ₀ ⊗ ℓ₁`. Then `κ ℓ₀ ⊗ ℓ₁ (v) =
ω₀(-1)^(n+1) ω(v)` for every vector `v` of the inducing tensor product, where `ω₀` is the central
character of the first block. -/
theorem source_coefficient_test
    {ωc : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := F.canonicalTopologicalData.topology
      ∀ k, Classification.HasScalarCharacter ((π) k).representation GeneralLinear.scalar (ωc k))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
    (ℓ₀ : π₀ →ₗ[ℂ] ℂ) (ℓ₁ : π₁ →ₗ[ℂ] ℂ)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (s : Fin 2 → ℂ)
    (hJ : ∀ f : twoBlockCellSubmodule F m n
        (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 1),
      (J (s 0 - s 1)).val f.val =
        ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀ ℓ₁)
          (twoBlockEval F m n
            (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 0)
            (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 1) f.val) X
          ∂(RankinSelberg.rectangularMeasure μ (n + 1) (m + 1)))
    [MeasurableSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    [BorelSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    {ω : Module.Dual ℂ (BlockTensor T₀ B₀ π)}
    {Ω : ∀ s, functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F B₀).ind (leviAction F B₀ π s))}
    (h : JacquetFamily F B₀ π ψ μ.measure ω Ω)
    (κ : ℂ)
    (hκ : ∀ f : induced T₀ B₀ π s,
      (Ω s).val (source F B₀ π s f) = κ * leviSourceFunctional π₀ π₁ ψ J s f)
    (v : PiTensorProduct ℂ (Shahidi.pairCarrier π₀ π₁)) :
    κ * Shahidi.pairFunctional ℓ₀ ℓ₁ v =
      (ωc 0 (-1) : ℂ) ^ (n + 1) *
        ω ((balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
          (s 0 - s 1)).symm v) := by
  classical
  -- the scalar set `S` and the box of matrices with entries in `S`
  let S : Set F.Carrier := (F.canonicalTopologicalData.Integers : Set F.Carrier) ∩ {x | ψ.complex x = 1}
  have hψc : Continuous ψ.complex := ψ.continuous_complex
  have hSopen : IsOpen S := F.canonicalTopologicalData.isOpen_integers.inter
    ((isLocallyConstant_of_continuous_addChar ψ.complex hψc).isOpen_fiber 1)
  have hScomp : IsCompact S :=
    F.canonicalTopologicalData.isCompact_integers.inter_right (isClosed_eq hψc continuous_const)
  have hS0 : (0 : F.Carrier) ∈ S := ⟨zero_mem _, AddChar.map_zero_eq_one ψ.complex⟩
  have hSψneg : ∀ x ∈ S, ψ.complex (-x) = 1 := fun x hx => by
    have h1 : ψ.complex (-x + x) = ψ.complex (-x) * ψ.complex x := AddChar.map_add_eq_mul _ _ _
    rw [neg_add_cancel, AddChar.map_zero_eq_one, hx.2, mul_one] at h1
    exact h1.symm
  have hSmeas : MeasurableSet S := hSopen.measurableSet
  have hSfin : μ.measure S ≠ ⊤ := hScomp.measure_lt_top.ne
  have hSpos : μ.measure S ≠ 0 := (hSopen.measure_pos μ.measure ⟨0, hS0⟩).ne'
  let Box : Set (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier) := {X | ∀ a b, X a b ∈ S}
  have hBox : {X : Fin (n + 1) → Fin (m + 1) → F.Carrier | ∀ a b, X a b ∈ S} =
      univ.pi fun _ : Fin (n + 1) => univ.pi fun _ : Fin (m + 1) => S := by
    ext X
    simp [Set.mem_pi]
  have hBoxOpen : IsOpen Box := by
    change IsOpen {X : Fin (n + 1) → Fin (m + 1) → F.Carrier | ∀ a b, X a b ∈ S}
    rw [hBox]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => hSopen
  have hBoxComp : IsCompact Box := by
    change IsCompact {X : Fin (n + 1) → Fin (m + 1) → F.Carrier | ∀ a b, X a b ∈ S}
    rw [hBox]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hScomp
  let Ψ := RankinSelberg.compactOpenIndicator Box hBoxComp hBoxOpen
  have hΨ1 : ∀ X ∈ Box, Ψ X = 1 := fun X hX => by
    simp [Ψ, hX, RankinSelberg.coe_compactOpenIndicator]
  have hΨ0 : ∀ X ∉ Box, Ψ X = 0 := fun X hX => by
    simp [Ψ, hX, RankinSelberg.coe_compactOpenIndicator]
  -- the Shahidi cell section and the corresponding section of the induced model
  let σ := F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation
  have hσ0 : IsSmooth (σ 0) := (isSmooth_twist_iff _ π₀.representation
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) ((s 0 - s 1) / 2))).mpr π₀.isSmooth
  have hσ1 : IsSmooth (σ 1) := (isSmooth_twist_iff _ π₁.representation
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-((s 0 - s 1) / 2)))).mpr π₁.isSmooth
  obtain ⟨g₀, hg₀, hres⟩ := twoBlockCellSection p F m n (σ 0) (σ 1) hσ0 hσ1 Ψ v
  let e := balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ (s 0 - s 1)
  let f : induced T₀ B₀ π s := (balancedSourceChart π₀ π₁ s).symm g₀
  have hK : ∀ X ∈ Box,
      twoBlockCellPoint F m n X ∈ maximalCompact T₀ (m + 1 + (n + 1)) := fun X hX =>
    (Conductor.mem_integralSubgroup F.canonicalTopologicalData.Integers (m + 1 + n) (twoBlockCellPoint F m n X)).mp
      (mul_mem (Shahidi.OpenCell.blockWeyl_mem_integralSubgroup F m n)
        (Shahidi.OpenCell.intertwiningUnipotent_mem_integralSubgroup X
          (by intro a _ b _; exact (hX a b).1)))
  have hval : ∀ X : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier,
      inducedEval f (twoBlockCellPoint F m n X) = Box.indicator (fun _ => e.symm v) X := by
    intro X
    let y := (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv.symm g₀
    have h1 : F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1)
        π₀.representation π₁.representation g₀ (twoBlockCellPoint F m n X) =
          e (inducedEval y (twoBlockCellPoint F m n X)) := by
      have h := balancedShahidiSourceEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
        (s 0 - s 1) y (twoBlockCellPoint F m n X)
      have h2 : (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
          (s 0 - s 1)).toLinearEquiv y = g₀ := LinearEquiv.apply_symm_apply _ g₀
      rw [← h2]
      exact h
    have hy : inducedEval y (twoBlockCellPoint F m n X) = Ψ X • e.symm v := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact h1.symm.trans (hres X)
    have hf : inducedEval f (twoBlockCellPoint F m n X) =
        ((iwasawaTwist T₀ B₀ (fun i => s i - balancedTwoBlockParameter (s 0 - s 1) i)
          (twoBlockCellPoint F m n X) : ℂˣ) : ℂ) • inducedEval y (twoBlockCellPoint F m n X) :=
      rfl
    rw [hf, hy]
    by_cases hX : X ∈ Box
    · rw [hΨ1 X hX, one_smul, iwasawaTwist_of_mem _ (hK X hX), Units.val_one, one_smul,
        Set.indicator_of_mem hX]
    · rw [hΨ0 X hX, zero_smul, smul_zero, Set.indicator_of_notMem hX]
  -- the value of the Jacquet family on `f`
  have h0 : ∀ nn : (jacquetCell F B₀ μ.measure).domain,
      (standard F B₀).eval (leviAction F B₀ π s) (source F B₀ π s f)
          ((BlockModels.long F B₀)⁻¹ * nn) =
        if (∀ x y, x ≠ y → (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) x y ∈ S) then
          (ωc 0 (-1) : ℂ) ^ (n + 1) • e.symm v else 0 := by
    intro nn
    have hnn : (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈
        (B₀).reverse.unipotentSubgroup F.Carrier := nn.property
    have heq := eq_intertwiningUnipotent_of_mem_reverse F.Carrier hnn
    have hiff := offDiagonal_mem_iff_reverseCoordinates F.Carrier S hS0 hnn
    refine (source_eval F B₀ π s f _).trans ?_
    refine (inducedEval_long_inv_mul π hω s f _).trans ?_
    have hcell : Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier *
        (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) =
        twoBlockCellPoint F m n
          (reverseCoordinates F.Carrier (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier)) :=
      congrArg (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier * ·) heq
    rw [hcell, hval]
    split_ifs with hP
    · rw [Set.indicator_of_mem (s := Box)
        (show reverseCoordinates F.Carrier (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈ Box
          from hiff.mp hP)]
    · rw [Set.indicator_of_notMem (s := Box)
        (fun hX : reverseCoordinates F.Carrier
          (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈ Box => hP (hiff.mpr hX)), smul_zero]
  have hΩ := h.eval_test_offDiagonal s (source F B₀ π s f) hS0 Set.inter_subset_left
    (fun x hx => hx.2) hSmeas hSfin ((ωc 0 (-1) : ℂ) ^ (n + 1) • e.symm v) h0
  -- the value of the Levi source functional on `f`
  have hmassBox : (RankinSelberg.rectangularMeasure μ (n + 1) (m + 1)).real Box =
      μ.measure.real S ^ ((n + 1) * (m + 1)) := by
    rw [measureReal_def, measureReal_def,
      show RankinSelberg.rectangularMeasure μ (n + 1) (m + 1) Box =
        μ.measure S ^ ((n + 1) * (m + 1)) from rectangularMeasure_box μ S, ENNReal.toReal_pow]
  have hint : ∀ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀ ℓ₁)
      (twoBlockEval F m n (σ 0) (σ 1) g₀) X =
        Box.indicator (fun _ => Shahidi.pairFunctional ℓ₀ ℓ₁ v) X := by
    intro X
    change Shahidi.intertwiningJacquetKernel m n ψ X *
      Shahidi.pairFunctional ℓ₀ ℓ₁ (twoBlockRestriction F m n (σ 0) (σ 1) g₀ X) = _
    have h2 : Shahidi.pairFunctional ℓ₀ ℓ₁ (twoBlockRestriction F m n (σ 0) (σ 1) g₀ X) =
        Ψ X * Shahidi.pairFunctional ℓ₀ ℓ₁ v :=
      (congrArg (Shahidi.pairFunctional ℓ₀ ℓ₁) (hres X)).trans
        ((Shahidi.pairFunctional ℓ₀ ℓ₁).map_smul (Ψ X) v)
    rw [h2]
    by_cases hX : X ∈ Box
    · rw [hΨ1 X hX, one_mul, Set.indicator_of_mem hX,
        Shahidi.intertwiningJacquetKernel_eq_neg_corner, hSψneg _ (hX _ _), one_mul]
    · rw [hΨ0 X hX, Set.indicator_of_notMem hX, zero_mul, mul_zero]
  have hΛ : leviSourceFunctional π₀ π₁ ψ J s f =
      ((μ.measure.real S ^ ((n + 1) * (m + 1)) : ℝ) : ℂ) * Shahidi.pairFunctional ℓ₀ ℓ₁ v := by
    have hc : balancedSourceChart π₀ π₁ s f = g₀ := LinearEquiv.apply_symm_apply _ g₀
    refine (leviSourceFunctional_eq_chart π₀ π₁ ψ J s f).trans ?_
    rw [hc]
    refine (hJ ⟨g₀, hg₀⟩).trans ?_
    refine (integral_congr_ae (Filter.Eventually.of_forall fun X => hint X)).trans ?_
    rw [integral_indicator hBoxOpen.measurableSet, setIntegral_const, Complex.real_smul,
      hmassBox]
  -- comparison
  have key := hΩ.symm.trans ((hκ f).trans (congrArg (κ * ·) hΛ))
  rw [map_smul, smul_eq_mul, twoBlocks_reverse_radicalEntryDimension] at key
  have hM : ((μ.measure.real S ^ ((n + 1) * (m + 1)) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < μ.measure.real S := ENNReal.toReal_pos hSpos hSfin
    exact_mod_cast (pow_pos hpos _).ne'
  apply mul_left_cancel₀ hM
  linear_combination -key

end Padic

end Langlands.Endoscopy.GenericIntertwining
