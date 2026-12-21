import Langlands.Endoscopy.GenericIntertwining.TwoBlockSourceTest
import Langlands.Representation.Shahidi.SwappedJacquetTransport
import Langlands.Representation.Shahidi.PinnedEvaluationSphericalIntertwining

/-! # The target Jacquet family on a box section

For the exchanged two-block shape `(n+1, m+1)`, a section of the induced model which, read in
Shahidi's exchanged source induction, is supported on a box of small rectangular coordinates
compares the Jacquet family with the Shahidi Jacquet integral of the exchanged pair. -/

noncomputable section

open MeasureTheory Set

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels

universe u w

section Geometry

variable {m n : ℕ} (R : Type*) [CommRing R]

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

/-- An element of the domain of the Jacquet cell of the exchanged shape `(n+1, m+1)` has its
off-diagonal entries in a set containing `0` exactly when its rectangular coordinates lie in that
set. -/
theorem offDiagonal_mem_iff_upperCoordinates (S : Set R) (hS0 : (0 : R) ∈ S)
    {g : GeneralLinear (m + 1 + (n + 1)) R}
    (hg : g ∈ ((permutedShape B₀ τ).reverse).unipotentSubgroup R) :
    (∀ x y, x ≠ y → g x y ∈ S) ↔ ∀ a b, upperCoordinates R g a b ∈ S := by
  constructor
  · intro h a b
    refine h _ _ fun hab => ?_
    have h1 := congrArg Fin.val hab
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · intro h x y hxy
    rw [eq_upper_of_mem_permuted_reverse R hg]
    induction x using Fin.addCases <;> induction y using Fin.addCases
    · rename_i a b
      rw [Shahidi.upper_first_first]
      split_ifs with hab
      · exact (hxy (by rw [hab])).elim
      · exact hS0
    · rename_i a b
      rw [Shahidi.upper_first_second]
      exact h a b
    · rw [Shahidi.upper_second_first]
      exact hS0
    · rename_i a b
      rw [Shahidi.upper_second_second]
      split_ifs with hab
      · exact (hxy (by rw [hab])).elim
      · exact hS0

/-- The radical of the reversed exchanged shape `(m+1, n+1)` has `(m+1)(n+1)` coordinates. -/
theorem permutedTwoBlocks_reverse_radicalEntryDimension :
    ((permutedShape B₀ τ).reverse).radicalEntryDimension = (m + 1) * (n + 1) := by
  unfold BlockShape.radicalEntryDimension
  rw [Finset.sum_eq_single (⟨((0 : Fin 2), (1 : Fin 2)), show (0 : Fin 2) < (1 : Fin 2) by decide⟩ :
    ((permutedShape B₀ τ).reverse).UpperPair)]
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

/-- Shahidi's rank swap carries `w_(m,n)⁻¹ u(Y)` to the cell point `w_(n,m) u'(Y)` of the
exchanged pair. -/
theorem swapRank_blockWeyl_inv_mul_upper (Y : Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier) :
    Shahidi.swapRank (n + 1) (m + 1) F.Carrier
        ((Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
          Shahidi.upper (m + 1) (n + 1) F.Carrier Y) =
      twoBlockCellPoint F n m Y := by
  rw [map_mul, map_inv, Shahidi.swapRank_blockWeyl, inv_inv]
  rfl

variable (π₀ : SmoothRep.{0, u, w} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, w} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

set_option maxHeartbeats 4000000 in
/-- Let `κ'` be the constant by which the Jacquet family `Ω'` of the exchanged shape at the
exchanged parameter is the Levi target functional built from the Shahidi Jacquet integrals `J'`
of `ℓ₁ ⊗ ℓ₀`. Then `κ' ℓ₁ ⊗ ℓ₀ (v') = ω₁(-1)^(m+1) ω'(v')` for every vector `v'` of the
exchanged inducing tensor product, where `ω₁` is the central character of the second block. -/
theorem target_coefficient_test
    {ωc : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := F.canonicalTopologicalData.topology
      ∀ k, Classification.HasScalarCharacter ((π) k).representation GeneralLinear.scalar (ωc k))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
    (ℓ₀ : π₀ →ₗ[ℂ] ℂ) (ℓ₁ : π₁ →ₗ[ℂ] ℂ)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (s : Fin 2 → ℂ)
    (hJ' : ∀ f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 1),
      (J' (-(s 0 - s 1))).val f.val =
        ∫ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₁ ℓ₀)
          (twoBlockEval F n m
            (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
              π₀.representation 0)
            (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
              π₀.representation 1) f.val) X
          ∂(RankinSelberg.rectangularMeasure μ (m + 1) (n + 1)))
    [MeasurableSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    [BorelSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    {ω' : Module.Dual ℂ (BlockTensor T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π))}
    {Ω' : ∀ s, functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F (permutedShape B₀ τ)).ind
        (leviAction F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) s))}
    (h' : JacquetFamily F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) ψ
      μ.measure ω' Ω')
    (κ' : ℂ)
    (hκ' : ∀ f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s),
      (Ω' (permutedParameter (B := B₀) τ s)).val
          (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
            (permutedParameter (B := B₀) τ s) f) =
        κ' * leviTargetFunctional π₀ π₁ ψ J' s f)
    (v' : PiTensorProduct ℂ (Shahidi.pairCarrier π₁ π₀)) :
    κ' * Shahidi.pairFunctional ℓ₁ ℓ₀ v' =
      (ωc 1 (-1) : ℂ) ^ (m + 1) *
        ω' ((balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
          (s 0 - s 1)).symm v') := by
  classical
  -- the scalar set `S` and the box of matrices with entries in `S`
  let S : Set F.Carrier := (F.canonicalTopologicalData.Integers : Set F.Carrier) ∩
    {x | ψ.complex x = 1}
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
  let Box : Set (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier) := {X | ∀ a b, X a b ∈ S}
  have hBox : {X : Fin (m + 1) → Fin (n + 1) → F.Carrier | ∀ a b, X a b ∈ S} =
      univ.pi fun _ : Fin (m + 1) => univ.pi fun _ : Fin (n + 1) => S := by
    ext X
    simp [Set.mem_pi]
  have hBoxOpen : IsOpen Box := by
    change IsOpen {X : Fin (m + 1) → Fin (n + 1) → F.Carrier | ∀ a b, X a b ∈ S}
    rw [hBox]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => hSopen
  have hBoxComp : IsCompact Box := by
    change IsCompact {X : Fin (m + 1) → Fin (n + 1) → F.Carrier | ∀ a b, X a b ∈ S}
    rw [hBox]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hScomp
  let Ψ := RankinSelberg.compactOpenIndicator Box hBoxComp hBoxOpen
  have hΨ1 : ∀ X ∈ Box, Ψ X = 1 := fun X hX => by
    simp [Ψ, hX, RankinSelberg.coe_compactOpenIndicator]
  have hΨ0 : ∀ X ∉ Box, Ψ X = 0 := fun X hX => by
    simp [Ψ, hX, RankinSelberg.coe_compactOpenIndicator]
  -- the exchanged Shahidi cell section and the corresponding section of the induced model
  let σ := F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
    π₀.representation
  have hσ0 : IsSmooth (σ 0) := (isSmooth_twist_iff _ π₁.representation
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1)
      ((-(s 0 - s 1)) / 2))).mpr π₁.isSmooth
  have hσ1 : IsSmooth (σ 1) := (isSmooth_twist_iff _ π₀.representation
    (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1)
      (-((-(s 0 - s 1)) / 2)))).mpr π₀.isSmooth
  obtain ⟨g₀, hg₀, hres⟩ := twoBlockCellSection p F n m (σ 0) (σ 1) hσ0 hσ1 Ψ v'
  let e := balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ (s 0 - s 1)
  let f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) := (balancedTargetChart π₀ π₁ s).symm g₀
  have hK : ∀ Y ∈ Box,
      (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ * Shahidi.upper (m + 1) (n + 1) F.Carrier Y ∈
        maximalCompact T₀ (m + 1 + (n + 1)) := fun Y hY => by
    have hc : twoBlockCellPoint F n m Y ∈ maximalCompact T₀ (n + 1 + (m + 1)) :=
      (Conductor.mem_integralSubgroup F.canonicalTopologicalData.Integers (n + 1 + m)
        (twoBlockCellPoint F n m Y)).mp
        (mul_mem (Shahidi.OpenCell.blockWeyl_mem_integralSubgroup F n m)
          (Shahidi.OpenCell.intertwiningUnipotent_mem_integralSubgroup Y
            (by intro a _ b _; exact (hY a b).1)))
    have h := Shahidi.swapRank_mem_maximalCompact F hc
    rw [← swapRank_blockWeyl_inv_mul_upper Y, Shahidi.swapRank_swapRank] at h
    exact h
  have hval : ∀ Y : Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier,
      inducedEval f ((Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
          Shahidi.upper (m + 1) (n + 1) F.Carrier Y) =
        Box.indicator (fun _ => e.symm v') Y := by
    intro Y
    let gY := (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
      Shahidi.upper (m + 1) (n + 1) F.Carrier Y
    let u := F.canonicalTopologicalData.shahidiTargetUnswap (Nat.succ_pos m) (Nat.succ_pos n)
      (s 0 - s 1) π₀.representation π₁.representation g₀
    let y := (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv.symm u
    have h1 : F.canonicalTopologicalData.shahidiTargetEval (Nat.succ_pos m) (Nat.succ_pos n)
        (s 0 - s 1) π₀.representation π₁.representation u gY = e (inducedEval y gY) := by
      have h := balancedShahidiTargetEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
        (s 0 - s 1) y gY
      have h2 : (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
          (s 0 - s 1)).toLinearEquiv y = u := LinearEquiv.apply_symm_apply _ u
      rw [← h2]
      exact h
    have h3 : F.canonicalTopologicalData.shahidiTargetEval (Nat.succ_pos m) (Nat.succ_pos n)
        (s 0 - s 1) π₀.representation π₁.representation u gY =
          F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m)
            (-(s 0 - s 1)) π₁.representation π₀.representation g₀
            (Shahidi.swapRank (n + 1) (m + 1) F.Carrier gY) :=
      F.canonicalTopologicalData.shahidiTargetUnswap_eval (Nat.succ_pos m) (Nat.succ_pos n)
        (s 0 - s 1) π₀.representation π₁.representation g₀ gY
    have h4 : F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m)
        (-(s 0 - s 1)) π₁.representation π₀.representation g₀
          (Shahidi.swapRank (n + 1) (m + 1) F.Carrier gY) = Ψ Y • v' :=
      (congrArg (F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m)
        (-(s 0 - s 1)) π₁.representation π₀.representation g₀)
          (swapRank_blockWeyl_inv_mul_upper Y)).trans (hres Y)
    have hy : inducedEval y gY = Ψ Y • e.symm v' := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact h1.symm.trans (h3.trans h4)
    have hf : inducedEval f gY =
        ((iwasawaTwist T₀ (permutedShape B₀ τ)
          (fun i => permutedParameter (B := B₀) τ s i -
            permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1)) i)
          gY : ℂˣ) : ℂ) • inducedEval y gY :=
      rfl
    change inducedEval f gY = _
    rw [hf, hy]
    by_cases hY : Y ∈ Box
    · rw [hΨ1 Y hY, one_smul, iwasawaTwist_of_mem _ (hK Y hY), Units.val_one, one_smul,
        Set.indicator_of_mem hY]
    · rw [hΨ0 Y hY, zero_smul, smul_zero, Set.indicator_of_notMem hY]
  -- the value of the Jacquet family on `f`
  have h0 : ∀ nn : (jacquetCell F (permutedShape B₀ τ) μ.measure).domain,
      (standard F (permutedShape B₀ τ)).eval
          (leviAction F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
            (permutedParameter (B := B₀) τ s))
          (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
            (permutedParameter (B := B₀) τ s) f)
          ((BlockModels.long F (permutedShape B₀ τ))⁻¹ * nn) =
        if (∀ x y, x ≠ y → (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) x y ∈ S) then
          (ωc 1 (-1) : ℂ) ^ (m + 1) • e.symm v' else 0 := by
    intro nn
    have hnn : (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈
        ((permutedShape B₀ τ).reverse).unipotentSubgroup F.Carrier := nn.property
    have heq := eq_upper_of_mem_permuted_reverse F.Carrier hnn
    have hiff := offDiagonal_mem_iff_upperCoordinates F.Carrier S hS0 hnn
    refine (source_eval F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) f _).trans ?_
    refine (inducedEval_long_inv_mul_permuted π hω (permutedParameter (B := B₀) τ s) f _).trans ?_
    have hcell : (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
        (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) =
        (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
          Shahidi.upper (m + 1) (n + 1) F.Carrier
            (upperCoordinates F.Carrier (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier)) :=
      congrArg ((Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ * ·) heq
    rw [hcell, hval]
    split_ifs with hP
    · rw [Set.indicator_of_mem (s := Box)
        (show upperCoordinates F.Carrier (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈ Box
          from hiff.mp hP)]
    · rw [Set.indicator_of_notMem (s := Box)
        (fun hX : upperCoordinates F.Carrier
          (nn : GeneralLinear (m + 1 + (n + 1)) F.Carrier) ∈ Box => hP (hiff.mpr hX)), smul_zero]
  have hΩ := h'.eval_test_offDiagonal (permutedParameter (B := B₀) τ s)
    (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) f) hS0 Set.inter_subset_left
    (fun x hx => hx.2) hSmeas hSfin ((ωc 1 (-1) : ℂ) ^ (m + 1) • e.symm v') h0
  -- the value of the Levi target functional on `f`
  have hmassBox : (RankinSelberg.rectangularMeasure μ (m + 1) (n + 1)).real Box =
      μ.measure.real S ^ ((m + 1) * (n + 1)) := by
    rw [measureReal_def, measureReal_def,
      show RankinSelberg.rectangularMeasure μ (m + 1) (n + 1) Box =
        μ.measure S ^ ((m + 1) * (n + 1)) from rectangularMeasure_box (m := n) (n := m) μ S,
      ENNReal.toReal_pow]
  have hint : ∀ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₁ ℓ₀)
      (twoBlockEval F n m (σ 0) (σ 1) g₀) X =
        Box.indicator (fun _ => Shahidi.pairFunctional ℓ₁ ℓ₀ v') X := by
    intro X
    change Shahidi.intertwiningJacquetKernel n m ψ X *
      Shahidi.pairFunctional ℓ₁ ℓ₀ (twoBlockRestriction F n m (σ 0) (σ 1) g₀ X) = _
    have h2 : Shahidi.pairFunctional ℓ₁ ℓ₀ (twoBlockRestriction F n m (σ 0) (σ 1) g₀ X) =
        Ψ X * Shahidi.pairFunctional ℓ₁ ℓ₀ v' :=
      (congrArg (Shahidi.pairFunctional ℓ₁ ℓ₀) (hres X)).trans
        ((Shahidi.pairFunctional ℓ₁ ℓ₀).map_smul (Ψ X) v')
    rw [h2]
    by_cases hX : X ∈ Box
    · rw [hΨ1 X hX, one_mul, Set.indicator_of_mem hX,
        Shahidi.intertwiningJacquetKernel_eq_neg_corner, hSψneg _ (hX _ _), one_mul]
    · rw [hΨ0 X hX, Set.indicator_of_notMem hX, zero_mul, mul_zero]
  have hΛ : leviTargetFunctional π₀ π₁ ψ J' s f =
      ((μ.measure.real S ^ ((m + 1) * (n + 1)) : ℝ) : ℂ) * Shahidi.pairFunctional ℓ₁ ℓ₀ v' := by
    have hc : balancedTargetChart π₀ π₁ s f = g₀ := LinearEquiv.apply_symm_apply _ g₀
    refine (leviTargetFunctional_eq_chart π₀ π₁ ψ J' s f).trans ?_
    rw [hc]
    refine (hJ' ⟨g₀, hg₀⟩).trans ?_
    refine (integral_congr_ae (Filter.Eventually.of_forall fun X => hint X)).trans ?_
    rw [integral_indicator hBoxOpen.measurableSet, setIntegral_const, Complex.real_smul,
      hmassBox]
  -- comparison
  have key := hΩ.symm.trans ((hκ' f).trans (congrArg (κ' * ·) hΛ))
  rw [map_smul, smul_eq_mul, permutedTwoBlocks_reverse_radicalEntryDimension] at key
  have hM : ((μ.measure.real S ^ ((m + 1) * (n + 1)) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < μ.measure.real S := ENNReal.toReal_pos hSpos hSfin
    exact_mod_cast (pow_pos hpos _).ne'
  apply mul_left_cancel₀ hM
  linear_combination -key

/-- The target constant read through the source tensor product: when the functional `ω'` of the
exchanged shape is `ω` transported by the reindexing of the block tensor product, the constant
`κ'` satisfies `κ' ℓ₀ ⊗ ℓ₁ (v) = ω₁(-1)^(m+1) ω(v)`. -/
theorem target_coefficient_test_reindex
    {ωc : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := F.canonicalTopologicalData.topology
      ∀ k, Classification.HasScalarCharacter ((π) k).representation GeneralLinear.scalar (ωc k))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
    (ℓ₀ : π₀ →ₗ[ℂ] ℂ) (ℓ₁ : π₁ →ₗ[ℂ] ℂ)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (s : Fin 2 → ℂ)
    (hJ' : ∀ f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 1),
      (J' (-(s 0 - s 1))).val f.val =
        ∫ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₁ ℓ₀)
          (twoBlockEval F n m
            (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
              π₀.representation 0)
            (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
              π₀.representation 1) f.val) X
          ∂(RankinSelberg.rectangularMeasure μ (m + 1) (n + 1)))
    [MeasurableSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    [BorelSpace (GeneralLinear (m + 1 + (n + 1)) F.Carrier)]
    (ω : Module.Dual ℂ (BlockTensor T₀ B₀ π))
    {Ω' : ∀ s, functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F (permutedShape B₀ τ)).ind
        (leviAction F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) s))}
    (h' : JacquetFamily F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) ψ
      μ.measure (ω.comp (tensorReindex (T := T₀) (B := B₀) π τ).symm.toLinearMap) Ω')
    (κ' : ℂ)
    (hκ' : ∀ f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s),
      (Ω' (permutedParameter (B := B₀) τ s)).val
          (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
            (permutedParameter (B := B₀) τ s) f) =
        κ' * leviTargetFunctional π₀ π₁ ψ J' s f)
    (v : PiTensorProduct ℂ (Shahidi.pairCarrier π₀ π₁)) :
    κ' * Shahidi.pairFunctional ℓ₀ ℓ₁ v =
      (ωc 1 (-1) : ℂ) ^ (m + 1) *
        ω ((balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
          (s 0 - s 1)).symm v) := by
  have h := target_coefficient_test π₀ π₁ hω ψ μ ℓ₀ ℓ₁ J' s hJ' h' κ' hκ' (Shahidi.pairFlip v)
  let e := balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ (s 0 - s 1)
  let eT := balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (s 0 - s 1)
  have hre : (tensorReindex (T := T₀) (B := B₀) π τ).symm (eT.symm (Shahidi.pairFlip v)) =
      e.symm v := by
    apply (tensorReindex (T := T₀) (B := B₀) π τ).injective
    rw [LinearEquiv.apply_symm_apply]
    apply eT.injective
    rw [LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ (balancedShahidiTargetTensorEquiv_reindex T₀ (Nat.succ_pos m)
      (Nat.succ_pos n) π₀ π₁ (s 0 - s 1) (e.symm v)).symm
    rw [LinearEquiv.apply_symm_apply]
  rw [Shahidi.pairFunctional_pairFlip] at h
  refine h.trans ?_
  change _ * ω ((tensorReindex (T := T₀) (B := B₀) π τ).symm (eT.symm (Shahidi.pairFlip v))) = _
  rw [hre]

end Padic

end Langlands.Endoscopy.GenericIntertwining
