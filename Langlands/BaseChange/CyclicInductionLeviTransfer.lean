import Langlands.BaseChange.CyclicInductionLevi
import Langlands.BaseChange.CyclicInductionSign
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular
import Langlands.LocalField.PadicResidueNormalization

/-! # The factors of cyclic induction under two-block descent -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.Unramified
open Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockJacquet _root_.Polynomial
open scoped _root_.Polynomial

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

private theorem weylDiscriminant_rankCongr {K : Type*} [Field K] {n l : ℕ}
    (h : n = l) (g : GeneralLinear n K) :
    weylDiscriminant (GeneralLinear.reindex (R := K) (finCongr h) g) = weylDiscriminant g := by
  subst l
  have hg : GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hg]

private theorem weylDiscriminant_ne_zero_of_regular {K : Type*} [Field K] {n : ℕ}
    (g : GeneralLinear n K) (hg : IsRegularSemisimple g) : weylDiscriminant g ≠ 0 := by
  let T : WeylTorus K n := ⟨glCentralizer g, g, hg, rfl⟩
  have h : g ∈ glCentralizer g := by
    rw [glCentralizer_eq_centralizer]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  exact T.weylDiscriminant_ne_zero ⟨⟨g, h⟩, hg⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]
  {d rG rH : ℕ} {mG mH : Fin 2 → ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

local notation "BG" => succBlockShape mG hG
local notation "BH" => succBlockShape mH hH
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F.Carrier
local notation "absE" => LocalField.residueNormalizedAbsoluteValue E.Carrier

private theorem residueNormalizedAbsoluteValue_norm_padic (x : E.Carrier) :
    absF (Algebra.norm F.Carrier x) = absE x := by
  rw [F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs,
    E.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs]
  exact LocalClassField.normalizedAbs_relative_norm F E _ _ x

/-- The positive part of the transfer factor cancels the normalized parabolic
weights and leaves the product of the positive block transfer factors. -/
theorem inductionTransferFactorOne_twoBlock (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (BH).Levi E.Carrier)
    (hRegH : IsRegularSemisimple ((BH).leviEmbedding E.Carrier L))
    (hRegG : IsRegularSemisimple ((BG).leviEmbedding F.Carrier
      (restrictionLeviComponents b hG hH hBlocks L)))
    (hHBlocks : ∀ i, IsRegularSemisimple (L i))
    (hGBlocks : ∀ i, IsRegularSemisimple (restrictionLeviComponents b hG hH hBlocks L i)) :
    inductionTransferFactorOne b ((BH).leviEmbedding E.Carrier L) *
        (Real.sqrt (absF (relativeParabolicDiscriminant BG F.Carrier
          (restrictionLeviComponents b hG hH hBlocks L))))⁻¹ =
      (Real.sqrt (absE (relativeParabolicDiscriminant BH E.Carrier L)))⁻¹ *
        (inductionTransferFactorOne b (L 0) * inductionTransferFactorOne b (L 1)) := by
  let LG := restrictionLeviComponents b hG hH hBlocks L
  let G := fun i : Fin 2 => restrictionEmbedding b (mH i + 1) (L i)
  let g := restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier L)
  let γ := (BH).leviEmbedding E.Carrier L
  let a (i : Fin 2) := Real.sqrt (absF (weylDiscriminant (G i)))
  let c (i : Fin 2) := Real.sqrt (absE (weylDiscriminant (L i)))
  let A := Real.sqrt (absF (relativeParabolicDiscriminant BG F.Carrier LG))
  let C := Real.sqrt (absE (relativeParabolicDiscriminant BH E.Carrier L))
  have hSingle (i : Fin 2) : weylDiscriminant (LG i) = weylDiscriminant (G i) := by
    change weylDiscriminant (GeneralLinear.reindex (R := F.Carrier) (finCongr (hBlocks i)).symm (G i)) = _
    rw [finCongr_symm, weylDiscriminant_rankCongr]
  have hg : weylDiscriminant g = weylDiscriminant (G 0) * weylDiscriminant (G 1) *
      relativeParabolicDiscriminant BG F.Carrier LG := by
    change weylDiscriminant (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier L)) = _
    rw [restrictionEmbedding_leviEmbedding b hG hH hn hBlocks, weylDiscriminant_rankCongr,
      weylDiscriminant_leviEmbedding BG _ hGBlocks, Fin.prod_univ_two, hSingle 0, hSingle 1]
  have hγ : weylDiscriminant γ = weylDiscriminant (L 0) * weylDiscriminant (L 1) *
      relativeParabolicDiscriminant BH E.Carrier L := by
    change weylDiscriminant ((BH).leviEmbedding E.Carrier L) = _
    rw [weylDiscriminant_leviEmbedding BH _ hHBlocks, Fin.prod_univ_two]
  have hAbsG : Real.sqrt (absF (weylDiscriminant g)) = a 0 * a 1 * A := by
    rw [hg, map_mul, map_mul, Real.sqrt_mul (mul_nonneg ((absF).nonneg _) ((absF).nonneg _)),
      Real.sqrt_mul ((absF).nonneg _)]
  have hAbsH : Real.sqrt (absE (weylDiscriminant γ)) = c 0 * c 1 * C := by
    rw [hγ, map_mul, map_mul, Real.sqrt_mul (mul_nonneg ((absE).nonneg _) ((absE).nonneg _)),
      Real.sqrt_mul ((absE).nonneg _)]
  have hA : A ≠ 0 := (Real.sqrt_pos.mpr
    ((absF).pos_iff.mpr (relativeParabolicDiscriminant_ne_zero BG hRegG))).ne'
  have hC : C ≠ 0 := (Real.sqrt_pos.mpr
    ((absE).pos_iff.mpr (relativeParabolicDiscriminant_ne_zero BH hRegH))).ne'
  have hc (i : Fin 2) : c i ≠ 0 := (Real.sqrt_pos.mpr
    ((absE).pos_iff.mpr (weylDiscriminant_ne_zero_of_regular (L i) (hHBlocks i)))).ne'
  have hOne (i : Fin 2) : inductionTransferFactorOne b (L i) = a i / c i := by
    simp only [inductionTransferFactorOne, residueNormalizedAbsoluteValue_norm_padic F E, a, c, G]
  have hOneG : inductionTransferFactorOne b γ = (a 0 * a 1 * A) / (c 0 * c 1 * C) := by
    rw [← hAbsG, ← hAbsH]
    simp only [inductionTransferFactorOne, residueNormalizedAbsoluteValue_norm_padic F E, g, γ]
  change inductionTransferFactorOne b γ * A⁻¹ =
    C⁻¹ * (inductionTransferFactorOne b (L 0) * inductionTransferFactorOne b (L 1))
  rw [hOneG, hOne 0, hOne 1]
  field_simp [hA, hC, hc 0, hc 1]

private theorem resultant_mul_mul {K : Type*} [Field K]
    {P Q S T : K[X]} (hP : P.Monic) (hQ : Q.Monic) (hS : S.Monic) (hT : T.Monic) :
    resultant (P * Q) (S * T) =
      (resultant P S * resultant P T) * (resultant Q S * resultant Q T) := by
  have h (U : K[X]) :
      resultant U (S * T) = resultant U S * resultant U T := by
    simpa only [hS.natDegree_mul hT] using
      resultant_mul_right U S T U.natDegree le_rfl
  rw [hP.natDegree_mul hQ]
  exact (resultant_mul_left P Q (S * T) (S * T).natDegree le_rfl).trans
    (congrArg₂ (· * ·) (h P) (h Q))

private theorem ord_resultant_map (τ : E.Carrier ≃ₐ[F.Carrier] E.Carrier)
    (P Q : E.Carrier[X]) :
    E.canonicalTopologicalData.ord (resultant (P.map τ.toRingHom) (Q.map τ.toRingHom)) =
      E.canonicalTopologicalData.ord (resultant P Q) := by
  have hinj : Function.Injective τ.toRingHom := RingHom.injective _
  rw [resultant_map_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
  exact ord_algEquiv F E τ _

private theorem ord_resultant_swap {P Q : E.Carrier[X]} (h : resultant Q P ≠ 0) :
    E.canonicalTopologicalData.ord (resultant P Q) =
      E.canonicalTopologicalData.ord (resultant Q P) := by
  rw [resultant_comm P Q P.natDegree Q.natDegree,
    E.canonicalTopologicalData.ord_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h,
    ord_minus_one_pow E, zero_add]

/-- In even degree the two mixed resultants in the block expansion have the
same order. The order-two automorphism exchanges them after reversing arguments. -/
private theorem order_two_resultant_sign {σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier}
    (hσ : IsCyclicAlgebra σ d) (k : ℕ) (hd : d = 2 * k)
    (L : (BH).Levi E.Carrier)
    (hReg : IsRegularSemisimple (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier L))) :
    let γ := (BH).leviEmbedding E.Carrier L
    (-1 : ℂ) ^ E.canonicalTopologicalData.ord
        (charpolyResultant γ (entrywiseAut (σ ^ k) (rH + 1) γ)) =
      ((-1 : ℂ) ^ E.canonicalTopologicalData.ord
        (charpolyResultant (L 0) (entrywiseAut (σ ^ k) (mH 0 + 1) (L 0)))) *
      ((-1 : ℂ) ^ E.canonicalTopologicalData.ord
        (charpolyResultant (L 1) (entrywiseAut (σ ^ k) (mH 1 + 1) (L 1)))) := by
  let γ := (BH).leviEmbedding E.Carrier L
  let τ := σ ^ k
  let P := (L 0).val.charpoly
  let Q := (L 1).val.charpoly
  let S := P.map τ.toRingHom
  let T := Q.map τ.toRingHom
  let f := E.canonicalTopologicalData.ord
  have hτ : τ * τ = 1 := by
    change σ ^ k * σ ^ k = 1
    rw [← pow_add, ← two_mul, ← hd]
    exact hσ.pow_eq_one
  have hMap : τ.toRingHom.comp τ.toRingHom = RingHom.id E.Carrier := by
    ext x
    exact DFunLike.congr_fun hτ x
  have hT : T.map τ.toRingHom = Q := by
    change (Q.map τ.toRingHom).map τ.toRingHom = Q
    rw [Polynomial.map_map, hMap, Polynomial.map_id]
  have hγ : γ.val.charpoly = P * Q := by
    change ((BH).leviEmbedding E.Carrier L).val.charpoly = _
    rw [charpoly_leviEmbedding, Fin.prod_univ_two]
  let R := charpolyResultant γ (entrywiseAut τ (rH + 1) γ)
  have hR : R = (resultant P S * resultant P T) * (resultant Q S * resultant Q T) := by
    change resultant γ.val.charpoly (γ.val.map τ.toRingHom).charpoly = _
    rw [Matrix.charpoly_map, hγ, Polynomial.map_mul]
    exact resultant_mul_mul (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
      ((Matrix.charpoly_monic _).map _) ((Matrix.charpoly_monic _).map _)
  have hdpos : 0 < d := hσ.pos
  have hkpos : 0 < k := by omega
  let i : Fin d := ⟨0, hdpos⟩
  let j : Fin d := ⟨k, by omega⟩
  have hij : i ≠ j := by
    intro h
    have h' : 0 = k := congrArg Fin.val h
    omega
  have hRne : R ≠ 0 := by
    have hc : IsCoprime (entrywiseAut (σ ^ (i : ℕ)) (rH + 1) γ).val.charpoly
        (entrywiseAut (σ ^ (j : ℕ)) (rH + 1) γ).val.charpoly :=
      (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hReg).2 hij
    have h0 : entrywiseAut (σ ^ (i : ℕ)) (rH + 1) γ = γ := by
      change entrywiseAut (σ ^ 0) (rH + 1) γ = γ
      rw [pow_zero, entrywiseAut_one_apply]
    rw [h0] at hc
    exact resultant_ne_zero _ _ hc
  have hNe := mul_ne_zero_iff.mp (hR ▸ hRne :
    (resultant P S * resultant P T) * (resultant Q S * resultant Q T) ≠ 0)
  obtain ⟨hPS, hPT⟩ := mul_ne_zero_iff.mp hNe.1
  obtain ⟨hQS, hQT⟩ := mul_ne_zero_iff.mp hNe.2
  have hCross : f (resultant P T) = f (resultant Q S) := by
    have h := ord_resultant_map F E τ P T
    rw [hT] at h
    exact h.symm.trans (ord_resultant_swap E hQS)
  have hOrd :
      f R = (f (resultant P S) + f (resultant Q T)) + 2 * f (resultant Q S) := by
    change E.canonicalTopologicalData.ord R = _
    rw [hR, E.canonicalTopologicalData.ord_mul hNe.1 hNe.2,
      E.canonicalTopologicalData.ord_mul hPS hPT, E.canonicalTopologicalData.ord_mul hQS hQT]
    change (f (resultant P S) + f (resultant P T)) +
      (f (resultant Q S) + f (resultant Q T)) = _
    rw [hCross]
    ring
  have hLeft : charpolyResultant (L 0) (entrywiseAut τ (mH 0 + 1) (L 0)) = resultant P S := by
    change resultant P ((L 0).val.map τ.toRingHom).charpoly = _
    rw [Matrix.charpoly_map]
  have hRight : charpolyResultant (L 1) (entrywiseAut τ (mH 1 + 1) (L 1)) = resultant Q T := by
    change resultant Q ((L 1).val.map τ.toRingHom).charpoly = _
    rw [Matrix.charpoly_map]
  have hz : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  change (-1 : ℂ) ^ f R = _
  rw [hOrd, hLeft, hRight, zpow_add₀ hz,
    Even.neg_one_zpow (show Even (2 * f (resultant Q S)) from ⟨_, two_mul _⟩),
    mul_one, zpow_add₀ hz]

/-- The sign of the transfer factor multiplies across the two inducing blocks. -/
theorem inductionTransferFactorTwo_twoBlock
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (hσ : IsCyclicAlgebra σ d)
    (κ : F.Carrierˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier)
    (e : E.Carrier) (eBlock : Fin 2 → E.Carrier)
    (heU : absE e = 1) (heSig : σ e = (-1) ^ ((rH + 1) * (d - 1)) * e)
    (hBlockU : ∀ i, absE (eBlock i) = 1)
    (hBlockSig : ∀ i, σ (eBlock i) = (-1) ^ ((mH i + 1) * (d - 1)) * eBlock i)
    (L : (BH).Levi E.Carrier)
    (hReg : IsRegularSemisimple (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier L)))
    (hRegBlocks : ∀ i, IsRegularSemisimple (restrictionEmbedding b (mH i + 1) (L i))) :
    inductionTransferFactorTwo κ σ d e ((BH).leviEmbedding E.Carrier L) =
      inductionTransferFactorTwo κ σ d (eBlock 0) (L 0) *
        inductionTransferFactorTwo κ σ d (eBlock 1) (L 1) := by
  obtain ⟨hOdd, hEven⟩ :=
    cyclicInductionSign p F E he d (rH + 1) b σ hσ κ hκ e heU heSig _ hReg
  have hBlk (i : Fin 2) :=
    cyclicInductionSign p F E he d (mH i + 1) b σ hσ κ hκ
      (eBlock i) (hBlockU i) (hBlockSig i) (L i) (hRegBlocks i)
  have hDecomp := Nat.mod_add_div d 2
  by_cases hd : d % 2 = 0
  · have h : d = 2 * (d / 2) := by omega
    rw [hEven _ h, (hBlk 0).2 _ h, (hBlk 1).2 _ h]
    exact order_two_resultant_sign F E b hH hσ (d / 2) h L hReg
  · have h : d = 2 * (d / 2) + 1 := by omega
    rw [hOdd _ h, (hBlk 0).1 _ h, (hBlk 1).1 _ h, one_mul]

/-- The two-block transfer-factor comparison for the normalized ordinary and
weighted orbital integrals. -/
def CyclicInductionLeviTransferStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (d rG rH : ℕ) (b : Module.Basis (Fin d) F.Carrier E.Carrier)
      (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ d →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (mG mH : Fin 2 → ℕ) (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1),
      rG + 1 = (rH + 1) * d → ∀ (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d)
        (L : (succBlockShape mH hH).Levi E.Carrier),
      let shapeG := succBlockShape mG hG
      let shapeH := succBlockShape mH hH
      let normF := LocalField.residueNormalizedAbsoluteValue F.Carrier
      let normE := LocalField.residueNormalizedAbsoluteValue E.Carrier
      let γ := shapeH.leviEmbedding E.Carrier L
      let LG := restrictionLeviComponents b hG hH hBlocks L
      IsRegularSemisimple γ →
      IsRegularSemisimple (restrictionEmbedding b (rH + 1) γ) →
      IsRegularSemisimple (shapeG.leviEmbedding F.Carrier LG) →
      (∀ i, IsRegularSemisimple (L i)) →
      (∀ i, IsRegularSemisimple (LG i)) →
      (∀ i, IsRegularSemisimple (restrictionEmbedding b (mH i + 1) (L i))) →
      ∀ (e : E.Carrier) (eBlock : Fin 2 → E.Carrier),
        normE e = 1 → σ e = (-1) ^ ((rH + 1) * (d - 1)) * e →
        (∀ i, normE (eBlock i) = 1) →
        (∀ i, σ (eBlock i) = (-1) ^ ((mH i + 1) * (d - 1)) * eBlock i) →
        inductionTransferFactor b κ σ e γ *
            ((Real.sqrt (normF (relativeParabolicDiscriminant shapeG F.Carrier LG)))⁻¹ : ℝ) =
          ((Real.sqrt (normE (relativeParabolicDiscriminant shapeH E.Carrier L)))⁻¹ : ℝ) *
            (inductionTransferFactor b κ σ (eBlock 0) (L 0) *
              inductionTransferFactor b κ σ (eBlock 1) (L 1))

theorem cyclicInductionLeviTransfer : CyclicInductionLeviTransferStatement.{u, v} := by
  intro p _ F E _ _ _ he d rG rH b σ hσ κ hκ mG mH hG hH hn hBlocks L
  dsimp only
  intro hHreg hReg hGreg hHbl hGbl hRegbl e eBlock heU heSig hBlockU hBlockSig
  have hOne := inductionTransferFactorOne_twoBlock F E b hG hH hn hBlocks L hHreg hGreg hHbl hGbl
  have hTwo := inductionTransferFactorTwo_twoBlock F E b hH he σ hσ κ hκ e eBlock
    heU heSig hBlockU hBlockSig L hReg hRegbl
  simp only [inductionTransferFactor, hTwo]
  have h := congrArg Complex.ofReal hOne
  push_cast at h ⊢
  linear_combination
    (inductionTransferFactorTwo κ σ d (eBlock 0) (L 0) *
      inductionTransferFactorTwo κ σ d (eBlock 1) (L 1)) * h

end Langlands.BaseChange
