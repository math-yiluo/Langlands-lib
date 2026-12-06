import Langlands.GroupScheme.Rational.PathFundamentalWeights
import Langlands.Shimura.PEL.HarrisActualCoefficientDifferential
import Langlands.Shimura.PEL.HarrisUnitaryShiftedParameter

/-! # The lower weight of the actual dual Harris coefficient -/

noncomputable section

open Algebra NumberField CategoryTheory AlgebraicGeometry Matrix Module Langlands.GroupScheme
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] {m : ℕ}
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (b : Basis (Fin m) L W) (place : (E →+* ℝ) ≃ Fin (Nat.card (E →+* ℝ)))

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "ℂc" => CommRingCat.of ℂ
local notation "T" => GeneralLinearProduct.diagonalFactorTorus n J ℂc
local notation "P" => GeneralLinearProduct.diagonalRootDatum n J ℂ
local notation "δ" => Option (J × Fin n)
local notation "χcoords" => splitTorus.characterLatticeEquiv ℂ δ
local notation "νcoords" => splitTorus.cocharacterLatticeEquiv ℂ δ
local notation "V" => (ℂ ⊗[L] W)
local notation "φ" => D.complexLieChartEquiv C
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "dρ" => D.coefficientLie ρ
local notation "dualBlock" => fun (τ : I) (M : Matrix (Fin n) (Fin n) ℂ) =>
  -((dρ) ((j) (harrisUnitaryBlockLieInclusion τ M))).dualMap

private def descendingDiagonal : δ → ℤ :=
  fun q => q.elim 0 fun z => -(z.2.val : ℤ)

private def weightHeight : characterLattice T →+ ℤ :=
  ((P).flip.toLinearMap ((νcoords).symm descendingDiagonal)).toAddMonoidHom

omit [NumberField E] [IsTotallyReal E] in
private theorem weightHeight_apply (wt : characterLattice T) :
    weightHeight wt = ∑ q, (χcoords) wt q * descendingDiagonal q := by
  change (P).toLinearMap wt ((νcoords).symm descendingDiagonal) = _
  rw [GeneralLinearProduct.diagonalRootDatum_toLinearMap,
    splitTorus.latticePairing_eq_sum, AddEquiv.apply_symm_apply]

omit [NumberField E] [IsTotallyReal E] in
private theorem weightHeight_nonneg (B : (P).Base)
    (hB : ∀ a : GeneralLinearProduct.DiagonalRootIndex n J, a ∈ B.support →
      a.2.val.2.val = a.2.val.1.val + 1)
    {wt : characterLattice T}
    (hw : wt ∈ (GeneralLinearProduct.diagonalSplitPinning n J ℂ B).positiveRootMonoid) :
    0 ≤ weightHeight wt := by
  induction hw using AddSubmonoid.closure_induction with
  | mem wt hw =>
    obtain ⟨a, rfl⟩ := hw
    change 0 ≤ (P).root' a.val ((νcoords).symm descendingDiagonal)
    rw [GeneralLinearProduct.diagonalRootDatum_root', AddEquiv.apply_symm_apply]
    have h := hB a.val a.property
    change 0 ≤ -(a.val.2.val.1.val : ℤ) - -(a.val.2.val.2.val : ℤ)
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

private theorem packetBlockLieInclusion_diagonal (τ : I) (p : Fin n) :
    (j) (harrisUnitaryBlockLieInclusion τ (Matrix.single p p 1)) =
      D.harrisSplitDiagonalLie C place (Pi.single (some (place τ, p)) 1) := by
  let v : δ → ℂ := Pi.single (some (place τ, p)) 1
  change (φ).symm (HarrisLieAlgebra.mk 0 (Pi.single τ (Matrix.single p p 1))) =
    (φ).symm (HarrisLieAlgebra.mk (v none)
      (fun η => Matrix.diagonal fun q => v (some (place η, q))))
  apply congrArg (φ).symm
  apply HarrisLieAlgebra.ext
  · simp [v, Pi.single_apply]
  · funext η
    by_cases h : η = τ
    · subst η
      ext i k
      by_cases hik : i = k
      · subst k
        by_cases hp : p = i
        · simp [v, Pi.single_apply, hp]
        · simp [v, Pi.single_apply, hp, Ne.symm hp]
      · have hk (hi : p = i) : p ≠ k := fun he => hik (hi.symm.trans he)
        simpa [v, Matrix.single_apply, Pi.single_apply, hik] using hk
    · ext i k
      simp [v, Pi.single_apply, Matrix.diagonal_apply, h]

private theorem lie_descendingDiagonal_packetBlock (τ : I) (p q : Fin n) :
    ⁅D.harrisSplitDiagonalLie C place (fun z => (descendingDiagonal z : ℂ)),
      (j) (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1))⁆ =
      (((q.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) •
        (j) (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1)) := by
  let H := HarrisLieAlgebra.mk 0 (fun _ : I => Matrix.diagonal fun i : Fin n => -(i.val : ℂ))
  let N₀ : I → Matrix (Fin n) (Fin n) ℂ := Pi.single τ (Matrix.single p q 1)
  let N := HarrisLieAlgebra.mk 0 N₀
  have hH : D.harrisSplitDiagonalLie C place (fun z => (descendingDiagonal z : ℂ)) =
      (φ).symm H := by
    simp [CentralSimpleUnitaryData.harrisSplitDiagonalLie, descendingDiagonal, H]
  change ⁅D.harrisSplitDiagonalLie C place (fun z => (descendingDiagonal z : ℂ)), (φ).symm N⁆ = _
  rw [hH]
  change ⁅(φ).symm H, (φ).symm N⁆ = _ • (φ).symm N
  rw [← LieEquiv.map_lie, ← map_smul]
  apply congrArg (φ).symm
  apply HarrisLieAlgebra.ext
  · change (0 : ℂ) * 0 - 0 * 0 = _ • (0 : ℂ)
    simp
  · funext η
    simp only [HarrisLieAlgebra.matrices_lie]
    change Matrix.diagonal (fun i : Fin n => -(i.val : ℂ)) * N₀ η -
      N₀ η * Matrix.diagonal (fun i : Fin n => -(i.val : ℂ)) =
      (((q.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) • N₀ η
    by_cases h : η = τ
    · subst η
      simp only [N₀, Pi.single_eq_same]
      ext i k
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : p = i <;> by_cases hk : q = k <;>
        simp [Matrix.smul_apply, hi, hk, sub_eq_add_neg, add_comm]
    · simp [N₀, h]

/-- The dual of the actual coefficient has the lower-weight vector with
weights minus the algebraic highest-weight coordinates in all matrix blocks. -/
def HarrisCoefficientDualLowerWeightStatement : Prop :=
  ∀ (B : (P).Base) (lam : characterLattice T),
    (∀ a : GeneralLinearProduct.DiagonalRootIndex n J, a ∈ B.support →
      a.2.val.2.val = a.2.val.1.val + 1) →
    (GeneralLinearProduct.diagonalSplitPinning n J ℂ B).IsHighestWeight
      (harrisSplitCoefficientRepresentation D C ρ b place) lam →
    ∃ f : Module.Dual ℂ V, f ≠ 0 ∧
      (∀ (τ : I) (p q : Fin n), q < p → (dualBlock) τ (Matrix.single p q 1) f = 0) ∧
      ∀ (τ : I) (p : Fin n), (dualBlock) τ (Matrix.single p p 1) f =
        -(↑((χcoords) lam (some (place τ, p))) : ℂ) • f

set_option maxHeartbeats 900000 in
set_option maxRecDepth 1024 in
theorem harrisCoefficientDualLowerWeight :
    HarrisCoefficientDualLowerWeightStatement D C ρ b place := by
  intro B lam hB hlam
  let : IsAffineHom (harrisSplitGroup (E := E) (n := n)).X.hom := harrisSplitGroup_isAffineHom
  let pin := GeneralLinearProduct.diagonalSplitPinning n J ℂ B
  let R := harrisSplitCoefficientRepresentation D C ρ b place
  let Q := pin.representationWeightSpace R
  have hint : DirectSum.IsInternal Q := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (pin.iSupIndep_representationWeightSpace R) hlam.2.1
  let U := hint.collectedBasis (fun wt => Module.finBasis ℂ (Q wt))
  let Bv := U.map (b.baseChange ℂ).equivFun.symm
  let a₀ : Σ wt, Fin (Module.finrank ℂ (Q wt)) := ⟨lam, ⟨0, by
    change 0 < Module.finrank ℂ (pin.representationWeightSpace R lam)
    rw [hlam.2.2.1]
    decide⟩⟩
  let f := Bv.coord a₀
  have hf : f ≠ 0 := by
    intro he
    have h := DFunLike.congr_fun he (Bv a₀)
    simp [f, Module.Basis.coord_apply, Module.Basis.repr_self] at h
  have hMem (a : Σ wt, Fin (Module.finrank ℂ (Q wt))) :
      (fun p => (b.baseChange ℂ).repr (Bv a) p) ∈ Q a.1 := by
    change (b.baseChange ℂ).equivFun (Bv a) ∈ Q a.1
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      DirectSum.IsInternal.collectedBasis_coe]
    exact Submodule.coe_mem _
  have hLe (a : Σ wt, Fin (Module.finrank ℂ (Q wt))) :
      weightHeight a.1 ≤ weightHeight lam := by
    have hne : Q a.1 ≠ ⊥ := by
      intro he
      have h : 0 < Module.finrank ℂ (Q a.1) :=
        (Nat.zero_le _).trans_lt a.2.isLt
      rw [he, finrank_bot] at h
      exact (Nat.not_lt_zero _) h
    have hp := weightHeight_nonneg B hB (hlam.2.2.2 a.1 hne)
    rwa [map_sub, sub_nonneg] at hp
  let pairing := fun (wt : characterLattice T) (v : δ → ℂ) =>
    ∑ q, (χcoords wt q : ℂ) * v q
  have hEig (v : δ → ℂ) (a : Σ wt, Fin (Module.finrank ℂ (Q wt))) :
      (dρ) (D.harrisSplitDiagonalLie C place v) (Bv a) = pairing a.1 v • Bv a :=
    D.coefficientLie_harrisSplitDiagonalLie_of_mem_weightSpace ρ C place b B a.1 v (Bv a) (hMem a)
  have hEval (v : δ → ℂ) (y : V) :
      f ((dρ) (D.harrisSplitDiagonalLie C place v) y) = pairing lam v * f y := by
    have h : f.comp ((dρ) (D.harrisSplitDiagonalLie C place v)) = pairing lam v • f := by
      refine Bv.ext fun a => ?_
      rw [LinearMap.comp_apply, hEig v a, map_smul, LinearMap.smul_apply]
      by_cases ha : a = a₀
      · subst a
        rfl
      · simp [f, Module.Basis.coord_apply, Module.Basis.repr_self, Ne.symm ha]
    exact DFunLike.congr_fun h y
  refine ⟨f, hf, ?_, ?_⟩
  · intro τ p q hqp
    let v : δ → ℂ := fun z => (descendingDiagonal z : ℂ)
    let H := D.harrisSplitDiagonalLie C place v
    let N := (j) (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1))
    let d : ℤ := (q.val : ℤ) - (p.val : ℤ)
    have hpair (wt : characterLattice T) : pairing wt v = (weightHeight wt : ℂ) := by
      rw [weightHeight_apply, Int.cast_sum]
      simp only [pairing, v, Int.cast_mul]
    have had (y : V) : (dρ) H ((dρ) N y) - (dρ) N ((dρ) H y) = (d : ℂ) • (dρ) N y := by
      change (⁅(dρ) H, (dρ) N⁆ : Module.End ℂ V) y = _
      rw [← LieHom.map_lie, lie_descendingDiagonal_packetBlock, map_smul, LinearMap.smul_apply]
    refine Bv.ext fun a => ?_
    change -f ((dρ) N (Bv a)) = 0
    have h := congrArg f (had (Bv a))
    change f ((dρ) H ((dρ) N (Bv a)) - (dρ) N ((dρ) H (Bv a))) =
      f ((d : ℂ) • (dρ) N (Bv a)) at h
    rw [map_sub, hEval v, hEig v a, hpair, hpair, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    have hne : (weightHeight lam : ℂ) - (weightHeight a.1 : ℂ) - (d : ℂ) ≠ 0 := by
      have hd : d < 0 := sub_neg.mpr (by exact_mod_cast hqp)
      have hh := hLe a
      exact_mod_cast (show weightHeight lam - weightHeight a.1 - d ≠ 0 by omega)
    have hz : ((weightHeight lam : ℂ) - (weightHeight a.1 : ℂ) - (d : ℂ)) *
        f ((dρ) N (Bv a)) = 0 := by linear_combination h
    rw [(mul_eq_zero.mp hz).resolve_left hne, neg_zero]
  · intro τ p
    apply LinearMap.ext
    intro y
    change -f ((dρ) ((j) (harrisUnitaryBlockLieInclusion τ (Matrix.single p p 1))) y) =
      -(↑((χcoords) lam (some (place τ, p))) : ℂ) * f y
    rw [packetBlockLieInclusion_diagonal D C place, hEval, neg_mul]
    congr 2
    simp [pairing, Pi.single_apply]

end Langlands.Shimura.KottwitzReal
