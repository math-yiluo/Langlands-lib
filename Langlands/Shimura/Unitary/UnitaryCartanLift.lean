import Langlands.Shimura.Unitary.UnitaryCartanLiftStatement

/-! # Restriction of degree-zero chart double-coset tests -/

noncomputable section

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme
open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)

local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "G" => LocalPoints D.toSecondKindInvolution p
local notation "J" => unitaryLevel c
local notation "j" => D.unitaryLocalInclusion p

private def unitaryLevelCosetInclusion : U ⧸ J ↪ G ⧸ c.level where
  toFun := Quotient.map' (fun x : U => j x) fun x y h => by
    simpa only [QuotientGroup.leftRel_apply, unitaryLevel, Subgroup.mem_comap, map_mul, map_inv]
      using h
  inj' := Quotient.ind₂' fun x y h => by
    change ((j x : G) : G ⧸ c.level) = ((j y : G) : G ⧸ c.level) at h
    change (x : U ⧸ J) = (y : U ⧸ J)
    simpa only [QuotientGroup.eq, unitaryLevel, Subgroup.mem_comap, map_mul, map_inv] using h

private theorem unitaryLevelCosetInclusion_smul (x : U) (q : U ⧸ J) :
    unitaryLevelCosetInclusion c (x • q) = j x • unitaryLevelCosetInclusion c q := by
  induction q using QuotientGroup.induction_on with
  | H y =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    change ((j (x * y) : G) : G ⧸ c.level) = j x • ((j y : G) : G ⧸ c.level)
    rw [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Pull back the indicator on right cosets and compare the two Satake sums. -/
theorem unitaryCartanLift (hp : IsUnramifiedAt p K) : UnitaryCartanLiftStatement c hp := by
  classical
  intro m
  let e := unitaryLevelCosetInclusion c
  let ν := chartValuation c hp (Nat.zero_lt_of_lt D.rank_gt_one)
  let t := c.cocharPoint m.1
  let a := doubleCosetElement ℂ c.level t.1 (finite_doubleCosets c hp m.1)
  have hrange : ↑(heckeFun a).support ⊆ Set.range e := by
    intro q hq
    have hq' : q ∈ doubleCosets c.level t.1 := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hq) (by simp [a, heckeFun_doubleCosetElement, h])
    obtain ⟨k, rfl⟩ := hq'
    let M := AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)
    have ht : M t.1 = 1 := by
      change t.1.1.2 = 1
      rw [c.cocharPoint_multiplier, show m.1.1.2 = 0 from m.2, zpow_zero]
    have hconj : M (k.1 * t.1 * k.1⁻¹) = 1 := by simp [ht]
    obtain ⟨u, hu⟩ := (D.mem_range_unitaryLocalInclusion p _).2 hconj
    refine ⟨(u : U ⧸ J), ?_⟩
    change ((j u : G) : G ⧸ c.level) = ((k.1 * t.1 : G) : G ⧸ c.level)
    rw [hu, QuotientGroup.eq, show (k.1 * t.1 * k.1⁻¹)⁻¹ * (k.1 * t.1) = k.1 by group]
    exact k.2
  let b := Finsupp.comapDomain e (heckeFun a) e.injective.injOn
  have hpush : Finsupp.mapDomain e b = heckeFun a :=
    Finsupp.mapDomain_comapDomain e e.injective _ hrange
  have hb : b ∈ Langlands.fixedVectors (permRep ℂ J) J := by
    apply (Representation.mem_invariants _ _).mpr
    intro k
    ext q
    obtain ⟨x, rfl⟩ : ∃ x : U ⧸ J, q = (k : U) • x :=
      ⟨(k : U)⁻¹ • q, (smul_inv_smul _ _).symm⟩
    change Finsupp.mapDomain (fun q : U ⧸ J => (k : U) • q) b ((k : U) • x) = b ((k : U) • x)
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : U))]
    change heckeFun a (e x) = heckeFun a (e ((k : U) • x))
    rw [unitaryLevelCosetInclusion_smul, heckeFun_smul a (show j k.1 ∈ c.level from k.2)]
  refine ⟨⟨b, hb⟩, ?_⟩
  change unitaryCocharacterAlgebraInclusion ((unitaryChartValuation c hp).transform ℂ b) =
    ν.transform ℂ (heckeFun a)
  rw [← hpush]
  have compare (f : U ⧸ J →₀ ℂ) :
      unitaryCocharacterAlgebraInclusion ((unitaryChartValuation c hp).transform ℂ f) =
        ν.transform ℂ (Finsupp.mapDomain e f) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.mapDomain_add, hf, hg]
    | single q r =>
      rw [Finsupp.mapDomain_single, IwasawaValuation.transform_single,
        IwasawaValuation.transform_single]
      induction q using QuotientGroup.induction_on with
      | H x =>
        change AddMonoidAlgebra.mapDomain (unitaryCocharacters E K p n).subtype
          (AddMonoidAlgebra.single ((unitaryChartValuation c hp).toFun x) r) =
            AddMonoidAlgebra.single (ν.toFun (j x)) r
        rw [AddMonoidAlgebra.mapDomain_single]
        rfl
  exact compare b

end Langlands.Shimura.CentralSimpleUnitaryData
