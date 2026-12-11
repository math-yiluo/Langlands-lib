import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.Representation.Archimedean.CoverOppositeCoordinates
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # Split ray conjugation on the opposite radical -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter MeasureTheory Langlands.LinearLieGroup
open scoped ENNReal NNReal _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The opposite radical in the identity cover is the ordinary radical for the opposite pair. -/
theorem coverNbar_id : P.coverNbar (MonoidHom.id G) = P.oppositePair.nilradicalSubgroup := by
  rw [← P.oppositePair.coverN_id]
  unfold coverNbar coverN
  rw [P.nilradical_oppositePair]

private theorem neg_mem_oppositePositiveRoots_iff (α : Module.Dual ℝ P.splitPart) :
    -α ∈ P.oppositePair.positiveRoots ↔ α ∈ P.positiveRoots := by
  change (P.IsRoot (-α) ∧ 0 < (-α) (-P.regularElement)) ↔
    P.IsRoot α ∧ 0 < α P.regularElement
  rw [LinearMap.neg_apply, map_neg, neg_neg]
  exact and_congr_left' ⟨fun h => by simpa only [neg_neg] using P.isRoot_neg h, P.isRoot_neg⟩

private theorem finrank_rootSpace_neg (α : Module.Dual ℝ P.splitPart) :
    Module.finrank ℝ (P.rootSpace (-α)) = Module.finrank ℝ (P.rootSpace α) := by
  let e : P.rootSpace α ≃ₗ[ℝ] P.rootSpace (-α) :=
    { toFun := fun x => ⟨R.dagger x, P.dagger_mem_rootSpace x.property⟩
      invFun := fun x => ⟨R.dagger x, by simpa only [neg_neg] using P.dagger_mem_rootSpace x.property⟩
      left_inv := fun x => Subtype.ext (R.dagger.apply_apply x)
      right_inv := fun x => Subtype.ext (R.dagger.apply_apply x)
      map_add' := fun x y => Subtype.ext (map_add R.dagger.linear (x : 𝔸) (y : 𝔸))
      map_smul' := fun r x => Subtype.ext (map_smul R.dagger.linear r (x : 𝔸)) }
  exact e.finrank_eq.symm

/-- Opposite roots have the same multiplicities and reversed evaluations. -/
theorem rho_oppositePair (H : P.splitPart) : P.oppositePair.rho H = -P.rho H := by
  rw [P.oppositePair.rho_apply, P.rho_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  symm
  refine Finset.sum_bij (fun α _ => -α) ?_ ?_ ?_ ?_
  · intro α hα
    simpa only [Set.Finite.mem_toFinset, P.neg_mem_oppositePositiveRoots_iff] using hα
  · exact fun _ _ _ _ h => neg_injective h
  · intro α hα
    have hα' : α ∈ P.oppositePair.positiveRoots := P.oppositePair.positiveRoots_finite.mem_toFinset.mp hα
    refine ⟨-α, P.positiveRoots_finite.mem_toFinset.mpr
      ((P.neg_mem_oppositePositiveRoots_iff (-α)).mp (by simpa only [neg_neg] using hα')), neg_neg α⟩
  · intro α _
    change -((Module.finrank ℝ (P.rootSpace α) : ℝ) * α H) =
      (Module.finrank ℝ (P.rootSpace (-α)) : ℝ) * (-α) H
    rw [P.finrank_rootSpace_neg, LinearMap.neg_apply, mul_neg]

local notation "N" => P.coverNbar (MonoidHom.id G)

/-- Identify the identity-cover radical with the nilradical subgroup of the opposite pair. -/
def oppositeRadicalEquiv : N ≃ₜ* P.oppositePair.nilradicalSubgroup where
  toMulEquiv := MulEquiv.subgroupCongr P.coverNbar_id
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem opp_root_eval_neg {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.oppositePair.positiveRoots) {H : P.splitPart}
    (hH : ∀ β ∈ P.positiveRoots, 0 < β H) : α H < 0 := by
  have hpos : -α ∈ P.positiveRoots :=
    (P.neg_mem_oppositePositiveRoots_iff (-α)).mp (by simpa only [neg_neg] using hα)
  simpa only [LinearMap.neg_apply, neg_pos] using hH (-α) hpos

private theorem opposite_conj_mem {g : G} (hg : g ∈ P.leviSubgroup) (n : N) :
    g * (n : G) * g⁻¹ ∈ N := by
  let n' : P.oppositePair.nilradicalSubgroup := ⟨n, P.coverNbar_id ▸ n.property⟩
  have hmem : g * (n : G) * g⁻¹ ∈ P.oppositePair.nilradicalSubgroup :=
    (P.oppositePair.nilradicalLeviConj ⟨g, hg⟩ n').property
  exact (congrArg (fun S : Subgroup G => g * (n : G) * g⁻¹ ∈ S) P.coverNbar_id).mpr hmem

/-- Conjugate the opposite radical by the split exponential. -/
def oppositeSplitConj (H : P.splitPart) : N ≃ₜ* N := by
  let a := P.splitPartExp H
  let forward (n : N) : N := ⟨(a : G) * n * (a : G)⁻¹, P.opposite_conj_mem a.property n⟩
  let reverse (n : N) : N := ⟨(a : G)⁻¹ * n * (a : G), by
    simpa only [inv_inv] using P.opposite_conj_mem (P.leviSubgroup.inv_mem a.property) n⟩
  refine
    { toFun := forward
      invFun := reverse
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro n
    apply Subtype.ext
    change (a : G)⁻¹ * ((a : G) * n * (a : G)⁻¹) * (a : G) = n
    group
  · intro n
    apply Subtype.ext
    change (a : G) * ((a : G)⁻¹ * n * (a : G)) * (a : G)⁻¹ = n
    group
  · intro n m
    apply Subtype.ext
    change (a : G) * ((n : G) * m) * (a : G)⁻¹ =
      ((a : G) * n * (a : G)⁻¹) * ((a : G) * m * (a : G)⁻¹)
    group
  · have h : Continuous (fun n : N => (a : G) * n * (a : G)⁻¹) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    exact h.subtype_mk _
  · have h : Continuous (fun n : N => (a : G)⁻¹ * n * (a : G)) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    exact h.subtype_mk _

@[simp]
theorem coe_oppositeSplitConj (H : P.splitPart) (n : N) :
    (P.oppositeSplitConj H n : G) = (P.splitPartExp H : G) * n * (P.splitPartExp H : G)⁻¹ :=
  rfl

section Haar

instance instLocallyCompactOppositeRadical : LocallyCompactSpace N :=
  P.oppositeRadicalEquiv.toHomeomorph.locallyCompactSpace_iff.mpr
    (P.oppositePair.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance)

private def conjugationOnContractUnits (Q : ParabolicPair R) (H : Q.splitPart) :
    Q.contractUnits ≃ₜ* Q.contractUnits :=
  HaarModulus.normalizerConj Q.contractUnits
    ⟨expUnit 𝔸 (H : 𝔸), Q.leviUnits_le_normalizer (Q.expUnit_splitPart_mem_leviUnits H.property)⟩

private def oppositeRadicalUnitsEquiv : N ≃ₜ* P.oppositePair.contractUnits := by
  let Q := P.oppositePair
  have hmem (g : G) : g ∈ N ↔ R.toUnits g ∈ Q.contractUnits :=
    (Iff.of_eq (congrArg (fun S : Subgroup G => g ∈ S) P.coverNbar_id)).trans
      Q.toUnits_mem_contractUnits_iff.symm
  let i (u : Q.contractUnits) : R.toUnits.range := ⟨u, Q.contractUnits_le_range u.property⟩
  have hi (u : Q.contractUnits) : R.rangeEquiv.symm (i u) ∈ N :=
    (hmem _).mpr ((R.toUnits_rangeEquiv_symm (i u)).symm ▸ u.property)
  refine
    { toFun := fun n => ⟨R.toUnits (n : G), (hmem n).mp n.property⟩
      invFun := fun u => ⟨R.rangeEquiv.symm (i u), hi u⟩
      left_inv := fun n => Subtype.ext (R.rangeEquiv.symm_apply_apply (n : G))
      right_inv := fun u => Subtype.ext (R.toUnits_rangeEquiv_symm (i u))
      map_mul' := fun n m => Subtype.ext (map_mul R.toUnits (n : G) (m : G))
      continuous_toFun := (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (R.rangeEquiv.symm.continuous.comp ?_).subtype_mk _ }
  exact continuous_subtype_val.subtype_mk _

private theorem coe_oppositeRadicalUnitsEquiv (n : N) :
    (P.oppositeRadicalUnitsEquiv n : 𝔸ˣ) = R.toUnits (n : G) := rfl

private theorem coe_conjugationOnContractUnits (Q : ParabolicPair R) (H : Q.splitPart)
    (u : Q.contractUnits) :
    (conjugationOnContractUnits Q H u : 𝔸ˣ) =
      expUnit 𝔸 (H : 𝔸) * (u : 𝔸ˣ) * (expUnit 𝔸 (H : 𝔸))⁻¹ := rfl

private theorem toUnits_splitPartExp (H : P.splitPart) :
    R.toUnits (P.splitPartExp H : G) = expUnit 𝔸 (H : 𝔸) :=
  R.toUnits_exp ⟨H, P.splitPart_le H.property⟩

private theorem oppositeRadicalEquiv_splitConj (H : P.splitPart) (n : N) :
    P.oppositeRadicalUnitsEquiv (P.oppositeSplitConj H n) =
      conjugationOnContractUnits P.oppositePair H (P.oppositeRadicalUnitsEquiv n) := by
  apply Subtype.ext
  calc
    _ = R.toUnits ((P.oppositeSplitConj H n : N) : G) := P.coe_oppositeRadicalUnitsEquiv _
    _ = R.toUnits ((P.splitPartExp H : G) * (n : G) * (P.splitPartExp H : G)⁻¹) :=
      congrArg R.toUnits (P.coe_oppositeSplitConj H n)
    _ = expUnit 𝔸 (H : 𝔸) * R.toUnits (n : G) * (expUnit 𝔸 (H : 𝔸))⁻¹ := by
      rw [map_mul, map_mul, map_inv, P.toUnits_splitPartExp]
    _ = _ := by
      rw [coe_conjugationOnContractUnits, P.coe_oppositeRadicalUnitsEquiv]

private local instance (Q : ParabolicPair R) : MeasurableSpace Q.contractUnits :=
  borel Q.contractUnits

private local instance (Q : ParabolicPair R) : BorelSpace Q.contractUnits := ⟨rfl⟩

private theorem haarChar_conjugationOnContractUnits (Q : ParabolicPair R) (H : Q.splitPart) :
    (mulEquivHaarChar (conjugationOnContractUnits Q H) : ℝ) = Real.exp (2 * Q.rho H) :=
  Q.restrictCharacter_contractUnits_expUnit H

/-- Conjugation by the split exponential scales opposite Haar measure by `exp (-2ρ(H))`. -/
theorem mulEquivHaarChar_oppositeSplitConj [MeasurableSpace N] [BorelSpace N] (H : P.splitPart) :
    (mulEquivHaarChar (P.oppositeSplitConj H) : ℝ) = Real.exp (-2 * P.rho H) := by
  have h := Geometric.haarChar_eq_of_conjugacy P.oppositeRadicalUnitsEquiv (P.oppositeSplitConj H)
    (conjugationOnContractUnits P.oppositePair H) (P.oppositeRadicalEquiv_splitConj H)
  calc
    _ = _ := congrArg NNReal.toReal h
    _ = Real.exp (2 * P.oppositePair.rho H) := haarChar_conjugationOnContractUnits P.oppositePair H
    _ = _ := by rw [P.rho_oppositePair, mul_neg, ← neg_mul]

/-- Haar substitution for conjugation by a split exponential on the opposite radical. -/
theorem integral_oppositeSplitConj [MeasurableSpace N] [BorelSpace N] (μ : Measure N)
    [μ.IsHaarMeasure] [μ.Regular] (H : P.splitPart) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : N → E) :
    (∫ n, f n ∂μ) = Real.exp (-2 * P.rho H) • ∫ n, f (P.oppositeSplitConj H n) ∂μ := by
  let D := P.oppositeSplitConj H
  let c := mulEquivHaarChar D
  let e := D.toHomeomorph.toMeasurableEquiv
  calc
    _ = ∫ n, f n ∂(c • μ.map D) :=
      congrArg (fun m : Measure N => ∫ n, f n ∂m) (mulEquivHaarChar_smul_map μ D).symm
    _ = (c : ℝ) • ∫ n, f n ∂(μ.map D) := by
      change (∫ n, f n ∂((c : ℝ≥0∞) • μ.map D)) = _
      rw [integral_smul_measure, ENNReal.coe_toReal]
    _ = _ := by
      rw [show (c : ℝ) = Real.exp (-2 * P.rho H) from P.mulEquivHaarChar_oppositeSplitConj H]
      exact congrArg (fun z : E => Real.exp (-2 * P.rho H) • z) (integral_map_equiv e f)

end Haar

/-- At each point of the opposite radical, conjugation along a positive ray tends to the identity. -/
theorem tendsto_oppositeSplitConj (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) (n : N) :
    Tendsto (fun t : ℝ => (P.oppositeSplitConj (t • H) n : G)) atTop (𝓝 1) := by
  classical
  let Q := P.oppositePair
  let n' : Q.nilradicalSubgroup := ⟨n, P.coverNbar_id ▸ n.property⟩
  obtain ⟨Y, hY⟩ := Q.nilradicalExpHomeomorph.surjective n'
  let b := Q.nilradicalRootBasis
  let _ : Fintype Q.positiveRoots := Q.positiveRoots_finite.fintype
  let c (t : ℝ) : Q.nilradical := ∑ i, (b.repr Y i * Real.exp (t * i.1.val H)) • b i
  have hc : Tendsto c atTop (𝓝 0) := by
    have hi (i : Σ α : Q.positiveRoots, Fin (Module.finrank ℝ (Q.positiveRootSpace α))) :
        Tendsto (fun t : ℝ => (b.repr Y i * Real.exp (t * i.1.val H)) • b i) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
        (P.opp_root_eval_neg i.1.property hH))
      simpa only [Function.comp_apply, id_eq, mul_zero, zero_smul] using
        (he.const_mul (b.repr Y i)).smul_const (b i)
    simpa only [c, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have he (t : ℝ) : (Q.nilradicalExpHomeomorph (c t) : G) =
      (P.oppositeSplitConj (t • H) n : G) := by
    apply R.toUnits_injective
    apply Units.ext
    rw [Q.toUnits_nilradicalExpHomeomorph, coe_oppositeSplitConj, map_mul, map_mul, map_inv]
    have hYn : R.toUnits (n : G) = expUnit 𝔸 (Y : 𝔸) :=
      congrArg (fun z : Q.nilradicalSubgroup => R.toUnits (z : G)) hY.symm |>.trans
        (Q.toUnits_nilradicalExpHomeomorph Y)
    rw [hYn]
    change (↑(expUnit 𝔸 (c t : 𝔸)) : 𝔸) =
      ↑(MulAut.conj (R.toUnits (P.splitPartExp (t • H) : G)) (expUnit 𝔸 (Y : 𝔸)))
    rw [← expUnit_unitConjugation]
    apply congrArg (fun x : 𝔸 => (expUnit 𝔸 x : 𝔸ˣ).val)
    rw [show (Y : 𝔸) = ∑ i, b.repr Y i • (b i : 𝔸) by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        (congrArg Subtype.val (b.sum_repr Y)).symm]
    simp only [c, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [unitConjugation_apply, ← R.ad_apply,
      P.ad_splitPartExp_of_mem_rootSpace (t • H) (Q.nilradicalRootBasis_mem i),
      smul_smul, map_smul, smul_eq_mul]
  have hlim := (continuous_subtype_val.comp Q.nilradicalExpHomeomorph.continuous).continuousAt.tendsto.comp hc
  change Tendsto (fun t => (Q.nilradicalExpHomeomorph (c t) : G)) atTop
    (𝓝 (Q.nilradicalExpHomeomorph 0 : G)) at hlim
  simpa only [Q.nilradicalExpHomeomorph_zero, Subgroup.coe_one, he] using hlim

end Langlands.RealReductive.ParabolicPair
