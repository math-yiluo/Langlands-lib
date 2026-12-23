import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCarrying
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction

/-! # Complementary subgroups and the product chart for a length-additive pair -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace Langlands.RealReductive.ParabolicPair

variable (P : ParabolicPair R) {n : G}

theorem tendsto_splitFlow_neg_regular_iff :
    Tendsto (P.splitFlow (-P.regularElement) n) atTop (𝓝 1) ↔ n ∈ P.nilradicalSubgroup := by
  refine ⟨fun h => ?_, P.tendsto_splitFlow_neg_regular⟩
  have hp (i : ℕ) : P.splitPartExp ((i : ℝ) • P.regularElement) = P.splitPartExp P.regularElement ^ i := by
    induction i with
    | zero => simp [P.splitPartExp_zero]
    | succ i ih =>
      rw [Nat.cast_succ, add_smul, one_smul, P.splitPartExp_add, ih, pow_succ]
  apply P.toUnits_mem_contractUnits_iff.mp
  refine mem_contractionSubgroup.mpr ⟨⟨n, rfl⟩, ?_⟩
  have he : R.toUnits (P.splitPartExp P.regularElement : G) = P.regularUnit := R.toUnits_exp _
  have h' := (R.isEmbedding.continuous.tendsto 1).comp (h.comp tendsto_natCast_atTop_atTop)
  rw [map_one] at h'
  convert h' using 1
  funext i
  simp only [Function.comp_apply, splitFlow, smul_neg, P.splitPartExp_neg, hp,
    Subgroup.coe_inv, Subgroup.coe_pow, map_mul, map_inv, map_pow, he]
  rw [← map_pow, ← map_inv, MulAut.conj_apply]

theorem tendsto_splitFlow_regular_iff :
    Tendsto (P.splitFlow P.regularElement n) atTop (𝓝 1) ↔ n ∈ P.coverNbar (MonoidHom.id G) := by
  rw [P.coverNbar_id]
  have he := P.oppositePair.tendsto_splitFlow_neg_regular_iff (n := n)
  change Tendsto (P.splitFlow (- -P.regularElement) n) atTop (𝓝 1) ↔ _ at he
  rwa [neg_neg] at he

theorem eq_one_of_radicals (ha : n ∈ P.nilradicalSubgroup) (hb : n ∈ P.coverNbar (MonoidHom.id G)) :
    n = 1 := by
  let := R.t2Space
  have ht := P.tendsto_splitFlow_mono (H' := 0) ha (P.tendsto_splitFlow_regular_iff.mpr hb)
    (fun _ hα h => (hα.2.not_gt h).elim)
  have hf : P.splitFlow 0 n = fun _ => n := by
    funext t
    simp [splitFlow, P.splitPartExp_zero]
  rw [hf] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open QuotientIntegration

variable {P Q S : ParabolicPair R} (w : WeylLift P Q)

/-- The subgroup of the target radical sent to the opposite source radical. -/
def complement : Subgroup (radical Q) :=
  (movedRadical (P.coverNbar (MonoidHom.id G)) w.rep).subgroupOf (radical Q)

theorem mem_complement (n : radical Q) :
    n ∈ w.complement ↔ w.rep⁻¹ * (n : G) * w.rep ∈ P.coverNbar (MonoidHom.id G) := by
  change w.rep⁻¹ * (n : G) * (w.rep⁻¹)⁻¹ ∈ P.coverNbar (MonoidHom.id G) ↔ _
  rw [inv_inv]

theorem disjoint_complement : Disjoint w.intersection w.complement := by
  apply Subgroup.disjoint_def.mpr
  intro n ha hb
  change w.rep⁻¹ * (n : G) * (w.rep⁻¹)⁻¹ ∈ radical P at ha
  rw [radical, P.coverN_id, inv_inv] at ha
  have he := P.eq_one_of_radicals ha ((w.mem_complement n).mp hb)
  have e := congrArg (fun g => w.rep * g * w.rep⁻¹) he
  simpa [← mul_assoc] using e

theorem complement_bijective (hw : w.HasOppositeRepresentatives) :
    Function.Bijective (fun n : w.complement => (Quotient.mk _ n.val : w.domain)) := by
  constructor
  · intro n m he
    have h : m.val * n.val⁻¹ ∈ w.intersection := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp w.disjoint_complement h
      (w.complement.mul_mem m.property (w.complement.inv_mem n.property)))).symm
  · intro z
    obtain ⟨u, hu, h⟩ := hw z
    have h' : u⁻¹ ∈ w.complement := (w.mem_complement _).mpr h
    exact ⟨⟨u, w.complement.inv_mem_iff.mp h'⟩, hu⟩

def complementEquiv (hw : w.HasOppositeRepresentatives) : w.complement ≃ w.domain :=
  Equiv.ofBijective _ (w.complement_bijective hw)

theorem tendsto_splitFlow_conj (H : Q.splitPart) {n : G}
    (hn : Tendsto (Q.splitFlow H n) atTop (𝓝 1)) :
    Tendsto (P.splitFlow (w.split H) (w.rep⁻¹ * n * w.rep)) atTop (𝓝 1) := by
  rw [show P.splitFlow (w.split H) (w.rep⁻¹ * n * w.rep) =
    fun t => w.rep⁻¹ * Q.splitFlow H n t * w.rep from funext (w.splitFlow_conj H n)]
  simpa only [mul_one, inv_mul_cancel] using (hn.const_mul w.rep⁻¹).mul_const w.rep

variable {a : WeylLift P Q} {b : WeylLift Q S}

/-- A complementary representative for the first integral moves into the
last radical under the second representative. -/
theorem NoCancellation.move (h : a.NoCancellation b) {n : radical Q} (hn : n ∈ a.complement) :
    b.rep * (n : G) * b.rep⁻¹ ∈ radical S := by
  have h₁ := P.tendsto_splitFlow_regular_iff.mpr ((a.mem_complement n).mp hn)
  have h₂ := a.inverseLift.tendsto_splitFlow_conj P.regularElement h₁
  simp only [inverseLift, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h₂
  have hn' : (n : G) ∈ Q.nilradicalSubgroup := Q.coverN_id.le n.property
  have h₃ : Tendsto (Q.splitFlow (b.split (-S.regularElement)) n) atTop (𝓝 1) := by
    apply Q.tendsto_splitFlow_mono hn' h₂
    intro α hα ha
    rw [map_neg, map_neg, neg_lt_zero]
    rcases (S.isRoot_apply_regularElement_ne_zero (b.inverseLift.isRoot_split hα.1)).lt_or_gt with hl|hg
    · exact ((h α ⟨hα, hl⟩).not_gt ha).elim
    · exact hg
  rw [radical, S.coverN_id, ← S.tendsto_splitFlow_neg_regular_iff]
  simpa only [inverseLift, inv_inv, LinearEquiv.symm_apply_apply] using
    b.inverseLift.tendsto_splitFlow_conj (b.split (-S.regularElement)) h₃

/-- A product chart using the unique representatives in both complements. -/
def NoCancellation.product (h : a.NoCancellation b) (ha : a.HasOppositeRepresentatives)
    (hb : b.HasOppositeRepresentatives) {c : WeylLift P S} (z : P.zeroLeviSubgroup)
    (hz : c.rep = b.rep * a.rep * (z : G)) : Product a b c where
  z := z
  rep := hz
  u x := ((a.complementEquiv ha).symm x).val
  v y := ((b.complementEquiv hb).symm y).val
  section_u := (a.complementEquiv ha).apply_symm_apply
  section_v := (b.complementEquiv hb).apply_symm_apply
  mem x y := (radical S).mul_mem (h.move ((a.complementEquiv ha).symm x).property)
    ((b.complementEquiv hb).symm y).val.property

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
