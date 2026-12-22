import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactTest
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinement
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # The integration quotient under compatible Levi refinements -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.LinearLieGroup Filter MeasureTheory QuotientIntegration
open scoped _root_.Topology
open private radical_decompose from Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinement

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {w : WeylLift P Q} {W : WeylLift (P.refinement A) (Q.refinement B)}

private theorem contract {n : G} (hn : n ∈ radical Q) :
    Tendsto (fun i : ℕ => MulAut.conj ((R.exp Q.regularLie) ^ i)⁻¹ n) atTop (𝓝 1) := by
  let := moduleNormedRing 𝔸
  rw [radical, Q.coverN_id] at hn
  have ha : R.toUnits (R.exp Q.regularLie) = Q.regularUnit := R.toUnits_exp _
  apply R.isEmbedding.tendsto_nhds_iff.mpr
  rw [map_one]
  have h :=
    (mem_contractionSubgroup.mp (Q.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
  convert h using 1
  funext i
  simp only [Function.comp_apply, MulAut.conj_apply]
  simp only [map_mul, map_inv, map_pow, ha]

private theorem strip {g : G} (hg : g ∈ radical (P.refinement A)) (Y : P.splitPart)
    (hl : Tendsto (fun i : ℕ => MulAut.conj (P.coverA (MonoidHom.id G) Y ^ i)⁻¹ g)
      atTop (𝓝 1)) : g ∈ radical P := by
  obtain ⟨y,n,hn,rfl⟩ := radical_decompose hg
  let m : P.zeroLeviSubgroup := y
  let a := P.coverA (MonoidHom.id G) Y
  have ha : a ∈ P.leviSubgroup := by
    rw [show a = (P.splitPartExp Y : G) by rw [ParabolicPair.coe_splitPartExp]; exact P.coverA_id Y]
    exact (P.splitPartExp Y).property
  have h : (m : G)⁻¹ * 1 ∈ P.nilradicalSubgroup := by
    apply P.isClosed_nilradicalSubgroup.mem_of_tendsto (hl.const_mul (m : G)⁻¹)
    filter_upwards with i
    change (m : G)⁻¹ * MulAut.conj (a ^ i)⁻¹ ((m : G) * n) ∈ P.nilradicalSubgroup
    have hc : Commute (m : G) (a ^ i)⁻¹ := ((P.commute_coverA_id m Y).pow_right i).inv_right
    rw [MulAut.conj_apply, ← mul_assoc _ (m : G) n, ← hc.eq, mul_assoc (m : G),
      mul_assoc (m : G), inv_mul_cancel_left]
    exact P.conj_mem_nilradicalSubgroup (P.leviSubgroup.inv_mem (P.leviSubgroup.pow_mem ha i)) hn
  rw [mul_one, Subgroup.inv_mem_iff] at h
  rw [radical, P.coverN_id]
  exact P.nilradicalSubgroup.mul_mem h hn

private theorem back_mem (w : WeylLift P Q) {n : G} (hn : n ∈ radical Q)
    (h : w.rep⁻¹ * n * w.rep ∈ radical (P.refinement A)) :
    w.rep⁻¹ * n * w.rep ∈ radical P := by
  let X : Q.splitPart := ⟨Q.regular, Q.regular_mem⟩
  let c := MulAut.conj w.rep⁻¹
  have he : P.coverA (MonoidHom.id G) (w.split X) = c (R.exp Q.regularLie) := by
    rw [w.conjA, ParabolicPair.coverA_id, MulAut.conj_apply, inv_inv]
    rfl
  apply strip h (w.split X)
  have hl := (show Continuous c from continuous_const.mul continuous_id |>.mul continuous_const).tendsto 1
  rw [map_one] at hl
  have hm : w.rep⁻¹ * n * w.rep = c n := by rw [MulAut.conj_apply, inv_inv]
  rw [he, hm]
  convert hl.comp (contract hn) using 1
  funext i
  simp only [Function.comp_apply, MulAut.conj_apply]
  simp only [map_mul, map_inv, map_pow]

private theorem outer_le (B : ParabolicPair Q.zeroLevi) :
    radical Q ≤ radical (Q.refinement B) := by
  rw [radical, radical, ParabolicPair.coverN_id, ParabolicPair.coverN_id]
  exact Q.nilradicalSubgroup_le_refinement B

private abbrev outerN (B : ParabolicPair Q.zeroLevi) :=
  Subgroup.inclusion (outer_le B)

private theorem back_iff (w : WeylLift P Q) (A : ParabolicPair P.zeroLevi)
    {n : G} (hn : n ∈ radical Q) :
    w.rep⁻¹ * n * w.rep ∈ radical (P.refinement A) ↔ w.rep⁻¹ * n * w.rep ∈ radical P :=
  ⟨w.back_mem hn, fun ht => outer_le A ht⟩

private theorem quotient_eq (w : WeylLift P Q) (n n' : radical Q) :
    Quotient.mk _ n = (Quotient.mk _ n' : w.domain) ↔
      w.rep⁻¹ * ((n' : G) * (n : G)⁻¹) * w.rep ∈ radical P := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply]
  change w.rep⁻¹ * ((n' : G) * (n : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P ↔ _
  rw [inv_inv]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem incl_val {H J : Subgroup G} (h : H ≤ J) (n : H) :
    (Subgroup.inclusion h n : G) = (n : G) := rfl

private theorem incl_rel {S T : ParabolicPair R} {V : WeylLift S T}
    (h : V.rep = w.rep) (le : radical Q ≤ radical T)
    (hb : ∀ {t : G}, t ∈ radical Q →
      (w.rep⁻¹ * t * w.rep ∈ radical S ↔ w.rep⁻¹ * t * w.rep ∈ radical P))
    (n n' : radical Q) :
    Quotient.mk _ (Subgroup.inclusion le n) = (Quotient.mk _ (Subgroup.inclusion le n') : V.domain) ↔
    Quotient.mk _ n = (Quotient.mk _ n' : w.domain) := by
  rw [quotient_eq V, quotient_eq w, incl_val, incl_val, h]
  exact hb ((radical Q).mul_mem n'.property ((radical Q).inv_mem n.property))

private theorem outer_rel (h : W.rep = w.rep) (n n' : radical Q) :
    Quotient.mk _ (outerN B n) = (Quotient.mk _ (outerN B n') : W.domain) ↔
    Quotient.mk _ n = (Quotient.mk _ n' : w.domain) :=
  incl_rel h (outer_le B) (fun hn => w.back_iff A hn) n n'

/-- Include the original target radical into the refined one on quotient classes. -/
def projection (h : W.rep = w.rep) : w.Projection W where
  rep := h
  push := Quotient.lift (fun n => Quotient.mk _ (outerN B n))
    (fun n n' e => (outer_rel h n n').mpr (Quotient.sound e))
  push_mk n := ⟨outerN B n, incl_val (outer_le B) n, rfl⟩

theorem projection_injective (h : W.rep = w.rep) : Function.Injective (projection h).push := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ n =>
    induction y using Quotient.inductionOn with
    | _ n' => exact (outer_rel h n n').mp

theorem projection_surjective (h : W.rep = w.rep)
    (hB : ∀ y : radical B, w.levi y ∈ radical A) : Function.Surjective (projection h).push := by
  intro x
  induction x using Quotient.inductionOn with
  | _ t =>
    obtain ⟨y,n,hn,e⟩ := radical_decompose t.property
    let r : radical Q := ⟨n, by rw [radical, Q.coverN_id]; exact hn⟩
    refine ⟨Quotient.mk _ r, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    change W.rep⁻¹ * ((t : G) * n⁻¹) * (W.rep⁻¹)⁻¹ ∈ radical (P.refinement A)
    rw [h, inv_inv, ← e, mul_inv_cancel_right, ← w.conjM]
    exact P.coe_mem_refinement_coverN_id A ⟨_, hB y⟩

theorem continuous_projection (h : W.rep = w.rep) : Continuous (projection h).push := by
  apply (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
  exact (leftQuotient_isOpenQuotientMap W.intersection).continuous.comp
    (show Continuous (outerN B) from continuous_subtype_val.subtype_mk _)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
