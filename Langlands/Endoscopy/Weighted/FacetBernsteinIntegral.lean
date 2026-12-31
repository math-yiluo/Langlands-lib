import Langlands.Endoscopy.Weighted.FacetBernsteinAction
import Langlands.Representation.Hecke.NormalizedIndicator
import Mathlib.Algebra.MonoidAlgebra.Defs

/-! # The coefficientwise Haar formula for the level action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open MeasureTheory MeasureTheory.Measure Shimura Shimura.LevelHecke Whittaker
open scoped Function

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  (K : CompactOpenLevel G)

/-- A double coset is the disjoint union of the cosets used in the level action.
The integral needs only left invariance of the Haar measure. -/
theorem normalized_integral (g : G) (f : G → ℝ)
    (hf : ∀ x, ∀ k ∈ K.subgroup, f (x * k) = f x) :
    ∑ q : HeckeCosets K K g, f ((q.out : G) * g) =
      (dg.real (K.subgroup : Set G))⁻¹ *
        ∫ z in DoubleCoset.doubleCoset g K.subgroup K.subgroup, f z ∂dg := by
  classical
  let r (q : HeckeCosets K K g) := (q.out : G) * g
  let s (q : HeckeCosets K K g) : Set G := (fun z => (r q)⁻¹ * z) ⁻¹' (K.subgroup : Set G)
  have hs (q) (z : G) : z ∈ s q ↔ cosetPoint K K g q = (z : G ⧸ K.subgroup) := by
    have e : cosetPoint K K g q = (r q : G ⧸ K.subgroup) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [e, QuotientGroup.eq]
    rfl
  have hset : DoubleCoset.doubleCoset g K.subgroup K.subgroup = ⋃ q, s q := by
    ext z
    rw [DoubleCoset.mem_doubleCoset, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, z', hz', rfl⟩
      refine ⟨(⟨k, hk⟩ : K.subgroup), (hs _ _).mpr (QuotientGroup.eq.mpr ?_)⟩
      change (k * g)⁻¹ * (k * g * z') ∈ K.subgroup
      rwa [inv_mul_cancel_left]
    · rintro ⟨q, hq⟩
      exact ⟨q.out, q.out.property, (r q)⁻¹ * z, hq, (mul_inv_cancel_left (r q) z).symm⟩
  have hd : Pairwise (Disjoint on s) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => hij (cosetPoint_injective K K g
      (((hs i z).mp hi).trans ((hs j z).mp hj).symm))
  have hm (q) : MeasurableSet (s q) :=
    (K.openSubgroup.isOpen.preimage (continuous_const.mul continuous_id)).measurableSet
  have hv (q) : dg (s q) = dg (K.subgroup : Set G) := measure_preimage_mul dg (r q)⁻¹ _
  have he (q) : Set.EqOn f (fun _ => f (r q)) (s q) := by
    intro z hz
    simpa using hf (r q) ((r q)⁻¹ * z) hz
  have hi (q) : IntegrableOn f (s q) dg := by
    refine IntegrableOn.congr_fun ?_ (he q).symm (hm q)
    exact integrableOn_const (by rw [hv]; exact K.isCompact.measure_ne_top)
  have hpos : 0 < dg.real (K.subgroup : Set G) :=
    Hecke.HeckeAlgebra.compactOpen_mass_pos dg K.openSubgroup K.isCompact
  rw [hset, integral_iUnion_fintype hm hd hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [setIntegral_congr_fun (hm q) (he q), setIntegral_const, smul_eq_mul,
    show dg.real (s q) = dg.real (K.subgroup : Set G) from congrArg ENNReal.toReal (hv q),
    inv_mul_cancel_left₀ hpos.ne']

theorem doubleCoset_coeff {M : Type*} [AddCommMonoid M]
    (g : G) (v : fixedVectors (rightTranslation (AddMonoidAlgebra ℝ M) G) K.subgroup)
    (x : G) (m : M) :
    (((doubleCoset K g : LevelHeckeAlgebra (AddMonoidAlgebra ℝ M) K.subgroup) • v).val x).coeff m =
      (dg.real (K.subgroup : Set G))⁻¹ *
        ∫ z in DoubleCoset.doubleCoset g K.subgroup K.subgroup, (v.val (x * z)).coeff m ∂dg := by
  rw [doubleCoset_smul, heckeOperator_apply_out, Finset.sum_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  exact normalized_integral dg K g (fun z => (v.val (x * z)).coeff m)
    (fun z k hk => by rw [← mul_assoc, fixed_right v _ k hk])

end Langlands.Endoscopy.Weighted.Facet.Bernstein
