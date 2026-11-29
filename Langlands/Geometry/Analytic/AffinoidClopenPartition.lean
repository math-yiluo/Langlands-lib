import Langlands.Geometry.Analytic.AffinoidIdempotents
import Langlands.Geometry.Analytic.GeneralizedAffinoid.DomainBoundedMapGluing
import Mathlib.Topology.LocallyConstant.Basic

/-! # Full affinoid section algebras of clopen partitions -/

noncomputable section

open CategoryTheory Set

universe u v

namespace Langlands.Analytic.PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : PresentedAffinoidAlgebra K} {I : Type v}
  (q : LocallyConstant (BanachSpectrum A) I)

/-- The nonempty fibres of a locally constant function on the compact
affinoid spectrum have a finite enumeration. -/
def clopenFiberEnumeration : Σ n : ℕ, Fin n ≃ range q := by
  letI := q.range_finite.fintype
  exact ⟨Fintype.card (range q), (Fintype.equivFin (range q)).symm⟩

/-- The full rational domain of the fibre, including the empty fibre. -/
def clopenFiberChart (i : I) : RationalChart K A :=
  clopenRationalChart {x | q x = i} (q.isLocallyConstant.isClopen_fiber i)

theorem locus_clopenFiberChart (i : I) :
    (clopenFiberChart q i).locus = {x | q x = i} :=
  locus_clopenRationalChart _ _

/-- The finite cover by the rational charts of the nonempty fibres. -/
def clopenFiberCover : Domain.FiniteCover (Domain.whole K A) where
  size := (clopenFiberEnumeration q).1
  obj i := (clopenFiberChart q ((clopenFiberEnumeration q).2 i).val).toDomain
  map _ := Domain.inclusionOfSubset _ _ (subset_univ _)
  covers x _ := by
    let e := (clopenFiberEnumeration q).2
    refine ⟨e.symm ⟨q x, mem_range_self x⟩, ?_⟩
    change x ∈ (clopenFiberChart q (e (e.symm ⟨q x, mem_range_self x⟩)).val).locus
    rw [e.apply_symm_apply, locus_clopenFiberChart]
    rfl

local notation "c" => clopenFiberCover q

theorem clopenFiberCover_locus (i : Fin (c).size) :
    ((c).obj i).locus = {x | q x = ((clopenFiberEnumeration q).2 i).val} :=
  locus_clopenFiberChart q _

theorem clopenFiberCover_restriction (i : Fin (c).size) :
    ((c).map i).restriction = ((c).obj i).baseMap :=
  Domain.restriction_toWhole _

/-- Any family of full algebra sections on distinct clopen pieces is
compatible. An affinoid domain mapping to two different pieces is empty. -/
theorem clopenFiberCover_algebraCompatible
    (s : ∀ i : Fin (c).size, ((c).obj i).algebra) : (c).AlgebraCompatible s := by
  intro i j W f g
  by_cases hij : i = j
  · subst j
    have hfg : f = g := @Subsingleton.elim (Domain.Inclusion W ((c).obj i)) inferInstance f g
    exact congrArg (fun a : W ⟶ (c).obj i => a.restriction (s i)) hfg
  · have hW : W.locus = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have hi := f.subset hx
      have hj := g.subset hx
      rw [clopenFiberCover_locus] at hi hj
      exact hij ((clopenFiberEnumeration q).2.injective (Subtype.ext (hi.symm.trans hj)))
    let := W.subsingleton_algebra_of_locus_eq_empty hW
    exact Subsingleton.elim _ _

/-- Restriction is a bounded algebra equivalence to the finite product of
the full section algebras of the fibres. -/
def clopenFiberSectionsEquiv : BoundedAlgEquiv K A (∀ i : Fin (c).size, ((c).obj i).algebra) := by
  let r := AlgHom.pi fun i => ((c).map i).restriction.toAlgHom
  let e := AlgEquiv.ofBijective r
    ⟨fun a b h => (c).algebra_ext_of_restrict_eq (congrFun h),
      fun s => ⟨(c).algebraGlue s (clopenFiberCover_algebraCompatible q s),
        (c).algebraRestrict_glue _ _⟩⟩
  refine ⟨e, ?_, ?_⟩
  · choose M hMpos hM using fun i => ((c).map i).restriction.bounded
    let C := (∑ i, M i) + 1
    have hs : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => (hMpos i).le
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left hs)
    refine ⟨C, hC, fun a => (pi_norm_le_iff_of_nonneg
      (mul_nonneg hC.le (norm_nonneg a))).2 fun i => ?_⟩
    have hi : M i ≤ C := (Finset.single_le_sum (fun j _ => (hMpos j).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    exact (hM i a).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg a))
  · refine ⟨(c).algebraRestrictionBound, (c).algebraRestrictionBound_pos, fun s => ?_⟩
    have he : (c).algebraRestrict (e.symm s) = s := e.apply_symm_apply s
    change ‖e.symm s‖ ≤ (c).algebraRestrictionBound * ‖s‖
    simpa only [he] using (c).norm_le_algebraRestrictionBound (e.symm s)

@[simp]
theorem clopenFiberSectionsEquiv_apply (a : A) (i : Fin (c).size) :
    clopenFiberSectionsEquiv q a i = ((c).obj i).baseMap a :=
  congrArg (fun r : BoundedAlgHom K A ((c).obj i).algebra => r a)
    (clopenFiberCover_restriction q i)

end Langlands.Analytic.PresentedAffinoidAlgebra
