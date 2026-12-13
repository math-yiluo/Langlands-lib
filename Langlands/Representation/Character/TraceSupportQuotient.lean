import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Traces supported on one isomorphism class of constituents -/

noncomputable section

namespace Langlands.Character

open CategoryTheory MeasureTheory HarmonicAnalysis SmoothRep

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G)

/-- The irreducible constituents of `P` detected by `f` are all isomorphic to `X`. -/
def TraceSupportedOn (P X : SmoothRep.{0,u,v} ℂ G) : Prop :=
  ∀ (Y : SmoothRep.{0,u,v} ℂ G) (hy : Y.IsAdmissible), Y.IsIrreducible → IsSubquotient Y P →
    distribution μ Y.representation hy f ≠ 0 → Nonempty (Y ≅ X)

/-- If the trace on a finite-length representation vanishes and only one class is
visible, a quotient in that class also has trace zero. -/
theorem TraceSupportedOn.quotient {P X : SmoothRep.{0,u,v} ℂ G}
    (h : TraceSupportedOn μ f P X) (hp : P.IsAdmissible) (hl : P.HasFiniteLength)
    (hx : X.IsAdmissible) (q : P.representation.IntertwiningMap X.representation)
    (hq : Function.Surjective q) (hz : distribution μ P.representation hp f = 0) :
    distribution μ X.representation hx f = 0 := by
  classical
  let K := subrepresentation P q.ker
  let i := subtype P q.ker
  have hi : Function.Injective (hom i) := subtype_injective P q.ker
  have he : (hom i).toLinearMap.range = q.toLinearMap.ker := Submodule.range_subtype _
  have hcof := Langlands.Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal (G := G)
  have hk : K.IsAdmissible := ((isAdmissible_iff_of_shortExact hcof (hom i) q hi hq he
    P.isSmooth).mp hp).1
  have hkl : K.HasFiniteLength := hl.of_injective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom i)) hi
  obtain ⟨r, Y, hy, hirr, hsub, hsum⟩ := exists_irreducible_subquotients_distribution_sum K hk hkl
  rw [distribution_eq_add_of_isShortExact μ K P X hk hp hx (hom i) q ⟨hi, hq, he⟩,
    hsum μ, LinearMap.add_apply, LinearMap.sum_apply] at hz
  let t (j : Fin r) := distribution μ (Y j).representation (hy j) f
  let S := Finset.univ.filter (fun j => t j ≠ 0)
  have hsum' : ∑ j, t j = S.card • distribution μ X.representation hx f := by
    rw [← Finset.sum_const, ← Finset.sum_subset (Finset.subset_univ S)
      (f := t) (fun j hj hnj => by simpa [S] using hnj)]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨E, a, b, ha, hb⟩ := isSubquotient_iff_exists.mp (hsub j)
    obtain ⟨e⟩ := h (Y j) (hy j) (hirr j) (isSubquotient_iff_exists.mpr
      ⟨E, a ≫ i, b, hi.comp ha, hb⟩) (Finset.mem_filter.mp hj).2
    exact DFunLike.congr_fun (distribution_eq_of_equiv μ (hy j) hx (equivOfIso e)) f
  change (∑ j, t j) + distribution μ X.representation hx f = 0 at hz
  rw [hsum', ← succ_nsmul, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end Langlands.Character
