import Langlands.Endoscopy.TwistedAubert.SupportCells
import Langlands.Representation.Aubert.CorrectedSupportOrbitQuotient
import Langlands.Representation.Aubert.CorrectedWholeTargetInterval
import Langlands.Representation.Aubert.LengthOrderedSupports

/-! # Induction along the Jacquet support filtration for cuspidal data -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Aubert.Support CuspidalSupport CategoryTheory
universe u v
variable {n : ℕ} {B C : BlockShape n}

/-- A singleton step with upper-closed support sets and an unsplit source. -/
structure WholeStep (B C : BlockShape n) where
  θ : Set (Equiv.Perm (Fin n))
  w : MinimalRepresentatives B C
  mem : w.val ∈ θ
  upper : ∀ v ∈ θ, ∀ z, inversionLength v < inversionLength z → z ∈ θ
  lower : ∀ v ∈ θ \ {w.val}, ∀ z, inversionLength v < inversionLength z → z ∈ θ \ {w.val}
  unsplit : whole w

namespace WholeStep

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (T : E.TopologicalData)

/-- The corresponding open supports for any target for which the representative
remains minimal. -/
def pair (s : WholeStep B C) (D : BlockShape n) (h : IsMinimalRepresentative B D s.w.val) :
    letI := T.topology
    OpenOrbitSupportPair (B.parabolic E.Carrier) (D.parabolic E.Carrier)
      (permutation n E.Carrier s.w.val) := by
  letI := T.topology
  exact correctedOpenOrbitSupportPair T B D s.θ s.w.val s.upper s.lower
    ((mem_weylSupport_iff_minimal_of_upper_singleton B D s.θ s.w.val s.mem s.upper s.lower).mpr h)

set_option maxHeartbeats 700000 in
/-- Splitting a source block contributes zero to the actual Jacquet support quotient. -/
theorem split_eq (hn : 0 < n) (θ : Set (Equiv.Perm (Fin n)))
    (w : MinimalRepresentatives B C)
    (hθ : ∀ v ∈ θ, ∀ z, inversionLength v < inversionLength z → z ∈ θ)
    (hl : ∀ v ∈ θ \ {w.val}, ∀ z, inversionLength v < inversionLength z → z ∈ θ \ {w.val})
    (hw : w.val ∈ weylSupport B C θ) (hs : ¬ whole w) :
    letI := T.topology
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier), IsLeviQuasicuspidal B A.representation →
    (correctedJacquetSupport T B C θ).obj A =
      (correctedJacquetSupport T B C (θ \ {w.val})).obj A := by
  let := T.topology
  intro A hA
  obtain ⟨S,hS⟩ := (padicStandardIntersectionsTheorem p E n hn B C w).1
  obtain ⟨R,hR⟩ := (padicStandardIntersectionsTheorem p E n hn B C w).2
  have hp : refinedParabolic E.Carrier B S ≠ ⊤ := by
    intro ht
    exact hs (whole_of_sourceLevi_top w (hS.2.1.trans
      (refinedLevi_eq_top_of_refinedParabolic_eq_top B _ ht)))
  have hz := geometricPieceFunctor_subsingleton_of_proper_source E T B C w.val S R
    hS.2.1 hR.2.1 A hA hp
  obtain ⟨e⟩ := padicParabolicOrbitJacquetComparison.{u,v} p E T n hn B C w S R hS hR
  let iso := (correctedJacquetOrbitIso.{u,v} T B C θ w.val hθ hl hw ≪≫ e).app A
  let L := correctedJacquetSupport.{u,v} T B C (θ \ {w.val})
  let U := correctedJacquetSupport.{u,v} T B C θ
  apply le_antisymm _ (correctedJacquetSupport_mono T B C Set.sdiff_subset A)
  intro x hx
  have hzero : (L.quotientProjection U A).hom ⟨x,hx⟩ = 0 :=
    (Representation.equivOfIso iso).toLinearEquiv.injective (hz.elim _ _)
  change (⟨x,hx⟩ : (U.obj A).toSubmodule) ∈ (L.lowerInUpper U A).toSubmodule
  exact (Submodule.Quotient.mk_eq_zero _).mp hzero

/-- To establish a property of the full Jacquet module from its zero subspace,
it suffices to propagate it across steps in which the source blocks stay whole. -/
theorem induction (B C : BlockShape n) (hn : 0 < n) :
    letI := T.topology
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier), IsLeviQuasicuspidal B A.representation →
    ∀ P : Subrepresentation ((jacquetInductionFunctor T B C).obj A).ρ → Prop, P ⊥ →
    (∀ s : WholeStep B C, P ((correctedJacquetSupport T B C (s.θ \ {s.w.val})).obj A) →
      P ((correctedJacquetSupport T B C s.θ).obj A)) → P ⊤ := by
  let := T.topology
  intro A hA P h0 hstep
  suffices h : ∀ i ≤ (lengthOrderedWeylList n).length,
      P ((correctedJacquetSupport T B C (lengthOrderedSupport n i)).obj A) by
    simpa only [lengthOrderedSupport_top, correctedJacquetSupport_univ] using h _ le_rfl
  intro i hi
  induction i with
  | zero => simpa only [lengthOrderedSupport_zero, correctedJacquetSupport_empty] using h0
  | succ i ih =>
    specialize ih (Nat.le_of_succ_le hi)
    rw [lengthOrderedSupport_step i hi] at ih
    let θ := lengthOrderedSupport n (i + 1)
    let w := lengthOrderedWeylEquiv n ⟨i,hi⟩
    have hu := lengthOrderedSupport_upper (n := n) (i + 1)
    have hl : ∀ v ∈ θ \ {w}, ∀ z, inversionLength v < inversionLength z → z ∈ θ \ {w} := by
      rw [show θ \ {w} = _ from (lengthOrderedSupport_step i hi).symm]
      exact lengthOrderedSupport_upper i
    change P ((correctedJacquetSupport T B C θ).obj A)
    by_cases hw : w ∈ weylSupport B C θ
    · let a : MinimalRepresentatives B C := ⟨w,
        (mem_weylSupport_iff_minimal_of_upper_singleton B C θ w
          (lengthOrderedWeylEquiv_mem_succ i hi) hu hl).mp hw⟩
      by_cases ha : whole a
      · exact hstep ⟨θ,a,lengthOrderedWeylEquiv_mem_succ i hi,hu,hl,ha⟩ ih
      · rw [split_eq T hn θ a hu hl hw ha A hA]
        exact ih
    · have he : weylSupport B C θ = weylSupport B C (θ \ {w}) := by
        by_contra hne
        exact hw ((twoSidedCore_diff_singleton_ne_iff (blockWeyl C) (blockWeyl B) θ w).mp hne)
      rw [correctedJacquetSupport_eq_of_core_eq T B C he]
      exact ih

end WholeStep
end Langlands.Endoscopy.TwistedAubert
