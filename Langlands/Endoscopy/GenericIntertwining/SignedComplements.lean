import Langlands.Endoscopy.GenericIntertwining.ComplementIntegral
import Langlands.Endoscopy.GenericIntertwining.RootRadicals
import Langlands.Endoscopy.GenericIntertwining.SignedVolumes

/-! # Signed splittings from integrals over complementary root subgroups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory QuotientIntegration WeylProductCoordinates SignedPermutation ClassicalTable
open RootRadicals Induction

universe u v z

variable {G : Type u} [Group G] [TopologicalSpace G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} {m : ℕ}

namespace RootBoxes

/-- Haar coordinates on a complementary subgroup, with an ordered
factorization at the level used for computing volumes. -/
structure Complement (B : RootBoxes m) (I : Finset (Root m)) (a : Lift D E) (K : Subgroup G) where
  group : Subgroup E.N
  complement : ClosedComplement a.kernel group
  [measurable : MeasurableSpace group]
  [borel : BorelSpace group]
  measure : Measure group
  [haar : measure.IsHaarMeasure]
  param : (∀ i : I, B.space i) → group
  onto : Function.Surjective param
  preserves : MeasurePreserving param (Measure.pi (fun i : I => B.measure i)) measure
  box : (fun t => ((param t : E.N) : G)) ⁻¹' (K : Set G) =
    Set.pi Set.univ (fun i : I => B.box i)
  level : ∀ n : E.N, (n : G) ∈ K →
    ∃ k ∈ a.kernel, ∃ u : group, ((u : E.N) : G) ∈ K ∧ n = k * u

attribute [instance] Complement.measurable Complement.borel Complement.haar

namespace Complement

variable {B : RootBoxes m} {I : Finset (Root m)} {K : Subgroup G} (c : B.Complement I a K)

theorem mem_patch (u : c.group) :
    leftQuotientMap a.kernel (u : E.N) ∈ patch a K ↔ ((u : E.N) : G) ∈ K := by
  refine ⟨?_, fun hu => ⟨u, hu, rfl⟩⟩
  rintro ⟨n, hn, he⟩
  obtain ⟨k, hk, v, hv, hnv⟩ := c.level n hn
  have hvu : v = u := by
    apply c.complement.bijective.injective
    refine Eq.trans ?_ he
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change n * (v : E.N)⁻¹ ∈ a.kernel
    rwa [hnv, mul_inv_cancel_right]
  rwa [← hvu]

variable [NonarchimedeanGroup G]

theorem firstPatch_eq (L : OpenSubgroup G)
    (hK : K = L.toSubgroup.comap (MulAut.conj b.rep).toMonoidHom) (ha : c.group ≤ b.overlap) :
    firstPatch a b L = patch a K := by
  subst K
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    obtain ⟨k, hk, v, hv, hnv⟩ := c.level n hn
    have he : leftQuotientMap a.kernel (v : E.N) = leftQuotientMap a.kernel n := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change n * (v : E.N)⁻¹ ∈ a.kernel
      rwa [hnv, mul_inv_cancel_right]
    exact ⟨⟨v, ha v.property⟩, hv, he⟩

variable [MeasurableSpace a.domain] [BorelSpace a.domain]

/-- The quotient chart and its normalization follow from the subgroup data. -/
def chart {S : Set a.domain} (hS : S = patch a K) :
    B.Chart I a (a.quotientMeasure c.measure) S where
  rep t := c.param t
  covers := c.complement.bijective.surjective.comp c.onto
  preserves := by
    have h : Measurable (fun u : c.group => leftQuotientMap a.kernel (u : E.N)) :=
      ((leftQuotient_isOpenQuotientMap a.kernel).continuous.comp continuous_subtype_val).measurable
    exact (MeasurePreserving.mk h rfl).comp c.preserves
  preimage := by
    rw [hS, ← c.box]
    ext t
    exact c.mem_patch (c.param t)

end Complement
end RootBoxes

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Subgroup G} {χ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment χ V} {v σ : SignedPermutation m} {r : Root m}

/-- Calibration from root subgroup integrals. The three Haar measures are
fixed independently, with coordinates measured by the same root data. -/
theorem LiftProduct.Split.calibrated_of_complements (q : p.Split X)
    (move : MaximalMove v σ r) (hM : IsClosed (D.M : Set G))
    (hD : Jacquet.Localization.IsLimitOfCompactSubgroups D.N)
    (hE : Jacquet.Localization.IsLimitOfCompactSubgroups E.N)
    (hF : Jacquet.Localization.IsLimitOfCompactSubgroups F.N)
    (K : OpenSubgroup G) (B : RootBoxes.{z} m)
    (ca : B.Complement (inversions v) a (K.toSubgroup.comap (MulAut.conj b.rep).toMonoidHom))
    (cb : B.Complement {r} b K.toSubgroup) (cw : B.Complement (inversions σ) w K.toSubgroup)
    (R : RootRadicals (Root m) G)
    (d : R.Positions a b (inversions v) (inversions σ))
    (hs : Ordered (R.radical ∅) (block R.pos (inversions σ : Set (Root m))ᶜ)
      (block R.pos (inversions σ)))
    (hd : Disjoint (R.radical (inversions σ : Set (Root m))ᶜ) (R.radical (inversions σ)))
    (ha : ∀ u : ca.group, ((u : E.N) : G) ∈ block R.neg (inversions v))
    (hπ : IsSmooth X.π) (hl : a.RadicalIntegral X.π ca.measure q.first)
    (hr : b.RadicalIntegral (a.act X.π) cb.measure q.second)
    (hX : w.RadicalIntegral X.π cw.measure X.J) :
    q.Calibrated := by
  let : MeasurableSpace a.domain := borel _
  let : MeasurableSpace b.domain := borel _
  let : MeasurableSpace w.domain := borel _
  let : BorelSpace a.domain := ⟨rfl⟩
  let : BorelSpace b.domain := ⟨rfl⟩
  let : BorelSpace w.domain := ⟨rfl⟩
  have hsub : (inversions v : Set (Root m)) ⊆ inversions σ := by
    intro i hi
    rw [move.inversions_eq.1]
    exact Finset.mem_insert_of_mem hi
  have hover : ca.group ≤ b.overlap := by
    intro n hn
    change (n : G) ∈ F.N.comap (MulAut.conj b.rep).toMonoidHom
    rw [d.target]
    exact (le_sup_right : block R.neg (inversions σ) ≤ R.radical (inversions σ))
      (block_mono R.neg hsub (ha ⟨n, hn⟩))
  refine q.calibrated_of_boxes move hM hF (d.kernel_le hsub p hs hd) K B
    (ca.chart (ca.firstPatch_eq K rfl hover)) (cb.chart rfl) (cw.chart rfl)
    (fun t => hover (ca.param t).property)
    (Lift.quotientMeasure_invariant ca.complement hE _)
    (Lift.quotientMeasure_invariant cb.complement hF _)
    (Lift.quotientMeasure_invariant cw.complement hF _) ?_ ?_ ?_
  · exact ⟨hπ, (Lift.realizes_iff_radicalIntegral cw.complement hD _ _ _).mpr hX⟩
  · exact ⟨hπ, (Lift.realizes_iff_radicalIntegral ca.complement hD _ _ _).mpr hl⟩
  · exact ⟨isSmooth_comp _ a.levi.symm.continuous hπ,
      (Lift.realizes_iff_radicalIntegral cb.complement hE _ _ _).mpr hr⟩

end Langlands.Endoscopy.GenericIntertwining
