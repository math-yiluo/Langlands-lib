import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentTwist
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalSupport
import Mathlib.Algebra.Order.Interval.Set.Monoid

/-! # Recentring a genuine cuspidal segment on any one of its members -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCuspidalSegment

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

omit [NeZero n] in
/-- The presentation of the segment of `Δ` with base the member of `Δ` at index `i` and
first index `-i`. Its members are those of `Δ`, see `recenter_support`. -/
def recenter (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    KPCuspidalSegment.{u, u} hn hA K H c D ε where
  val := { Δ.val with base := Δ.val.member i, start := -(i : ℤ) }
  property := by
    let r := Δ.val.rank
    let : TopologicalSpace (Cover r).Extension := (D r).topology
    let x := Δ.val.exponent * ((Δ.val.start : ℝ) + (i : ℝ))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (kpRealPowerTwist_isIrreducible_iff (inl (Cover r)) (projection (Cover r))
        (D r).continuous_projection (projection_inl (Cover r)) ε x Δ.val.base).mpr
        Δ.property.1.1
    · exact (isKPQuasicuspidal_realPowerTwist_iff (Cover r) (D r) hn x
        Δ.val.base.obj.representation).mpr Δ.property.1.2
    · exact Δ.property.2.realPowerTwist x

omit [NeZero n] in
theorem recenter_rank (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    (Δ.recenter i).val.rank = Δ.val.rank := rfl

omit [NeZero n] in
theorem recenter_start (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    (Δ.recenter i).val.start = -(i : ℤ) := rfl

omit [NeZero n] in
theorem recenter_length (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    (Δ.recenter i).val.length = Δ.val.length := rfl

omit [NeZero n] in
set_option maxHeartbeats 400000 in
/-- The integer coordinate `j` on the line of the recentred presentation is the
coordinate `j + a + i` on the line of `Δ`, where `a` is the first index of `Δ`. -/
theorem lineClass_recenter (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) (j : ℤ) :
    (Δ.recenter i).lineClass j = Δ.lineClass (j + (Δ.val.start + (i : ℤ))) := by
  let r := Δ.val.rank
  let : TopologicalSpace (Cover r).Extension := (D r).topology
  let Tw := kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
    (projection_inl (Cover r)) ε
  let s := Δ.val.exponent
  let x : ℝ := s * ((Δ.val.start : ℝ) + (i : ℝ))
  let y : ℝ := s * (((j + (Δ.val.start + (i : ℤ)) : ℤ) : ℝ))
  have h : s * (j : ℝ) + x = y := by
    simp only [x, y, Int.cast_add, Int.cast_natCast]
    ring
  let e : (Tw (s * (j : ℝ))).obj ((Tw x).obj Δ.val.base) ≅ (Tw y).obj Δ.val.base :=
    kpRealPowerTwistAddIso (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε (s * (j : ℝ)) x Δ.val.base ≪≫
      eqToIso (congrArg (fun t => (Tw t).obj Δ.val.base) h)
  change (⟨r, ((Tw (s * (j : ℝ))).obj ((Tw x).obj Δ.val.base)).obj.isoClass⟩ :
      Σ q : ℕ, letI := (D q).topology;
        SmoothRep.IsoClass.{0, u, u} ℂ ((K q).pointwiseMul (determinantTwist H c)).Extension) =
    ⟨r, ((Tw y).obj Δ.val.base).obj.isoClass⟩
  exact congrArg (Sigma.mk r) ((SmoothRep.isoClass_eq_iff _ _).mpr
    ⟨(genuineSmoothProperty (inl (Cover r)) ε).ι.mapIso e⟩)

/-- The support of a cuspidal segment with first index `a` and `k` positions is the
image of the integers `a ≤ j < a + k` on its line. -/
theorem support_eq_image_Ico (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.val.support =
      Δ.lineClass '' Set.Ico Δ.val.start (Δ.val.start + (Δ.val.length : ℤ)) := by
  have hV : (Δ.interval Δ.val.start Δ.val.length Δ.val.length_pos).val.support =
      Δ.val.support := by
    cases Δ
    rfl
  rw [← hV]
  exact Δ.interval_support_eq_image_Ico _ _ _

/-- Recentring does not change the support. -/
theorem recenter_support (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    (Δ.recenter i).val.support = Δ.val.support := by
  have hfun : (Δ.recenter i).lineClass =
      Δ.lineClass ∘ (fun j : ℤ => j + (Δ.val.start + (i : ℤ))) :=
    funext (lineClass_recenter Δ i)
  have hI : (fun j : ℤ => j + (Δ.val.start + (i : ℤ))) ''
      Set.Ico (Δ.recenter i).val.start
        ((Δ.recenter i).val.start + ((Δ.recenter i).val.length : ℤ)) =
      Set.Ico Δ.val.start (Δ.val.start + (Δ.val.length : ℤ)) := by
    change (fun j : ℤ => j + (Δ.val.start + (i : ℤ))) ''
      Set.Ico (-(i : ℤ)) (-(i : ℤ) + (Δ.val.length : ℤ)) = _
    rw [Set.image_add_const_Ico]
    congr 1 <;> ring
  rw [support_eq_image_Ico (Δ.recenter i), support_eq_image_Ico Δ, hfun, Set.image_comp]
  exact congrArg (Set.image Δ.lineClass) hI

/-- Two cuspidal segments of the same cuspidal rank and the same number of positions
are weakly equivalent once their members at index `0` are weakly equivalent. -/
theorem isWeaklyEquivalent_of_first_members
    (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hr : Δ.val.rank = Δ'.val.rank) (hl : Δ.val.length = Δ'.val.length)
    (h : letI := (D Δ'.val.rank).topology;
      IsKPWeaklyEquivalent (inl (Cover Δ'.val.rank)) (projection (Cover Δ'.val.rank))
        (D Δ'.val.rank).continuous_projection (projection_inl (Cover Δ'.val.rank)) n hn ε
        (Eq.ndrec (motive := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (Cover s)) ε) (Δ.val.member 0) hr)
        (Δ'.val.member 0)) :
    Δ.IsWeaklyEquivalent Δ' :=
  ⟨Δ.recenter 0, Δ'.recenter 0, hr, Δ.recenter_support 0, Δ'.recenter_support 0, rfl, hl, h⟩

end Langlands.KazhdanPatterson.KPCuspidalSegment
