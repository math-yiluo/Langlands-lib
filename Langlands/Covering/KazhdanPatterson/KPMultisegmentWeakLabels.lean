import Langlands.Covering.KazhdanPatterson.KPSegmentRealRecenter
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder
import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentInvariance

/-! # Weak labels of genuine cuspidal segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

section Classes

variable (hn K H c D ε)

/-- Weak equivalence classes of irreducible genuine representations of the covers of
all the groups `GL_r(F)`, tagged by `r`. -/
def KPIndexedWeakClass :=
  Σ r : ℕ, letI := (D r).topology
    KPIrrTwistClass.{u, u, u, u} (inl (Cover r)) (projection (Cover r))
      (D r).continuous_projection (projection_inl (Cover r)) n hn ε

end Classes

/-- The rank-tagged weak class of an irreducible genuine representation. -/
def KPIndexedWeakClass.of {r : ℕ} (X : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε)
    (hX : letI := (D r).topology; X.obj.IsIrreducible) : KPIndexedWeakClass hn K H c D ε :=
  letI := (D r).topology
  ⟨r, Quotient.mk _ ⟨X, hX⟩⟩

/-- Two tagged weak classes agree exactly when the ranks agree and the transported
representations are weakly equivalent. -/
theorem KPIndexedWeakClass.of_eq_of_iff {r s : ℕ}
    (X : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε)
    (Y : KPGenuineSmoothRep.{u, u} (Cover s) (D s).topology ε)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hY : letI := (D s).topology; Y.obj.IsIrreducible) :
    KPIndexedWeakClass.of (hn := hn) X hX = KPIndexedWeakClass.of (hn := hn) Y hY ↔
      ∃ hr : r = s, letI := (D s).topology
        IsKPWeaklyEquivalent (inl (Cover s)) (projection (Cover s)) (D s).continuous_projection
          (projection_inl (Cover s)) n hn ε
          (Eq.ndrec (motive := fun t => KPGenuineSmoothRep.{u, u} (Cover t) (D t).topology ε)
            X hr) Y := by
  constructor
  · intro h
    have hr : r = s := congrArg Sigma.fst h
    subst s
    exact ⟨rfl, Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk r) (Quotient.sound h)

/-- The number of positions of a segment together with the tagged weak class of its
member at index `0`. -/
def KPCuspidalSegment.weakLabel (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    ℕ × KPIndexedWeakClass hn K H c D ε :=
  ⟨Δ.val.length, KPIndexedWeakClass.of (Δ.val.member 0) (Δ.val.member_isIrreducible 0 Δ.property.1.1)⟩

variable [NeZero n]

/-- Two presentations of the same cuspidal segment have the same label. -/
theorem KPCuspidalSegment.weakLabel_eq_of_support_eq
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ.val.support = Δ'.val.support) : Δ.weakLabel = Δ'.weakLabel := by
  have hr := KPSegment.rank_eq_of_support_subset h.le
  have hl : Δ.val.length = Δ'.val.length := by
    simpa only [KPCuspidalSegment.support_ncard] using congrArg Set.ncard h
  apply Prod.ext hl
  apply (KPIndexedWeakClass.of_eq_of_iff _ _ _ _).mpr
  refine ⟨hr, ?_⟩
  let : TopologicalSpace (Cover Δ'.val.rank).Extension := (D Δ'.val.rank).topology
  exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _
    (Δ.memberIsoOfSupportEq Δ' hr hl h ⟨0, Δ.val.length_pos⟩)

omit [NeZero n] in
/-- Uniqueness of the positive reducibility exponent makes the exponents of two segments
with weakly equivalent bases equal. -/
theorem KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank)
    (hw : Δ.IsBaseWeaklyEquivalent Δ' hr) : Δ.val.exponent = Δ'.val.exponent := by
  obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩ := Δ
  obtain ⟨⟨r', hr₀', π, t, b, l, hl⟩, hΔ'⟩ := Δ'
  change r = r' at hr
  subst r'
  exact hUnique hr₀' hΔ'.1.1 (hΔ.2.of_weakEquivalence hw) hΔ'.2

/-- Weak equivalence of segments is equality of their labels, when the reducibility
exponent of a segment is determined by the weak class of its base. -/
theorem KPCuspidalSegment.weakLabel_eq_iff
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.weakLabel = Δ'.weakLabel ↔ Δ.IsWeaklyEquivalent Δ' := by
  constructor
  · intro h
    have hl := congrArg Prod.fst h
    obtain ⟨hr, hm⟩ := (KPIndexedWeakClass.of_eq_of_iff _ _ _ _).mp (congrArg Prod.snd h)
    exact Δ.isWeaklyEquivalent_of_first_members Δ' hr hl hm
  · rintro ⟨δ, δ', hr, hs, hs', hstart, hl, hbase⟩
    rw [← weakLabel_eq_of_support_eq hs, ← weakLabel_eq_of_support_eq hs']
    apply Prod.ext hl
    apply (KPIndexedWeakClass.of_eq_of_iff _ _ _ _).mpr
    refine ⟨hr, ?_⟩
    have hExp' := hExp δ δ' hr hbase
    have aux (r s : ℕ) (h : r = s) (V : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε)
        (W : KPGenuineSmoothRep.{u, u} (Cover s) (D s).topology ε) (t : ℝ)
        (hVW : letI := (D s).topology
          IsKPWeaklyEquivalent (inl (Cover s)) (projection (Cover s)) (D s).continuous_projection
            (projection_inl (Cover s)) n hn ε
            (Eq.ndrec (motive := fun k => KPGenuineSmoothRep.{u, u} (Cover k) (D k).topology ε)
              V h) W) :
        letI := (D s).topology
        IsKPWeaklyEquivalent (inl (Cover s)) (projection (Cover s)) (D s).continuous_projection
          (projection_inl (Cover s)) n hn ε
          (Eq.ndrec (motive := fun k => KPGenuineSmoothRep.{u, u} (Cover k) (D k).topology ε)
            (letI := (D r).topology;
              (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
                (projection_inl (Cover r)) ε t).obj V) h)
          ((kpRealPowerTwist (inl (Cover s)) (projection (Cover s)) (D s).continuous_projection
            (projection_inl (Cover s)) ε t).obj W) := by
      subst s
      let : TopologicalSpace (Cover r).Extension := (D r).topology
      exact isKPWeaklyEquivalent_realPowerTwist _ _ _ _ _ _ _ t hVW
    simpa only [KPSegment.member, hExp', hstart] using aux _ _ hr δ.val.base δ'.val.base
      (δ'.val.exponent * ((δ'.val.start : ℝ) + (0 : ℕ))) hbase

/-- Weak equivalence of multisegments is equality of the multisets of segment labels,
when the reducibility exponent of a segment is determined by the weak class of its base. -/
theorem KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (m m' : KPMultisegment.{u, u} hn hA K H c D ε) :
    m.IsWeaklyEquivalent m' ↔
      m.map KPCuspidalSegment.weakLabel = m'.map KPCuspidalSegment.weakLabel := by
  rw [← Multiset.rel_eq, Multiset.rel_map, KPMultisegment.IsWeaklyEquivalent]
  exact ⟨fun h => h.mono (fun a _ b _ hab => (a.weakLabel_eq_iff hExp b).mpr hab),
    fun h => h.mono (fun a _ b _ hab => (a.weakLabel_eq_iff hExp b).mp hab)⟩

end Langlands.KazhdanPatterson
