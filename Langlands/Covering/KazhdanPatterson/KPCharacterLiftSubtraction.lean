import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPInducedLiftGeometry
import Langlands.Representation.Character.CompositionFactorCharacter

/-! # Subtraction in the metaplectic character identity -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- A short exact sequence with middle term `B` and end terms `A` and `C` in either order. -/
def IsShortExactInEitherOrder {G : Type} [Group G] [TopologicalSpace G]
    (A B C : SmoothRep.{0,0,0} ℂ G) : Prop :=
  (∃ (j : A.representation.IntertwiningMap B.representation)
     (q : B.representation.IntertwiningMap C.representation), SmoothRep.IsShortExact j q) ∨
  (∃ (j : C.representation.IntertwiningMap B.representation)
     (q : B.representation.IntertwiningMap A.representation), SmoothRep.IsShortExact j q)

section Character

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {A B C : SmoothRep.{0,0,0} ℂ G} {hA : A.IsAdmissible} {hB : B.IsAdmissible}

/-- If the middle term and one end of an admissible short exact sequence have local
character values, the other end has their difference as a local character value. -/
theorem hasCharacterValue_sub_of_exact (hc : C.IsAdmissible)
    (he : IsShortExactInEitherOrder A B C)
    {x : G} {a b : ℂ} (hb : HasCharacterValue B.representation hB x b)
    (ha : HasCharacterValue A.representation hA x a) : HasCharacterValue C.representation hc x (b - a) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro μ hμ
  have h : Character.distribution μ B.representation hB =
      Character.distribution μ A.representation hA + Character.distribution μ C.representation hc := by
    rcases he with ⟨j, q, h⟩ | ⟨j, q, h⟩
    · exact Character.distribution_eq_add_of_isShortExact μ A B C hA hB hc j q h
    · rw [add_comm]
      exact Character.distribution_eq_add_of_isShortExact μ C B A hc hB hA j q h
  obtain ⟨U, hU, hxU, hu⟩ := hb μ
  obtain ⟨V, hV, hxV, hv⟩ := ha μ
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun f hf => ?_⟩
  have h' := hu f (hf.trans Set.inter_subset_left)
  rw [h, LinearMap.add_apply, hv f (hf.trans Set.inter_subset_right)] at h'
  rw [sub_mul, ← h', add_sub_cancel_left]

end Character

/-- The admissibility and character identity clauses of `IsKPCharacterLift`, allowing
reducible middle terms of short exact sequences. -/
def HasKPCharacterLiftIdentity {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V)
    (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∃ (hπt : IsAdmissible πt) (hπ : IsAdmissible π),
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
      ∃ (a : ℂ) (b : GeneralLinear r F → ℂ),
        HasCharacterValue πt hπt (kpTwistedStarMap hn K H c x) a ∧
        (∀ t : GeneralLinear r F, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) ∧
        (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) *
            ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
              (kpWeylDiscriminantFactor t : ℂ) * b t *
                (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- With irreducibility on both sides and the prescribed coefficient action, the
identity is the lift relation. -/
theorem HasKPCharacterLiftIdentity.lift {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W} (h : HasKPCharacterLiftIdentity hn K H c D ε ρ π)
    (hi : ρ.IsIrreducible)
    (hg : ∀ a v, ρ (NormalizedTwoCocycle.Extension.inl _ a) v = (ε.val a : ℂ) • v)
    (hj : π.IsIrreducible) : IsKPCharacterLift hn K H c D ε ρ π := ⟨hi, hg, hj, h⟩

set_option maxHeartbeats 1400000 in
/-- Subtract one pair of end terms from the middle pair. The two short exact
sequences may put the subtracted terms at different ends. -/
theorem HasKPCharacterLiftIdentity.sub [NeZero n]
    {A B C : letI := D.topology; SmoothRep.{0,0,0} ℂ (K.pointwiseMul (determinantTwist H c)).Extension}
    {X Y Z : SmoothRep.{0,0,0} ℂ (GeneralLinear r F)} :
    letI := D.topology
    HasKPCharacterLiftIdentity hn K H c D ε B.representation Y.representation →
    HasKPCharacterLiftIdentity hn K H c D ε A.representation X.representation →
    C.IsAdmissible → Z.IsAdmissible → IsShortExactInEitherOrder A B C → IsShortExactInEitherOrder X Y Z →
    HasKPCharacterLiftIdentity hn K H c D ε C.representation Z.representation := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  rintro ⟨hB, hY, hBY⟩ ⟨hA, hX, hAX⟩ hC hZ he he'
  refine ⟨hC, hZ, fun x hr => ?_⟩
  obtain ⟨b, y, hb, hy, hby⟩ := hBY x hr
  obtain ⟨a, z, ha, hz, haz⟩ := hAX x hr
  refine ⟨b - a, fun t => y t - z t, hasCharacterValue_sub_of_exact hC he hb ha,
    fun t ht => hasCharacterValue_sub_of_exact hZ he' (hy t ht) (hz t ht), ?_⟩
  let : Finite {t : GeneralLinear r F // t ^ n = x ^ n} := (InducedLift.power_fibre hr).1
  let := Fintype.ofFinite {t : GeneralLinear r F // t ^ n = x ^ n}
  rw [mul_sub, hby, haz, ← mul_sub, InducedLift.root_sum, InducedLift.root_sum, InducedLift.root_sum]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]

end Langlands.KazhdanPatterson
