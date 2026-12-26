import Langlands.Endoscopy.Weighted.FullMatchingPairs
import Langlands.Endoscopy.Weighted.HyperspecialMatchingProof

/-! # Rational class labels before restriction to the unit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀}

local notation "ι₀" => twistRationalMap F D.G
local notation "T₀" => Q.point.twist

namespace CommonTwists.Full
open MatchingFibresCount
variable (V : D₀.Full)

/-- The unique label in the original sum of a full matching pair. -/
def label (q : V.All) : P.Rep j :=
  Classical.choose ((P.sums j).reps.covers _ (V.mem q))

theorem label_spec (q : V.All) : P.R.space.IsConjugate P.M ((P.sums j).δ (V.label q))
    (P.L.incl (V.point q)) := Classical.choose_spec ((P.sums j).reps.covers _ (V.mem q))

theorem label_surjective : Function.Surjective V.label := by
  intro k
  obtain ⟨q, h⟩ := ((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).2.2.1
    _ ((P.sums j).reps.mem k)
  refine ⟨q, (P.sums j).reps.separates _ _ (isConjugate_trans _ (V.label_spec q) ?_)⟩
  rw [V.incl_point]
  exact isConjugate_symm _ h

theorem label_eq_iff (p q : V.All) : V.label p = V.label q ↔
    P.L.P.IsConjugate ⊤ (V.point p) (V.point q) := by
  constructor
  · intro he
    have hp := V.label_spec p
    rw [he] at hp
    obtain ⟨a, ha, he'⟩ := isConjugate_trans _ (isConjugate_symm _ hp) (V.label_spec q)
    exact ⟨⟨a, ha⟩, Subgroup.mem_top _, P.L.injective (by rw [P.L.conj]; exact he')⟩
  · rintro ⟨a, -, ha⟩
    apply (P.sums j).reps.separates
    refine isConjugate_trans _ (V.label_spec p) (isConjugate_trans _ ?_
      (isConjugate_symm _ (V.label_spec q)))
    exact ⟨a.val, a.property, by rw [← P.L.conj, ha]⟩

theorem label_eq_iff_geometric (p q : V.All) : V.label p = V.label q ↔
    B.IsConjugate (ι₀).range (V.geometric p) (V.geometric q) := by
  have hi : Function.Injective C.coordinates.geometric := by
    intro y z hy
    apply P.L.injective
    rw [← B₀.realization.point y, ← B₀.realization.point z, hy]
  have he (u : rationalPoints D.G) : P.L.P.conj (M.f u) (V.point p) = V.point q ↔
      B.conj (ι₀ u) (V.geometric p) = V.geometric q := by
    rw [← hi.eq_iff, TwistedSpace.conj, C.coordinates.right, C.coordinates.left,
      map_inv, M.geometric, V.geometric_point, V.geometric_point]
    rfl
  rw [V.label_eq_iff]
  constructor
  · rintro ⟨a, -, ha⟩
    obtain ⟨u, rfl⟩ := M.f.surjective a
    exact ⟨ι₀ u, ⟨u, rfl⟩, (he u).mp ha⟩
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    exact ⟨M.f u, Subgroup.mem_top _, (he u).mpr hu⟩

/-- Before the support restriction the numerator is the component index
at this twist. Its finiteness follows by pullback from geometric points. -/
theorem label_count (p : V.All) :
    let y := D₀.t p.val.1
    let I := (rationalTwistSubgroup ι₀ (T₀).I y).map ι₀
    let N := (rationalTwistSubgroup ι₀ (T₀).N y).map ι₀
    let Z := B.centralizer (V.geometric p)
    N.relIndex I ≠ 0 ∧
      Nat.card {q // V.label q = V.label p} * (Z ⊓ N).relIndex (Z ⊓ (ι₀).range) = N.relIndex I := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.relIndex_map_map_of_injective _ _ (HyperspecialMatching.rational_map D.redG).1]
    unfold rationalTwistSubgroup
    apply Subgroup.relIndex_comap_ne_zero
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
    exact HyperspecialMatching.relIndex_ne_zero D.redG (T₀)
  · let e : {q // V.label q = V.label p} ≃
        {q // B.IsConjugate (ι₀).range (V.geometric p) (V.geometric q)} :=
      Equiv.subtypeEquiv (Equiv.refl V.All) (fun q => eq_comm.trans (V.label_eq_iff_geometric p q))
    rw [Nat.card_congr e]
    exact card_mul_relIndex
      ((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).1 p

theorem finite_all : Finite V.All := by
  have h : ∀ k, Finite {q // V.label q = k} := by
    intro k
    obtain ⟨p, rfl⟩ := V.label_surjective k
    apply Nat.finite_of_card_ne_zero
    intro h₀
    obtain ⟨h₁, h₂⟩ := V.label_count p
    rw [h₀, zero_mul] at h₂
    exact h₁ h₂.symm
  exact Finite.of_equiv (Σ k, {q // V.label q = k}) (Equiv.sigmaFiberEquiv V.label)

theorem finite_vectors (i : D₀.index) : (V.vectors i).Finite := by
  have := V.finite_all
  let f : V.vectors i → V.All := fun z => ⟨(i, z.val), z.property⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun q : V.All => q.val.2) h))

end CommonTwists.Full
end Langlands.Endoscopy.Weighted.Unramified
