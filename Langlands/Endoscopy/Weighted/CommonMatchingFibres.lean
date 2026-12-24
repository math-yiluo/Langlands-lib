import Langlands.Endoscopy.Weighted.CommonClassQuotient

/-! # Fibres of the matching map on surviving twists and ordinary Lie classes -/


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

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

/-- Pairs in the surviving part of the parameter set of §5.4. The second
coordinate is an ordinary conjugacy class on the smaller covering Levi. -/
abbrev Pairs := DiagramSurvivors Q.point.twist D₀.t ×
  D₀.shift.small.rationalClasses B₀.parameter.q.1

namespace Refined

variable {D₀} (J : D₀.Refined)

/-- Undo the numbering of the surviving twists and use the ordinary
quotient for the Lie coordinate. -/
def pairEquiv : (Σ _ : D₀.Twists, D₀.Classes) ≃ D₀.Pairs where
  toFun q := (D₀.z q.1, J.ordinaryEquiv q.2)
  invFun q := ⟨D₀.z.symm q.1, J.ordinaryEquiv.symm q.2⟩
  left_inv := by rintro ⟨i, q⟩; simp
  right_inv := by rintro ⟨i, q⟩; simp

include J in
theorem finite_pairs : Finite D₀.Pairs := by
  let _ : Finite D₀.Classes := D₀.family.finite
  exact Finite.of_equiv _ J.pairEquiv

/-- The exponential times the twisted torsion part, in the original
rational space. -/
def phi (q : D₀.Pairs) : P.R.X :=
  B₀.levi.point (descentPoint B B₀.parameter.E.exp Q.point.twist.base
    (D₀.t q.1.val) (D₀.vector q.1 (J.ordinaryEquiv.symm q.2)))

theorem phi_pairEquiv (q : Σ _ : D₀.Twists, D₀.Classes) :
    J.phi (J.pairEquiv q) = D₀.family.classes.ϕ q := by
  rw [D₀.family.point]
  unfold phi
  dsimp only [pairEquiv, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]

theorem phi_mem (q : D₀.Pairs) : J.phi q ∈ P.locus j := by
  obtain ⟨q, rfl⟩ := J.pairEquiv.surjective q
  rw [J.phi_pairEquiv]
  exact D₀.family.classes.locus q

/-- The lift and projection in a refinement do not change the ordinary
class label. Both projections invert the same central translation. -/
theorem ordinaryEquiv_eq (J' : D₀.Refined) : J.ordinaryEquiv = J'.ordinaryEquiv := by
  have hz : J.Z₀ = J'.Z₀ :=
    (diagramLeviShift D₀.shift.small J.u J.v J.w J.regular _ J.central
      ⟨J.Ybar, J.source⟩).2.1.unique J.transports J'.transports
  apply Equiv.ext
  intro q
  apply (D₀.shift.small.rationalClass_shift_iff J.transports
    (J.ordinaryPoint q) (J'.ordinaryPoint q)).mpr
  refine ⟨1, ?_⟩
  rw [one_smul, J.shift_ordinaryPoint, hz, J'.shift_ordinaryPoint]

theorem phi_eq (J' : D₀.Refined) : J.phi = J'.phi := by
  funext q
  unfold phi
  rw [J.ordinaryEquiv_eq J']

theorem same_twist {q q' : D₀.Pairs}
    (h : P.R.space.IsConjugate P.M (J.phi q) (J.phi q')) : q.1 = q'.1 := by
  obtain ⟨q, rfl⟩ := J.pairEquiv.surjective q
  obtain ⟨q', rfl⟩ := J.pairEquiv.surjective q'
  rw [J.phi_pairEquiv, J.phi_pairEquiv] at h
  exact congrArg D₀.z (D₀.family.classes.family.conj q q' h).1.symm

/-- The fibre over the rational conjugacy class of a twisted point. -/
abbrev matchingFibre (δ : P.R.X) :=
  {q : D₀.Pairs // P.R.space.IsConjugate P.M δ (J.phi q)}

open MatchingFibresCount

variable {δ : P.R.X} {k : P.Rep j}

/-- Recover the original class label from the conjugacy test at any
representative of the class. -/
def labelEquiv (hδ : P.R.space.IsConjugate P.M ((P.sums j).δ k) δ) :
    {q // D₀.family.classes.label q = k} ≃ J.matchingFibre δ := by
  apply Equiv.subtypeEquiv J.pairEquiv
  intro q
  rw [J.phi_pairEquiv]
  constructor
  · intro hq
    apply isConjugate_trans _ (isConjugate_symm _ hδ)
    rw [← hq]
    exact ⟨_, D₀.family.classes.mem q, D₀.family.classes.move q⟩
  · intro hq
    exact D₀.family.classes.label_eq (isConjugate_trans _ hδ hq)

/-- An empty fibre implies that the entire class misses the unit. -/
theorem misses_of_empty (hδ : P.R.space.IsConjugate P.M ((P.sums j).δ k) δ)
    (he : IsEmpty (J.matchingFibre δ)) :
    ∀ g, P.R.space.conj g δ ∉ P.R.coset := by
  have hmiss := D₀.family.classes.misses k
    (fun q hq => he.false (J.labelEquiv hδ ⟨q, hq⟩))
  obtain ⟨a, -, rfl⟩ := hδ
  intro g
  rw [← P.R.space.conj_mul]
  exact hmiss _

/-- The number of pairs over a represented class is the number of
surviving twists divided by its rational component index. -/
theorem multiplicity (hδ : P.R.space.IsConjugate P.M ((P.sums j).δ k) δ)
    (hne : Nonempty (J.matchingFibre δ)) :
    let h := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
    let m := ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k))
    Nat.card (J.matchingFibre δ) * m = h ∧ Nat.card (J.matchingFibre δ) = h / m := by
  obtain ⟨x⟩ := hne
  let q := (J.labelEquiv hδ).symm x
  rw [← Nat.card_congr (J.labelEquiv hδ)]
  exact D₀.family.count k ⟨q.val, q.property⟩

theorem multiplicity_of_unit (hδ : P.R.space.IsConjugate P.M ((P.sums j).δ k) δ)
    (hu : ∃ g, P.R.space.conj g δ ∈ P.R.coset) :
    Nat.card (J.matchingFibre δ) = Nat.card (DiagramSurvivors Q.point.twist D₀.t) /
      ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k)) := by
  obtain ⟨g, hg⟩ := hu
  exact (J.multiplicity hδ (not_isEmpty_iff.mp fun he => J.misses_of_empty hδ he g hg)).2

/-- The class of any matching point either has empty fibre and misses
the unit, or has the stated multiplicity. -/
theorem matching_cases (hδ : δ ∈ P.locus j) :
    ∃ k, P.R.space.IsConjugate P.M ((P.sums j).δ k) δ ∧
      ((IsEmpty (J.matchingFibre δ) ∧ ∀ g, P.R.space.conj g δ ∉ P.R.coset) ∨
        (Nonempty (J.matchingFibre δ) ∧
          Nat.card (J.matchingFibre δ) = Nat.card (DiagramSurvivors Q.point.twist D₀.t) /
            ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k)))) := by
  obtain ⟨k, hk⟩ := (P.sums j).reps.covers δ hδ
  refine ⟨k, hk, ?_⟩
  cases isEmpty_or_nonempty (J.matchingFibre δ) with
  | inl he => exact .inl ⟨he, J.misses_of_empty hk he⟩
  | inr hn => exact .inr ⟨hn, (J.multiplicity hk hn).2⟩

/-- The full stabilizer in the Levi and its intersection with the
neutral centralizer of the twisted torsion part. -/
def componentIndexAt (q : D₀.Pairs) : ℕ :=
  let Z := P.R.space.centralizer (J.phi q)
  (Z ⊓ (D₀.neutral (D₀.z.symm q.1)).range).relIndex (Z ⊓ P.M)

theorem componentIndexAt_eq (q : Σ _ : D₀.Twists, D₀.Classes) :
    J.componentIndexAt (J.pairEquiv q) = D₀.family.classes.index q := by
  unfold componentIndexAt
  rw [J.phi_pairEquiv, D₀.neutral_range]
  change (_ ⊓ D₀.family.classes.N (D₀.z.symm (D₀.z q.1))).relIndex _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The multiplicity immediately preceding (2) of §5.4. The stabilizers
are taken at the actual descended point and in its own twist. -/
theorem multiplicity_at (q : D₀.Pairs) :
    let h := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
    J.componentIndexAt q ≠ 0 ∧
    Nat.card (J.matchingFibre (J.phi q)) * J.componentIndexAt q = h ∧
    Nat.card (J.matchingFibre (J.phi q)) = h / J.componentIndexAt q := by
  obtain ⟨q, rfl⟩ := J.pairEquiv.surjective q
  rw [J.componentIndexAt_eq, J.phi_pairEquiv]
  refine ⟨D₀.family.classes.index_ne q, ?_⟩
  rw [D₀.family.classes.index_eq]
  have hq : P.R.space.IsConjugate P.M ((P.sums j).δ (D₀.family.classes.label q))
      (D₀.family.classes.ϕ q) :=
    ⟨_, D₀.family.classes.mem q, D₀.family.classes.move q⟩
  exact J.multiplicity hq ⟨J.labelEquiv hq ⟨q, rfl⟩⟩

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
