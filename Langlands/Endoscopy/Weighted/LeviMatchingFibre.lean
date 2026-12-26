import Langlands.Endoscopy.Weighted.CommonGeometricIndex
import Langlands.Endoscopy.Weighted.HyperspecialMatchingProof

/-! # The matching map and its fibres inside the rational twisted Levi -/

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

local notation "ι₀" => twistRationalMap F D.G

namespace IntegralMatching

variable (B₀ : IntegralMatching C M j A r gamma u₀)

include M in
theorem geometric_mem (x : P.L.X) :
    C.coordinates.geometric x ∈ twistedCoset B (ι₀).range Q.point.twist.origin := by
  obtain ⟨a, rfl⟩ := (P.L.P.left_bijective M.origin).surjective x
  obtain ⟨g, rfl⟩ := M.f.surjective a
  change C.coordinates.geometric (P.L.P.left (M.f g) M.origin) ∈ _
  rw [C.coordinates.left, M.geometric, M.integral, ← Q.point.origin]
  exact ⟨_, ⟨g, rfl⟩, rfl⟩

include B₀ in
/-- Restrict the ambient locus equality along the original Levi inclusion.
The chart is faithful on the rational coset, which contains the entire
rational geometric class. -/
theorem mem_iff (x : P.L.X) :
    P.L.incl x ∈ P.locus j ↔ C.coordinates.geometric x ∈ O.diagramLocus gamma := by
  let _ := O.galois
  rw [B₀.realization.locus, B₀.parameter.locus]
  constructor
  · rintro ⟨z, hz, he⟩
    have hr : z ∈ twistedCoset B (ι₀).range Q.point.twist.origin := by
      let e := B.chart (B.left O.x O.δ)
      rw [Q.point.origin]
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [(HyperspecialMatching.rational_map D.redG).2]
      intro σ
      have hf : e (σ • e.symm z) = z := hz.1 σ
      exact e.injective (hf.trans (e.apply_symm_apply z).symm)
    have h := B₀.levi.faithful hr (geometric_mem (M := M) (Q := Q) x)
      (he.trans (B₀.realization.point x).symm)
    exact h ▸ hz
  · exact fun hx => ⟨_, hx, B₀.realization.point x⟩

include B₀ in
theorem centralizer (x : P.L.X) :
    P.L.P.centralizer x =
      ((B.centralizer (C.coordinates.geometric x)).comap ι₀).map M.f.toMonoidHom := by
  have hi : Function.Injective C.coordinates.geometric := by
    intro y z hy
    apply P.L.injective
    rw [← B₀.realization.point y, ← B₀.realization.point z, hy]
  ext a
  obtain ⟨g, rfl⟩ := M.f.surjective a
  rw [Subgroup.mem_map_equiv, M.f.symm_apply_apply, Subgroup.mem_comap]
  change P.L.P.conj (M.f g) x = x ↔ B.conj (ι₀ g) (C.coordinates.geometric x) =
    C.coordinates.geometric x
  rw [← hi.eq_iff, TwistedSpace.conj, C.coordinates.right, C.coordinates.left,
    map_inv, M.geometric]
  rfl

include B₀ in
/-- The same component index in the two rational Levi charts. -/
theorem levi_index {x : P.L.X} {k : P.Rep j}
    (hc : P.R.space.IsConjugate P.M ((P.sums j).δ k) (P.L.incl x))
    (hm : DiagramRowModel C M j) (ht : ∃ l, P.L.U.diagram l (P.L.q j.val) x) :
    (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x) =
      ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k)) := by
  obtain ⟨l, hl⟩ := ht
  obtain ⟨V, hV, he⟩ := hm.neutral x l hl
  rw [he, B₀.centralizer x, Subgroup.relIndex_map_map_of_injective _ _
    (show Function.Injective M.f.toMonoidHom from M.f.injective)]
  rw [← B₀.realization.point x] at hc
  exact (B₀.index_of_conjugate (geometric_mem (M := M) (Q := Q) x) hc).2 V hV

end IntegralMatching

namespace CommonTwists.Refined

variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀} (J : D₀.Refined)

/-- Rational factors in the original Levi, with the torsion coordinate
in the intersected unit subgroup. -/
def factors (q : D₀.Pairs) : IntegralTwistRow R B₀.levi B₀.parameter.E (D₀.t q.1.val)
    (D₀.vector q.1 (J.ordinaryEquiv.symm q.2)) :=
  Classical.choice (IntegralTwistRow.exists_of_row B₀.realization B₀.parameter.domain
    B₀.parameter.neutral (D₀.reps.mem _) (D₀.unit q.1)
    ((D₀.transport q.1).2.2.2.2.1 (Set.mem_range_self _)))

/-- The matching point in the rational twisted Levi itself. -/
def leviPhi (q : D₀.Pairs) : P.L.X :=
  P.L.P.left (M.f ((J.factors q).u * (J.factors q).k)) M.origin

theorem geometric_leviPhi (q : D₀.Pairs) :
    C.coordinates.geometric (J.leviPhi q) = descentPoint B B₀.parameter.E.exp
      Q.point.twist.base (D₀.t q.1.val) (D₀.vector q.1 (J.ordinaryEquiv.symm q.2)) := by
  rw [leviPhi, C.coordinates.left, M.geometric, M.integral, ← Q.point.origin,
    map_mul, B.mul_left, (J.factors q).base, (J.factors q).exp]
  rfl

theorem incl_leviPhi (q : D₀.Pairs) : P.L.incl (J.leviPhi q) = J.phi q := by
  rw [← B₀.realization.point, J.geometric_leviPhi]
  rfl

theorem joins (q : D₀.Pairs)
    (hγ : O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val))) :
    C.coordinates.geometric (J.leviPhi q) ∈ O.diagramLocus (C.target (P.L.q j.val)) := by
  rw [← hγ, ← B₀.mem_iff, J.incl_leviPhi]
  exact J.phi_mem q

theorem torsion_mem (q : D₀.Pairs) :
    P.L.incl (P.L.P.left (M.f (J.factors q).k) M.origin) ∈ P.R.coset := by
  rw [C.coordinates.incl, M.ambient]
  exact ⟨_, (M.intersection _).mp (J.factors q).level, rfl⟩

theorem leviPhi_eq (J' : D₀.Refined) : J.leviPhi = J'.leviPhi := by
  funext q
  apply P.L.injective
  rw [J.incl_leviPhi, J'.incl_leviPhi, J.phi_eq J']

/-- The original rational Levi conjugacy fibre. -/
abbrev leviFibre (x : P.L.X) :=
  {q : D₀.Pairs // P.L.P.IsConjugate ⊤ x (J.leviPhi q)}

def leviFibreEquiv (x : P.L.X) : J.leviFibre x ≃ J.matchingFibre (P.L.incl x) := by
  apply Equiv.subtypeEquiv (Equiv.refl D₀.Pairs)
  intro q
  change _ ↔ P.R.space.IsConjugate P.M (P.L.incl x) (J.phi q)
  rw [← J.incl_leviPhi]
  constructor
  · rintro ⟨a, -, ha⟩
    exact ⟨a.val, a.property, by rw [← P.L.conj, ha]⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, Subgroup.mem_top _, P.L.injective (by rw [P.L.conj]; exact he)⟩

/-- Count in the original rational twisted Levi for any point joined to
the original argument, allowing the integral representative to differ. -/
theorem levi_multiplicity (hm : DiagramRowModel C M j)
    (hγ : O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val)))
    {x : P.L.X} (hx : C.coordinates.geometric x ∈ O.diagramLocus (C.target (P.L.q j.val))) :
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let h := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
    m ≠ 0 ∧ P.L.incl x ∈ P.locus j ∧
      ((IsEmpty (J.leviFibre x) ∧ ∀ g, P.R.space.conj g (P.L.incl x) ∉ P.R.coset) ∨
        (Nonempty (J.leviFibre x) ∧ Nat.card (J.leviFibre x) * m = h ∧
          Nat.card (J.leviFibre x) = h / m)) := by
  have hmem : P.L.incl x ∈ P.locus j := by
    rw [B₀.mem_iff, hγ]
    exact hx
  obtain ⟨k, hk⟩ := (P.sums j).reps.covers _ hmem
  obtain ⟨S, hS⟩ := hx
  have hi := B₀.levi_index hk hm (hm.converse x S hS)
  rw [hi, Nat.card_congr (J.leviFibreEquiv x)]
  refine ⟨(P.sums j).finiteIndex k, hmem, ?_⟩
  cases isEmpty_or_nonempty (J.leviFibre x) with
  | inl he =>
    exact .inl ⟨he, J.misses_of_empty hk ⟨fun q => he.false ((J.leviFibreEquiv x).symm q)⟩⟩
  | inr hn => exact .inr ⟨hn, J.multiplicity hk (hn.map (J.leviFibreEquiv x))⟩

theorem levi_multiplicity_at (hm : DiagramRowModel C M j)
    (hγ : O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val))) (q : D₀.Pairs) :
    let x := J.leviPhi q
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let h := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
    m ≠ 0 ∧ Nat.card (J.leviFibre x) * m = h ∧ Nat.card (J.leviFibre x) = h / m := by
  obtain ⟨hne, -, h | h⟩ := J.levi_multiplicity hm hγ (J.joins q hγ)
  · exact (h.1.false ⟨q, 1, Subgroup.mem_top _, (P.L.P.centralizer _).one_mem⟩).elim
  · exact ⟨hne, h.2⟩

end CommonTwists.Refined
end Langlands.Endoscopy.Weighted.Unramified
