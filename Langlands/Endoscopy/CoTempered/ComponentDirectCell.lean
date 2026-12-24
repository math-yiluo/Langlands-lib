import Langlands.Endoscopy.CoTempered.ComponentStableCell

/-! # Recognizing a fixed grade by its refined inducing coefficient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g i r u v

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {C : IndexTwo.TerminalData D ι} {s : Finset ι} {Q : Subgroup H}

/-- A presentation of a piece by direct induction with an operator on values. -/
def Presented (D : IndexTwo H) (R : Subgroup H) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ R V) (T : Module.End ℂ V) (F : Piece.{g,u} H) : Prop :=
  ∃ e : (smoothInduced R τ).Equiv F.obj.ρ,
    ∀ f x, eval R τ (e.symm (F.op (e f))) x = T (eval R τ f (D.conjugation x))

section Change
variable {R : Subgroup H} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {X : Type r} [AddCommGroup X] [Module ℂ X] {τ : Representation ℂ R V}
    {ξ : Representation ℂ R X} {T : Module.End ℂ V} {F : Piece.{g,u} H}

omit [LocallyCompactSpace H] in
theorem Presented.change (h : Presented D R τ T F) (A : Module.End ℂ X) (b : ξ.Equiv τ)
    (hb : ∀ x, b (A x) = T (b x)) : Presented D R ξ A F := by
  obtain ⟨e, he⟩ := h
  let l := smoothInducedEquiv R b
  refine ⟨l.trans e, fun f x => ?_⟩
  apply b.toLinearEquiv.injective
  change b (eval R ξ (l.symm (e.symm (F.op (e (l f))))) x) = b (A _)
  rw [← smoothInducedEquiv_eval, hb, ← smoothInducedEquiv_eval]
  change eval R τ (l (l.symm (e.symm (F.op (e (l f)))))) x = _
  rw [Representation.Equiv.apply_symm_apply]
  exact he (l f) x
end Change

section Induce
variable {J : Subgroup (C.M s)} [CompactSpace (LeftQuotient J)]
    {X : Type r} [AddCommGroup X] [Module ℂ X] (ξ : Representation ℂ J X)
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ J)
    (hc : Continuous (C.dec s).projection)

include hc in
private theorem induce (Y : Rep.{v} ℂ (C.P s)) (A : Module.End ℂ Y) (B : Module.End ℂ X)
    (E : Representation.Equiv ((Y.ρ.toCoinvariants (C.dec s).projection.ker).comp
      (Subgroup.inclusion (C.dec s).levi_le)) (compactInduced J ξ))
    (hE : ∀ y : Y, eval J ξ (E (Representation.Coinvariants.mk _ (A y))).val 1 =
      B (eval J ξ (E (Representation.Coinvariants.mk _ y)).val 1))
    (F : Piece.{g,u} H) (m : Presented D R
      (ξ.comp (splitStagesProjection hR (C.dec s).projection hJ)) B F) :
    Matches C s Y A F := by
  obtain ⟨e, he⟩ := m
  refine matches_of_direct C s Y ξ E hR hJ hc A B hE F e ?_
  intro f x
  have hh : C.action.θ.symm x = D.conjugation x := by
    apply C.action.θ.injective
    rw [C.action.θ.apply_symm_apply, C.conj, D.conjugation_conjugation]
  rw [hh]
  exact he f x
end Induce

namespace StableCell
variable [T2Space H] {w : H} (c : StableCell C s Q w)
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)

include hJ in
omit [T2Space H] in
private theorem mem_refinement (x : C.P s) : x.val ∈ R ↔ (C.dec s).projection x ∈ c.diagram.J :=
  (hJ x).trans (c.mem_J _).symm

/-- Pull the Haar-corrected coefficient back to the refined parabolic. -/
abbrev refined : Representation ℂ R (c.diagram.fibre (c.restricted σ)) :=
  (c.coefficient σ).comp (splitStagesProjection hR (C.dec s).projection (c.mem_refinement hJ))

/-- It suffices to recognize the two actions on the inducing quotient classes. -/
theorem presented_of_coefficient {V : Type v} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ R V} {T : Module.End ℂ V} {F : Piece.{g,u} H}
    (h : Presented D R τ T F) (b : (c.refined σ hR hJ).Equiv τ)
    (hb : ∀ v, b (c.classOf σ (B (σ.obj.ρ c.y v))) = T (b (c.classOf σ v))) :
    Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F := by
  refine h.change _ b ?_
  intro x
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective
    ((c.restricted σ).comp c.diagram.onIntersection) x
  exact hb v

local notation "Y" => Rep.of (compactInduced c.diagram.H (c.restricted σ))

set_option maxHeartbeats 1000000 in
theorem matches_of_presented [CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) w))]
    (hU : IsLimitOfCompactSubgroups (C.U s))
    (F : Piece.{g,u} H) (m : Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F)
    (T : Module.End ℂ (Y)) (hT : ∀ (k : Y) (b : C.P s),
      eval _ _ (T k).val b = B (σ.obj.ρ c.y (eval _ _ k.val (c.onP b)))) :
    Matches C s (Y) T F := by
  have eqJ : c.diagram.J = orbitStabilizer Q (C.M s) w := Subgroup.ext c.mem_J
  let : CompactSpace (LeftQuotient c.diagram.J) := by rw [eqJ]; infer_instance
  refine (c.comparison σ B hB hU).elim fun E hE => ?_
  exact induce (C := C) (s := s) (c.coefficient σ) hR (c.mem_refinement hJ) c.hc
    (Y) T (c.operator σ B hB) E (fun k => hE k (T k) (hT k)) F m

section Orbit
variable {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n) (j : Fin n)
    (a : StableCell C s Q (d.representative j))
    (ha : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (a.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (hm : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈
      orbitStabilizer Q (C.M s) (d.representative j))

set_option maxHeartbeats 1000000 in
/-- A direct presentation for the refined coefficient gives the fixed orbit
criterion of the support filtration. -/
theorem orbitMatch [CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) (d.representative j)))]
    (hU : IsLimitOfCompactSubgroups (C.U s)) (F : Piece.{g,u} H)
    (m : Presented D R (a.refined σ hR hm) (a.operator σ B ha) F) :
    OrbitMatch C s a.hs σ B d j F := by
  refine ⟨a.y, 1, by simpa only [Subgroup.coe_one, mul_one] using a.hy, fun T hT => ?_⟩
  refine a.matches_of_presented σ B ha hR hm hU F m T ?_
  intro k b
  have h := hT k b
  rw [one_mul] at h
  exact h
end Orbit
end StableCell
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
