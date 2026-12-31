import Langlands.Stabilization.Geometric.Descent.SystemFactor
import Langlands.Stabilization.Geometric.Descent.ClassFactors

/-! # The sum over simultaneous classes with the factors of a coefficient system -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S)

/-- Choose zero at vanishing weight and a transported unipotent factor otherwise. -/
def LiftFactors (b : ↥(atLabel q e (B.K h)) → ℂ) : Prop :=
  ∀ c, (c.val.weight = 0 → b c = 0) ∧
    (c.val.weight ≠ 0 → ∃ L : ClassLift B h a c, L.Factor (b c))

variable {B h a} {c : ↥(atLabel q e (B.K h))} {b : ↥(atLabel q e (B.K h)) → ℂ}

/-- The contribution at a bounded lift, with the two stabilizers of its own pair. -/
def ClassLift.term (L : ClassLift B h a c) (x : ℂ) : ℂ :=
  x / ((Nat.card (L.pair.unitStabilizer S q.kernel (B.K h L.p.i)) : ℂ) *
    (Nat.card (L.pair.stabilizer S) : ℂ))

theorem ClassLift.term_eq (L : ClassLift B h a c) (x : ℂ) : L.term x = c.val.term x := by
  rw [SimultaneousClass.term, weight_eq_one_of_ne_zero L.weight_ne_zero, one_mul,
    ← L.represents]
  rfl

variable (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) (hadm : A.admissibleΓ e)
    (hc : (B.a h).Compatible (q := q) e (B.K h))

include hp hadm hc in
theorem ClassLift.term_unique (L : ClassLift B h a c) {a' : χ.OrbitalClass S}
    {M : ClassLift B h a' c} {v v' : ℂ} (hv : L.Factor v) (hv' : M.Factor v') :
    L.term v = M.term v' := by
  rw [L.term_eq, M.term_eq, L.unique hp hadm hc hv hv']

include hp hadm hc in
theorem LiftFactors.term_of_lift (hb : LiftFactors B h a b) {a' : χ.OrbitalClass S}
    {L : ClassLift B h a' c} {v : ℂ} (hv : L.Factor v) : c.val.term (b c) = L.term v := by
  obtain ⟨M, hm⟩ := (hb c).2 L.weight_ne_zero
  exact (M.term_eq _).symm.trans (M.term_unique hp hadm hc hm hv)

include hp hadm hc in
theorem SystemCover.existsUnique_factors (U : SystemCover B h a)
    (hs : A.semisimple e = A.semisimple (A.orbital a)) :
    ∃! b : ↥(atLabel q e (B.K h)) → ℂ, LiftFactors B h a b := by
  have ex (c : ↥(atLabel q e (B.K h))) : ∃ v : ℂ, (c.val.weight = 0 → v = 0) ∧
      (c.val.weight ≠ 0 → ∃ L : ClassLift B h a c, L.Factor v) := by
    by_cases hw : c.val.weight = 0
    · exact ⟨0, fun _ => rfl, fun hn => (hn hw).elim⟩
    obtain ⟨L⟩ := U.lift hs hw
    obtain ⟨_, _, _, _, v, hv, _⟩ := L.row hadm
    exact ⟨v, fun hz => (hw hz).elim, fun _ => ⟨L, hv⟩⟩
  choose b hb using ex
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  funext c
  by_cases hw : c.val.weight = 0
  · exact ((hb' c).1 hw).trans ((hb c).1 hw).symm
  obtain ⟨L, hl⟩ := (hb' c).2 hw
  obtain ⟨M, hm⟩ := (hb c).2 hw
  exact L.unique hp hadm hc hl hm

include hp hadm hc in
theorem LiftFactors.classFactors (hb : LiftFactors B h a b)
    (hz : ∀ y : InvariantRow A, y.label = e → y.rep.pair.Meets S (B.K h y.rep.i) →
      invariantWeight (G.component y.rep.i).reductive S (B.K h y.rep.i) y.rep.s = 0 →
      B.a h y.rep y.measure = 0) : (B.a h).ClassFactors b := by
  intro y he hm
  let c := ofRow (q := q) y he hm
  change B.a h y.rep y.measure * (y.ratio : ℂ) =
    c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * b c
  by_cases hw : c.val.weight = 0
  · rw [hz y he hm hw, hw, zero_mul, zero_mul, zero_mul]
  obtain ⟨L, hl⟩ := (hb c).2 hw
  exact L.factor_eq hp hadm hc hl y he hm rfl

theorem SystemCover.finite (U : SystemCover B h a)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hf : (project '' {c ∈ atLabel q e (B.K h) | c.weight ≠ 0}).Finite)
    (hz : {c ∈ atLabel q e (B.K h) | c.weight = 0}.Finite) :
    (atLabel q e (B.K h)).Finite := by
  have fibres (t) (ht : t ∈ project '' {c ∈ atLabel q e (B.K h) | c.weight ≠ 0}) :
      {c ∈ atLabel q e (B.K h) | c.project = t}.Finite := by
    obtain ⟨c, ⟨he, hw⟩, rfl⟩ := ht
    obtain ⟨L⟩ := U.lift (c := ⟨c, he⟩) hs hw
    exact L.finite_fibre
  apply (hz.union (hf.biUnion fibres)).subset
  intro c he
  by_cases hw : c.weight = 0
  · exact Or.inl ⟨he, hw⟩
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨c.project, ⟨c, ⟨he, hw⟩, rfl⟩, he, rfl⟩)

include hadm in
theorem SystemCover.measured (U : SystemCover B h a)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hz : ∀ c : ↥(atLabel q e (B.K h)), c.val.weight = 0 → ∃ y : InvariantRow A,
      y.label = e ∧ y.rep.pair.Meets S (B.K h y.rep.i) ∧ ofPair q S (B.K h) y.key = c.val) :
    Measured q e (B.K h) := by
  intro c
  by_cases hw : c.val.weight = 0
  · exact hz c hw
  obtain ⟨L⟩ := U.lift hs hw
  obtain ⟨y, he, hm, hy, _⟩ := L.row hadm
  exact ⟨y, he, hm, hy⟩

/-- A class sum with actual descendant factors and explicit conditions on the zero classes. -/
structure SystemClassSum (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S) (e : A.Γ) : Prop where
  finite_image : (project '' {c ∈ atLabel q e (B.K h) | c.weight ≠ 0}).Finite
  finite_zero : {c ∈ atLabel q e (B.K h) | c.weight = 0}.Finite
  measured_zero : ∀ c : ↥(atLabel q e (B.K h)), c.val.weight = 0 → ∃ y : InvariantRow A,
    y.label = e ∧ y.rep.pair.Meets S (B.K h y.rep.i) ∧ ofPair q S (B.K h) y.key = c.val
  vanishes : ∀ y : InvariantRow A, y.label = e → y.rep.pair.Meets S (B.K h y.rep.i) →
    invariantWeight (G.component y.rep.i).reductive S (B.K h y.rep.i) y.rep.s = 0 →
    B.a h y.rep y.measure = 0
  compatible : (B.a h).Compatible (q := q) e (B.K h)
  sum : ∃ b : ↥(atLabel q e (B.K h)) → ℂ, LiftFactors B h a b ∧
    C.aEll e = ∑ᶠ c : ↥(atLabel q e (B.K h)), c.val.term (b c)

include hp hadm in
theorem SystemCover.projection_iff (U : SystemCover B h a)
    (hs : A.semisimple e = A.semisimple (A.orbital a)) :
    (B.a h).Projection (q := q) C e (B.K h) ↔ SystemClassSum B h a e := by
  constructor
  · intro H
    have R := RawInvariant.projection_iff_classes.mp H
    have ha := H.compatible rationalComponentRatio
    obtain ⟨b, hb, _⟩ := U.existsUnique_factors hp hadm ha hs
    refine ⟨(R.finite.sep _).image _, R.finite.sep _, fun c _ => R.measured c,
      R.vanishes, ha, b, hb, ?_⟩
    exact ((hb.classFactors hp hadm ha R.vanishes).projection_iff R.finite R.measured).mp H
  · intro H
    obtain ⟨b, hb, hsum⟩ := H.sum
    have hf := U.finite hs H.finite_image H.finite_zero
    have hm := U.measured hadm hs H.measured_zero
    exact ((hb.classFactors hp hadm H.compatible H.vanishes).projection_iff hf hm).mpr hsum

include hp in
theorem systemData_iff_classSum : SystemData B h a ↔
    A.admissibleΓ (A.orbital a) ∧ SystemCover B h a ∧
    ∀ t ∈ A.Γell, A.semisimple t = A.semisimple (A.orbital a) → t ∉ A.Γunip →
      SystemClassSum B h a t := by
  have adm (ha : A.admissibleΓ (A.orbital a)) (t : A.Γ)
      (hs : A.semisimple t = A.semisimple (A.orbital a)) : A.admissibleΓ t := by
    rw [DistributionBasis.admissibleΓ, hs]
    exact ha
  constructor
  · intro H
    have U : SystemCover B h a := H.cover
    exact ⟨H.admissible, U, fun t ht hs hn =>
      (U.projection_iff hp (adm H.admissible t hs) hs).mp (H.projection t ht hs hn)⟩
  · rintro ⟨ha, U, H⟩
    exact ⟨ha, fun t ht hs hn => (U.projection_iff hp (adm ha t hs) hs).mpr (H t ht hs hn), U⟩

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
