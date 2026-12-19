import Langlands.Endoscopy.Weighted.ShiftTransport
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Representation.Hecke.TestFunction

/-! # Pullback by central elements in orbital coordinates -/

noncomputable section

open MeasureTheory
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalTranslation

universe u v w t s

variable {G : Type w} [Group G] {X : Type t} {P : TwistedSpace G X} {z : G}

private theorem conj_left (P : TwistedSpace G X) (hz : z ∈ Subgroup.center G) (g : G) (x : X) :
    P.conj g (P.left z x) = P.left z (P.conj g x) := by
  rw [TwistedSpace.conj, ← P.mul_left, Subgroup.mem_center_iff.mp hz, P.mul_left, P.commute]
  rfl

private theorem reverse_shift (P : TwistedSpace G X) (hz : z ∈ Subgroup.center G)
    (H : Subgroup G) (x y : X) (h : P.IsConjugate H (P.left z x) y) :
    P.IsConjugate H (P.left z⁻¹ y) x := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g⁻¹, H.inv_mem hg, ?_⟩
  rw [conj_left P hz, ← P.mul_left, inv_mul_cancel, P.one_left, ← P.conj_mul, mul_inv_cancel]
  simp only [TwistedSpace.conj, inv_one, P.one_left, P.right_one]

variable {I J : Type*} {p : I → X} {q : J → X} {H : Subgroup G}

/-- A transversal for conjugation by `H` on its image. Use the trivial
subgroup for a list of points, and the full group for rational orbits. -/
def Separates (P : TwistedSpace G X) (H : Subgroup G) (p : I → X) : Prop :=
  ∀ i j, P.IsConjugate H (p i) (p j) → i = j

/-- Coverage in both directions, allowing distinct sets of representatives. -/
def Covers (P : TwistedSpace G X) (H : Subgroup G) (z : G) (p : I → X) (q : J → X) : Prop :=
  (∀ i, ∃ j, P.IsConjugate H (P.left z (p i)) (q j)) ∧
  (∀ j, ∃ i, P.IsConjugate H (P.left z⁻¹ (q j)) (p i))

/-- Use the regular locus on both sides or two corresponding stable classes. -/
theorem Covers.of_loci {L L' : Set X}
    (hp : ∀ x, x ∈ L ↔ ∃ i, P.IsConjugate H x (p i))
    (hq : ∀ x, x ∈ L' ↔ ∃ j, P.IsConjugate H x (q j))
    (h : ∀ x, P.left z x ∈ L' ↔ x ∈ L) : Covers P H z p q := by
  have self (x : X) : P.IsConjugate H x x :=
    ⟨1, H.one_mem, by rw [TwistedSpace.conj, inv_one, P.one_left, P.right_one]⟩
  constructor
  · intro i
    exact (hq _).mp ((h _).mpr ((hp _).mpr ⟨i, self _⟩))
  · intro j
    apply (hp _).mp
    apply (h _).mp
    rw [← P.mul_left, mul_inv_cancel, P.one_left]
    exact (hq _).mpr ⟨j, self _⟩

private theorem unique_index (hp : Separates P H p) {i j : I} {x : X}
    (hi : P.IsConjugate H x (p i)) (hj : P.IsConjugate H x (p j)) : i = j := by
  obtain ⟨g, hg, he⟩ := hi
  obtain ⟨k, hk, he'⟩ := hj
  refine hp i j ⟨g⁻¹ * k, H.mul_mem (H.inv_mem hg) hk, ?_⟩
  rw [← he, ← P.conj_mul, mul_inv_cancel_left, he']

theorem Covers.reindex (h : Covers P H z p q) (hz : z ∈ Subgroup.center G)
    (hp : Separates P H p) (hq : Separates P H q) :
    ∃ e : I ≃ J, ∀ i, P.IsConjugate H (P.left z (p i)) (q (e i)) := by
  choose f hf using h.1
  choose g hg using h.2
  have hi : Function.LeftInverse g f :=
    fun i => unique_index hp (hg _) (reverse_shift P hz H _ _ (hf i))
  have hj : Function.RightInverse g f := by
    intro j
    have hh := reverse_shift P ((Subgroup.center G).inv_mem hz) H _ _ (hg j)
    rw [inv_inv] at hh
    exact unique_index hq (hf _) hh
  exact ⟨⟨f, g, hi, hj⟩, hf⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {dg : Measure G} {x y : X}

/-- Subgroup, Haar data and the scalar normalization at a rational representative. -/
structure Orbit (P : TwistedSpace G X) (dg : Measure G) (x : X) where
  group : Subgroup G
  le : group ≤ P.centralizer x
  measure : OrbitMeasure dg group
  scale : ℂ

namespace Orbit

variable (a : Orbit P dg x) (b : Orbit P dg y)

def value (ω : G →* ℂˣ) (f : X → ℂ) : ℂ :=
  a.scale * SimultaneousTransfer.orbital P x a.le a.measure ω f

/-- Conjugation transports the subgroup measure after central translation.
No relation on quotient measures or integrals is required here. -/
def Transport (z g : G) : Prop :=
  P.conj g (P.left z x) = y ∧ a.scale = b.scale ∧
    ∃ e : a.group ≃ₜ* b.group, (∀ k : a.group, (e k).val = g⁻¹ * k.val * g) ∧
      MeasurePreserving e a.measure.dh b.measure.dh

theorem value_left [LocallyCompactSpace G] [dg.IsHaarMeasure]
    (hz : z ∈ Subgroup.center G) {g : G} (h : a.Transport b z g)
    (ω : G →* ℂˣ) (f : X → ℂ) :
    a.value ω (f ∘ P.left z) = (ω g : ℂ) * b.value ω f := by
  obtain ⟨rfl, hs, e, he, hm⟩ := h
  have hl : a.group ≤ P.centralizer (P.left z x) := by
    intro k hk
    change P.conj k (P.left z x) = P.left z x
    rw [conj_left P hz, show P.conj k x = x from a.le hk]
  have heq : weightedOrbit P x a.le ω (f ∘ P.left z) =
      weightedOrbit P (P.left z x) hl ω f := by
    funext u
    induction u using Quotient.inductionOn with
    | h k =>
      by_cases hw : a.group ≤ ω.ker
      · simp only [weightedOrbit, dite_eq_left hw, QuotientIntegration.descend_mk,
          Function.comp_apply, conj_left P hz]
      · simp [weightedOrbit, hw]
  have ho := (orbitalCharacter P (P.left z x) g a.group b.group hl b.le dg
    a.measure b.measure e he hm ω f).1
  unfold value
  rw [ho, hs, mul_left_comm (ω g : ℂ), ← mul_assoc (ω g : ℂ), Units.mul_inv, one_mul]
  unfold SimultaneousTransfer.orbital
  rw [heq]

end Orbit

variable {A : Tests.{u,v}}

/-- A function realization of the raw tests. This allows support compact
modulo a center as well as ordinary Schwartz–Bruhat functions. -/
structure Chart (A : Tests.{u,v}) (X : Type t) where
  fn : A.Test →ₗ[ℂ] (X → ℂ)
  inj : Function.Injective fn

namespace Chart

variable (c : Chart A X)

def Preserved (P : TwistedSpace G X) (z : G) : Prop :=
  ∀ f, c.fn f ∘ P.left z ∈ LinearMap.range c.fn

def pull (h : c.Preserved P z) : A.Test →ₗ[ℂ] A.Test :=
  let r : A.Test →ₗ[ℂ] LinearMap.range c.fn := {
    toFun := fun f => ⟨c.fn f ∘ P.left z, h f⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  (LinearEquiv.ofInjective c.fn c.inj).symm.toLinearMap.comp r

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem fn_pull (h : c.Preserved P z) (f : A.Test) : c.fn (c.pull h f) = c.fn f ∘ P.left z :=
  congrArg Subtype.val ((LinearEquiv.ofInjective c.fn c.inj).apply_symm_apply ⟨_, h f⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem pull_mul {a b : G} (ha : c.Preserved P a) (hb : c.Preserved P b)
    (hab : c.Preserved P (a * b)) :
    c.pull hab = (c.pull hb).comp (c.pull ha) := by
  ext f
  apply c.inj
  rw [LinearMap.comp_apply, c.fn_pull, c.fn_pull, c.fn_pull]
  funext x
  simp only [Function.comp_apply, P.mul_left]

section Schwartz

variable [TopologicalSpace X] (e : A.Test ≃ₗ[ℂ] SchwartzBruhat X)

def schwartz : Chart A X where
  fn := (schwartzBruhatSubmodule X).subtype.comp e.toLinearMap
  inj := Subtype.val_injective.comp e.injective

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem schwartz_preserved (hP : P.IsTopological) (z : G) :
    (schwartz e).Preserved P z := by
  let l : X ≃ₜ X := {
    toFun := P.left z
    invFun := P.left z⁻¹
    left_inv := by intro x; rw [← P.mul_left, inv_mul_cancel, P.one_left]
    right_inv := by intro x; rw [← P.mul_left, mul_inv_cancel, P.one_left]
    continuous_toFun := hP.continuous_left.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hP.continuous_left.comp (continuous_const.prodMk continuous_id) }
  intro f
  refine ⟨e.symm (Hecke.TestFunction.pullback l (e f)), ?_⟩
  change (e (e.symm _)).val = _
  rw [e.apply_symm_apply]
  rfl

end Schwartz

end Chart

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- One weighted rational orbital integral per index, in a common Haar frame. -/
structure Rational (A : Tests.{u,v}) (P : TwistedSpace G X) (dg : Measure G)
    (ω : G →* ℂˣ) (p : A.Index → X) where
  chart : Chart A X
  orbit : ∀ i, Orbit P dg (p i)
  separates : Separates P ⊤ p
  converges : ∀ i f, Integrable (weightedOrbit P (p i) (orbit i).le ω (chart.fn f))
    (orbit i).measure.ν
  formula : ∀ i f, A.orbital i f = (orbit i).value ω (chart.fn f)

/-- A stable point index, with its finite set of rational orbit representatives. -/
structure Stable (A : Tests.{u,v}) (P : TwistedSpace G X) (dg : Measure G)
    (q : A.Index → X) where
  chart : Chart A X
  injective : Function.Injective q
  fiber : A.Index → Type s
  [finite : ∀ i, Fintype (fiber i)]
  rep : ∀ i, fiber i → X
  orbit : ∀ i k, Orbit P dg (rep i k)
  separates : ∀ i, Separates P ⊤ (rep i)
  converges : ∀ i k f, Integrable (weightedOrbit P (rep i k) (orbit i k).le 1 (chart.fn f))
    (orbit i k).measure.ν
  formula : ∀ i f, A.orbital i f = ∑ k, (orbit i k).value 1 (chart.fn f)

attribute [instance] Stable.finite

variable [LocallyCompactSpace G] [dg.IsHaarMeasure] {p q : A.Index → X} {ω : G →* ℂˣ}

/-- Construct the source translation, including the character of the
change of representative. -/
theorem Rational.translation (R : Rational A P dg ω p) (hz : z ∈ Subgroup.center G)
    (ht : R.chart.Preserved P z) (hc : Covers P ⊤ z p p)
    (hm : ∀ i j, P.IsConjugate ⊤ (P.left z (p i)) (p j) →
      ∃ g, (R.orbit i).Transport (R.orbit j) z g) :
    ∃ a : OrbitalTranslation A, a.test = R.chart.pull ht ∧
      ∀ i, ∃ g, p (a.index i) = P.conj g (P.left z (p i)) ∧ a.factor i = ω g := by
  obtain ⟨e, he⟩ := hc.reindex hz R.separates R.separates
  choose g hg using fun i => hm i (e i) (he i)
  refine ⟨⟨R.chart.pull ht, e, fun i => ω (g i), ?_⟩, rfl, fun i => ⟨g i, (hg i).1.symm, rfl⟩⟩
  intro i f
  rw [R.formula, R.formula, R.chart.fn_pull]
  exact Orbit.value_left _ _ hz (hg i) _ _

/-- Construct the stable translation by first permuting the points, then
matching the rational orbits in their respective fibers. -/
theorem Stable.translation (S : Stable A P dg q) (hz : z ∈ Subgroup.center G)
    (ht : S.chart.Preserved P z)
    (hpos : ∀ i, ∃ j, P.left z (q i) = q j) (hneg : ∀ i, ∃ j, P.left z⁻¹ (q i) = q j)
    (hc : ∀ i j, P.left z (q i) = q j → Covers P ⊤ z (S.rep i) (S.rep j))
    (hm : ∀ i j, P.left z (q i) = q j → ∀ k l,
      P.IsConjugate ⊤ (P.left z (S.rep i k)) (S.rep j l) →
      ∃ g, (S.orbit i k).Transport (S.orbit j l) z g) :
    ∃ b : OrbitalTranslation A, b.test = S.chart.pull ht ∧
      ∀ i, q (b.index i) = P.left z (q i) ∧ b.factor i = 1 := by
  choose a ha using hpos
  choose d hd using hneg
  let e : Equiv.Perm A.Index := {
    toFun := a
    invFun := d
    left_inv := fun i => S.injective (by rw [← hd, ← ha, ← P.mul_left, inv_mul_cancel, P.one_left])
    right_inv := fun i => S.injective (by rw [← ha, ← hd, ← P.mul_left, mul_inv_cancel, P.one_left]) }
  refine ⟨⟨S.chart.pull ht, e, fun _ => 1, ?_⟩, rfl, fun i => ⟨(ha i).symm, rfl⟩⟩
  intro i f
  rw [S.formula, S.formula, S.chart.fn_pull, Units.val_one, one_mul]
  obtain ⟨r, hr⟩ := (hc i (e i) (ha i)).reindex hz (S.separates _) (S.separates _)
  refine Fintype.sum_equiv r _ _ ?_
  intro k
  obtain ⟨g, hg⟩ := hm i (e i) (ha i) k (r k) (hr k)
  simpa using Orbit.value_left _ _ hz hg 1 (S.chart.fn f)

end Langlands.Endoscopy.Weighted.OrbitalTranslation
