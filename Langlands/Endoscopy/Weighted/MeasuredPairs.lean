import Langlands.Endoscopy.Weighted.OrbitalBasis
import Langlands.Endoscopy.Weighted.EquisingularImage

/-! # Transport of measured orbital rows from a fixed semisimple fiber -/

noncomputable section
open Filter Topology Classical MulAction Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm
universe u v s t w x y
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p}

namespace OrbitalGerm.OrbitalSpace

/-- A realization of test translation on the point space, equivariant for
conjugation. The orbital integral may use a separate model for the group. -/
structure PointShift (O : OrbitalSpace A p) (a : OrbitalTranslation A) where
  point : O.X ≃ₜ O.X
  commute : ∀ (g : O.G) x, point (g • x) = g • point x
  pull : ∀ f, a.onTests (O.test f) = O.test (Hecke.TestFunction.pullback point f)

namespace PointShift
variable {a : OrbitalTranslation A} (D : O.PointShift a) {x : O.X} (L : OrbitMeasure O x)

/-- Left translation by a central element realizes the shift when the
raw tests are Schwartz–Bruhat functions with the corresponding pullback. -/
def central {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : TwistedSpace G O.X) (hP : P.IsTopological) (z : G) (hz : z ∈ Subgroup.center G)
    (action : ∀ g : O.G, ∃ m, ∀ x, g • x = P.conj m x)
    (e : A.Test ≃ₗ[ℂ] SchwartzBruhat O.X) (test : ∀ f, O.test (e f) = A.classOf f)
    (pullback : ∀ f, (e (a.test f)).val = (e f).val ∘ P.left z) : O.PointShift a where
  point := {
    toFun := P.left z
    invFun := P.left z⁻¹
    left_inv := by intro x; rw [← P.mul_left, inv_mul_cancel, P.one_left]
    right_inv := by intro x; rw [← P.mul_left, mul_inv_cancel, P.one_left]
    continuous_toFun := hP.continuous_left.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hP.continuous_left.comp (continuous_const.prodMk continuous_id) }
  commute := by
    intro g x
    obtain ⟨m, hm⟩ := action g
    change P.left z (g • x) = g • P.left z x
    rw [hm, hm, TwistedSpace.conj, TwistedSpace.conj, ← P.mul_left m⁻¹,
      Subgroup.mem_center_iff.mp hz m⁻¹, P.mul_left]
    simp only [P.commute]
  pull := by
    intro f
    obtain ⟨g, rfl⟩ := e.surjective f
    rw [test, show a.onTests (A.classOf g) = A.classOf (a.test g) from rfl, ← test]
    exact congrArg O.test (Subtype.ext (pullback g))

/-- Retain the quotient, measure and scalar under central translation. -/
def push : OrbitMeasure O (D.point x) where
  M := L.M
  e := L.e
  cont := L.cont
  Z := L.Z
  fixes := by intro z; rw [← D.commute, L.fixes]
  ν := L.ν
  positive := L.positive
  scale := L.scale
  nonzero := L.nonzero

theorem integrand (f : SchwartzBruhat O.X) :
    (D.push L).integrand f = L.integrand (Hecke.TestFunction.pullback D.point f) := by
  funext z
  change f ((L.e z.out)⁻¹ • D.point x) * _ = f (D.point ((L.e z.out)⁻¹ • x)) * _
  rw [D.commute]
  rfl

theorem represents {δ : Dist A} (h : L.Represents δ) :
    (D.push L).Represents (a.onDist δ) := by
  intro f
  change δ (a.onTests (O.test f)) = _
  rw [D.pull, h, OrbitMeasure.value, OrbitMeasure.value, D.integrand]
  rfl

theorem descends (h : L.Descends) : (D.push L).Descends := by
  obtain ⟨δ, hd, _⟩ := L.existsUnique_represents h
  intro f
  constructor
  · rw [D.integrand]; exact (h _).1
  · intro hf
    rw [← D.represents L hd, hf, map_zero]

/-- To cover the translated fiber it suffices that its preimage lies in
one fixed fiber. No comparison of normalizations at distinct points is needed. -/
theorem hasValues (B : O.PointMeasures) {c d : C} {U : Set (Dist A)}
    (back : ∀ x, O.π (D.point x) = d → O.π x = c)
    (h : ∀ k : O.RelevantOrbit, O.π (representative k).val = c → a.onDist (B.basicValue k) ∈ U) :
    O.HasValues d U := by
  intro z hz hω
  obtain ⟨x, rfl⟩ := D.point.surjective z
  have hx : ∀ g : O.G, g • x = x → O.ω g = 1 := by
    intro g hg
    apply hω
    rw [← D.commute, hg]
  let k : O.RelevantOrbit := ⟨_, ⟨x, hx⟩, rfl⟩
  have hk : x ∈ orbit O.G (representative k).val := Quotient.exact (representative_spec k).symm
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp hk
  have hc : O.π (representative k).val = c := by
    rw [← O.invariant g, hg]
    exact back x hz
  rw [← hg, D.commute]
  have hd := (D.push (B.measure (representative k))).descends_atTranslate g
    (D.descends _ (B.descends _))
  refine ⟨_, hd, fun δ hδ => ?_⟩
  have he := (OrbitMeasure.existsUnique_represents _ hd).unique hδ
    ((D.push _).represents_atTranslate g (D.represents _ (B.represents (representative k))))
  rw [he]
  exact h k hc

end PointShift

def fiberOrbits (O : OrbitalSpace A p) (c : C) : Set O.RelevantOrbit :=
  {k | O.π (representative k).val = c}

theorem finite_fiberOrbits (O : OrbitalSpace A p) (c : C) : (O.fiberOrbits c).Finite := by
  refine (O.finite c).of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  intro k hk
  exact ⟨(representative k).val, hk, representative_spec k⟩

/-- A separate neighborhood per original orbit suffices even for a
statement simultaneous in all relevant points of the moving fiber. -/
theorem eventually_hasValues {T : Type*} {l : Filter T} {a : T → OrbitalTranslation A}
    (D : ∀ r, O.PointShift (a r)) (B : O.PointMeasures) {c : C} {d : T → C}
    {U : T → Set (Dist A)}
    (back : ∀ᶠ r in l, ∀ x, O.π ((D r).point x) = d r → O.π x = c)
    (h : ∀ k ∈ O.fiberOrbits c, ∀ᶠ r in l, (a r).onDist (B.basicValue k) ∈ U r) :
    ∀ᶠ r in l, O.HasValues (d r) (U r) := by
  filter_upwards [back, (O.finite_fiberOrbits c).eventually_all.mpr h] with r hb hr
  exact (D r).hasValues B hb hr

end OrbitalGerm.OrbitalSpace

open GMFamily LogGerm Unramified Nonstandard OrbitalSpace
namespace InvariantCut.InductionRows
open Characters
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] {b : Basis I ℤ (lattice e σ M)}
  {hr : IsRootSet (relativeRoots e σ Set.univ)} {P : (h.rootCoordinates e b hr).Row A}
  [TopologicalSpace A.Index] {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} (N : InductionRows e b hr P p q)
  (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (B : O.PointMeasures)
  {F : Type t} [Field F] [TopologicalSpace F] {a : Torus F I → OrbitalTranslation A}
  (T : ∀ r, O.PointShift (a r)) (label : Torus F I → C → C) (c : C) (H : h.Interval)

/-- Point and face formulas along individual translated representatives.
The neighborhoods may depend on the original rational orbit as well as
on the Levi indices. -/
def MovingRows : Prop :=
  (∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
    ∀ x, O.π ((T r).point x) = label r c → O.π x = c) ∧
  ∀ k ∈ O.fiberOrbits c, ∃ η : Torus F I → ∀ R, Dist (P.target R),
    (∀ R, R ≤ H → ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∃ W : (N.term R).EquisingularPoint O (Q R) ((T r).point (representative k).val)
        ((a r).onDist (B.basicValue k)), W.Represents (η r R)) ∧
    ∀ R B', B' ≤ R → R ≤ H → ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      (η r R, η r B') ∈ orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')

variable {N Q B T label c H}

theorem MovingRows.pairs (d : N.MovingRows Q B T label c H) :
    ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B', B' ≤ R → R ≤ H →
        O.HasValues (label r c) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')} := by
  apply eventually_all.mpr
  intro R
  apply eventually_all.mpr
  intro B'
  by_cases hu : B' ≤ R ∧ R ≤ H
  · apply Eventually.mono _ (fun _ h _ _ => h)
    apply eventually_hasValues T B d.1
    intro k hk
    obtain ⟨η, he, hp⟩ := d.2 k hk
    filter_upwards [he R hu.2, he B' (hu.1.trans hu.2), hp R B' hu.1 hu.2]
      with r hr hb hp'
    obtain ⟨W, hw⟩ := hr
    obtain ⟨W', hw'⟩ := hb
    rw [N.agree, N.agree, W.induce_eq hw, W'.induce_eq hw']
    exact hp'
  · exact Eventually.of_forall fun _ h₁ h₂ => (hu ⟨h₁, h₂⟩).elim

theorem MovingRows.interval (d : N.MovingRows Q B T label c H) (L : h.Interval) :
    ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B', R ≤ H → (h.fixedSpaces e).d R L B' ≠ 0 →
        O.HasValues (label r c) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')} :=
  d.pairs.mono fun _ hr R B' hR hd =>
    hr R B' (((h.fixedSpaces e).d_ne_zero_iff R L B').mp hd).2.1 hR

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
