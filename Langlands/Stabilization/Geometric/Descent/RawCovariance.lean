import Langlands.Stabilization.Geometric.Descent.ActiveTransport
import Langlands.Stabilization.Geometric.Descent.PairWeight
import Langlands.Stabilization.Geometric.LeviRatioFactors

/-! # Measure and central character laws for the raw coefficient -/

noncomputable section

open Langlands.Global Langlands.GroupScheme MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S}

theorem InvariantRow.mass_eq_iff_of_same {y z : InvariantRow A}
    (h : SameRationalClass q S K y.key z.key) :
    y.mass K = z.mass K ↔ y.raw * (y.ratio : ℂ) = z.raw * (z.ratio : ℂ) := by
  have he : y.rep.pair.unitStabilizer S q.kernel (K y.rep.i) =
      z.rep.pair.unitStabilizer S q.kernel (K z.rep.i) :=
    h.unitStabilizer_eq rationalComponentRatio
  unfold mass
  rw [he, mul_assoc, mul_assoc, mul_right_inj'
    (inv_ne_zero (z.rep.pair.unitStabilizer_ne_zero rationalComponentRatio q S _))]

namespace RawInvariant

variable {x y : RationalOrbit χ S}
    {m : OrbitalLift.QuotientMeasure x.heightPoint}
    {n : OrbitalLift.QuotientMeasure y.heightPoint} {a b : ℂˣ}

/-- The raw coefficient scales inversely with the quotient measure. -/
def ScalesAt (f : RawInvariant χ S) (x : RationalOrbit χ S) : Prop :=
  ∀ m n : OrbitalLift.QuotientMeasure x.heightPoint,
    f x m * (orbitalScale m n : ℂ) = f x n

/-- It suffices to compare one transported pair of measures for each change
of representative. The central character compensates the inverse character
in the orbital integral. -/
def CovariantAt (f : RawInvariant χ S) (x : RationalOrbit χ S)
    (K : ∀ i, Levels (G.component i).G) : Prop :=
  f.ScalesAt x ∧ ∀ y : RationalOrbit χ S, y.pair.Meets S (K y.i) →
    SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨y.i, y.s, y.pair⟩ →
    ∃ (m : OrbitalLift.QuotientMeasure x.heightPoint)
      (n : OrbitalLift.QuotientMeasure y.heightPoint) (z : q.globalKernel.Points S),
      OrbitalLift.MovedBy m n z ∧ f y n = (χ.onPlaces S z : ℂ) * f x m

theorem ratio_scale {n' : OrbitalLift.QuotientMeasure x.heightPoint}
    (hm : x.HasOrbitalRatio A m a) (hn : x.HasOrbitalRatio A n' b) :
    (a : ℂ) = (orbitalScale m n' : ℂ) * (b : ℂ) := by
  have ht : ∃ t : T.space, A.invariant (A.orbital x.orbitalClass) t ≠ 0 := by
    by_contra! hz
    exact A.invariant_ne_zero _ (LinearMap.ext hz)
  obtain ⟨t, ht⟩ := ht
  have he : OrbitalLift.value m t = (orbitalScale m n' : ℂ) * OrbitalLift.value n' t := by
    rw [LocalDescendant.orbitalLift_value_eq, LocalDescendant.orbitalLift_value_eq,
      orbitalScale_spec m n', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [hm.value_eq, hn.value_eq, ← mul_assoc] at he
  exact mul_right_cancel₀ ht he

theorem ScalesAt.product (h : f.ScalesAt x) {n' : OrbitalLift.QuotientMeasure x.heightPoint}
    (hm : x.HasOrbitalRatio A m a) (hn : x.HasOrbitalRatio A n' b) :
    f x m * (a : ℂ) = f x n' * (b : ℂ) := by
  rw [ratio_scale hm hn, ← mul_assoc, h m n']

theorem AgreesOver.product (h : f.AgreesOver (q := q) e K)
    (he : A.semisimple (A.orbital x.orbitalClass) = A.semisimple e)
    (hx : x.pair.Meets S (K x.i)) (hy : y.pair.Meets S (K y.i))
    (hs : SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨y.i, y.s, y.pair⟩)
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    (hm : x.HasOrbitalRatio A m a) (hn : y.HasOrbitalRatio A n b) :
    f x m * (a : ℂ) = f y n * (b : ℂ) := by
  let Y : InvariantRow A := ⟨x, m, a, hm, f x m⟩
  let Z : InvariantRow A := ⟨y, n, b, hn, f y n⟩
  exact (InvariantRow.mass_eq_iff_of_same (y := Y) (z := Z) hs).mp
    (h Y Z he rfl rfl hx hy hs hw)

theorem AgreesOver.moved (h : f.AgreesOver (q := q) e K)
    (he : A.semisimple (A.orbital x.orbitalClass) = A.semisimple e)
    (hx : x.pair.Meets S (K x.i)) (hy : y.pair.Meets S (K y.i))
    (hs : SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨y.i, y.s, y.pair⟩)
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    (hm : x.HasOrbitalRatio A m a) {z : q.globalKernel.Points S}
    (hz : OrbitalLift.MovedBy m n z) : f y n = (χ.onPlaces S z : ℂ) * f x m := by
  have hn := hm.moved hz
  rw [hs.orbitalClass_eq (a := x) (b := y)] at hn
  have hp := h.product he hx hy hs hw hm hn
  rw [Units.val_mul, ← mul_assoc] at hp
  have ht := mul_right_cancel₀ a.ne_zero hp
  rw [ht, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem AgreesOver.covariantAt (h : f.AgreesOver (q := q) e K)
    (he : A.semisimple (A.orbital x.orbitalClass) = A.semisimple e)
    (hx : x.pair.Meets S (K x.i))
    (hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0)
    (hm : x.HasOrbitalRatio A m a) : f.CovariantAt (q := q) x K := by
  constructor
  · intro m' n'
    obtain ⟨a', ha'⟩ := RepresentativeRatios.rescale hm m'
    obtain ⟨b', hb'⟩ := RepresentativeRatios.rescale hm n'
    have hp := h.product he hx hx (.refl _) hw ha' hb'
    rw [ratio_scale ha' hb', ← mul_assoc] at hp
    exact mul_right_cancel₀ b'.ne_zero hp
  · intro y hy hs
    obtain ⟨z, n, hz⟩ := OrbitalLift.exists_movedBy (y := y.heightPoint) T m
      (hs.mem_orbit x.arch)
    exact ⟨m, n, z, hz, h.moved he hx hy hs hw hm hz⟩

theorem CovariantAt.product (h : f.CovariantAt (q := q) x K) (h' : f.ScalesAt y)
    (hy : y.pair.Meets S (K y.i))
    (hs : SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨y.i, y.s, y.pair⟩)
    (hm : x.HasOrbitalRatio A m a) (hn : y.HasOrbitalRatio A n b) :
    f x m * (a : ℂ) = f y n * (b : ℂ) := by
  obtain ⟨m', n', z, hz, hf⟩ := h.2 y hy hs
  obtain ⟨a', ha'⟩ := RepresentativeRatios.rescale hm m'
  have hb' := ha'.moved hz
  rw [hs.orbitalClass_eq (a := x) (b := y)] at hb'
  rw [h.1.product hm ha', h'.product hn hb', hf, Units.val_mul, mul_assoc, mul_left_comm,
    ← mul_assoc (χ.onPlaces S z : ℂ), ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Row agreement is equivalent to covariance restricted to the contributing
representatives which admit an orbital ratio. -/
theorem agreesOver_iff_covariantAt :
    f.AgreesOver (q := q) e K ↔ ∀ x : RationalOrbit χ S,
      A.semisimple (A.orbital x.orbitalClass) = A.semisimple e →
      x.pair.Meets S (K x.i) →
      invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0 →
      (∃ m a, x.HasOrbitalRatio A m a) → f.CovariantAt (q := q) x K := by
  constructor
  · rintro h x he hx hw ⟨m, a, ha⟩
    exact h.covariantAt he hx hw ha
  · intro h Y Z he hY hZ hy hz hs hw
    have he' : A.semisimple Z.label = A.semisimple e :=
      (congrArg A.semisimple hs.label_eq.symm).trans he
    have hw' : invariantWeight (G.component Z.rep.i).reductive S (K Z.rep.i) Z.rep.s ≠ 0 :=
      hs.weight_eq.symm.trans_ne hw
    have h₁ := h Y.rep he hy hw ⟨_, _, Y.realizes⟩
    have h₂ := h Z.rep he' hz hw' ⟨_, _, Z.realizes⟩
    rw [InvariantRow.mass_eq_iff_of_same hs, show Y.raw = _ from hY, show Z.raw = _ from hZ]
    exact h₁.product h₂.1 hz hs Y.realizes Z.realizes

end RawInvariant
end Langlands.Stabilization.Geometric.Descent
