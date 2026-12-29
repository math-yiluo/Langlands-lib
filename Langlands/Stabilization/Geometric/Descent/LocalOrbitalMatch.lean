import Langlands.Stabilization.Geometric.Descent.LineSlice
import Langlands.Stabilization.Geometric.Descent.TestSpan

/-! # Local quotient measures and the common ordinary Jordan basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {R : J.GermTransport A D .ordinary} {a : χ.OrbitalClass S}

/-- Ordinary measure matching for a local lift and its product with the
semisimple point. No global representative is required. -/
structure LocalOrbitalMatch (R : J.GermTransport A D .ordinary) (a : χ.OrbitalClass S) where
  y : Z.domain S k
  b : ζ.OrbitalClass S
  unipotent : D.orbital b ∈ D.ΓunipAt k
  m : OrbitalLift.QuotientMeasure (J.point y)
  n : OrbitalLift.QuotientMeasure y
  c : ℂˣ
  r : ℂˣ
  z : ℂˣ
  ambient : A.OrbitalRatio a m c
  descendant : D.OrbitalRatio b n r
  matching : ∀ (f : T.space) (t : U.space),
    (∀ᶠ i in J.atOne, i.ambient.integral R.ambient .ordinary f *
      (i.descendant.ratio R.descendant : ℂ) =
      i.descendant.integral R.descendant .ordinary t * (i.ambient.ratio R.ambient : ℂ)) →
    OrbitalLift.value m f = (z : ℂ) * OrbitalLift.value n t

namespace LocalOrbitalMatch

variable (M : LocalOrbitalMatch R a)

def label : ↥(D.ΓunipAt k) := ⟨D.orbital M.b, M.unipotent⟩

def scale : ℂˣ := M.c / (M.z * M.r)

theorem scaled : (M.scale : ℂ) • A.invariant (A.orbital a) = R.ordinary M.label := by
  apply LinearMap.ext
  intro f
  obtain ⟨t, ht⟩ := R.exists_test f
  have he := M.matching f t ((J.germ_eq_iff_integral .ordinary R.ambient R.descendant f t).mp ht)
  rw [M.ambient.value_eq, M.descendant.value_eq, ← mul_assoc, ← Units.val_mul] at he
  have hb : R.ordinary M.label f = D.invariant (D.orbital M.b) t := R.transport_eval _ ht
  rw [hb, LinearMap.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ (M.z * M.r).ne_zero
  rw [← mul_assoc, ← Units.val_mul, scale, mul_div_cancel]
  exact he

theorem unique (N : LocalOrbitalMatch R a)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k)) :
    M.scale = N.scale ∧ d.invariantOrbit D M.label = d.invariantOrbit D N.label := by
  have he : M.scale = N.scale :=
    R.line_unique h (f := A.invariant (A.orbital a)) ⟨M.label, M.scaled.symm⟩ ⟨N.label, N.scaled.symm⟩
  refine ⟨he, (d.invariantOrbit_eq_iff h _ _).mpr ((R.ordinary_eq_iff h _ _).mp ?_)⟩
  rw [← M.scaled, ← N.scaled, he]

variable {p : χ.Part S} {c : χ.SS S} {s : A.Γ → ℂˣ}

theorem scale_eq (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    (I : R.NeutralInput s p c) (hp : (A.orbital a).1 = p) (hc : A.semisimple (A.orbital a) = c) :
    s (A.orbital a) = M.scale :=
  R.line_unique h (I.orbital a hp hc) ⟨M.label, M.scaled.symm⟩

theorem assembled (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    (I : R.NeutralInput s p c) (hp : (A.orbital a).1 = p) (hc : A.semisimple (A.orbital a) = c)
    (L : ∀ p c, (A.rescale s).Block p c) :
    let B := assemble L
    B.invariant (B.orbital a) = R.ordinary M.label ∧ B.OrbitalRatio a M.m (M.z * M.r) := by
  intro B
  have he : B.invariant (B.orbital a) = R.ordinary M.label := by
    rw [assemble_orbital L]
    change (A.rescale s).invariant (A.orbital a) = _
    rw [A.rescale_invariant, M.scale_eq h I hp hc]
    exact M.scaled
  refine ⟨he, M.ambient.represents, M.ambient.integrable, fun f => ?_⟩
  rw [M.ambient.value_eq, he, ← M.scaled, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    ← Units.val_mul, scale, mul_div_cancel]

end LocalOrbitalMatch

namespace LineSlice

variable (X Y : LineSlice A)

/-- Equality of individual evaluations over common ambient tests. -/
def MatchesTests : Prop :=
  ∀ b : ↥(X.D.ΓunipAt X.k), ∃ b' : ↥(Y.D.ΓunipAt Y.k),
    ∀ (f : T.space) (t : X.U.space) (u : Y.U.space),
      X.J.ambientGerm A .ordinary f = X.J.descendantGerm X.D .ordinary t →
      Y.J.ambientGerm A .ordinary f = Y.J.descendantGerm Y.D .ordinary u →
      X.D.invariant b.val t = Y.D.invariant b'.val u

theorem MatchesTests.subset (h : X.MatchesTests Y) : Set.range X.R.ordinary ⊆ Set.range Y.R.ordinary := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨b', hh⟩ := h b
  refine ⟨b', LinearMap.ext fun f => ?_⟩
  obtain ⟨t, ht⟩ := X.R.exists_test f
  obtain ⟨u, hu⟩ := Y.R.exists_test f
  unfold JordanSlice.GermTransport.ordinary
  rw [X.R.transport_eval _ ht, Y.R.transport_eval _ hu]
  exact (hh f t u ht hu).symm

/-- One measured match for each local orbital label in the block.
At regular points the two integral ratios must already agree up to the
measure comparison. -/
def Measures : Prop :=
  ∀ a, (A.orbital a).1 = X.part → A.semisimple (A.orbital a) = X.cls →
    ∃ M : LocalOrbitalMatch X.R a, ∀ δ : χ.RegularStableClass S, a ∈ δ.orbits → M.c = M.z * M.r

theorem lines_of_measures (ht : X.J.TestSpan A X.D X.part X.cls) (hm : X.Measures) :
    X.R.OrbitalLines X.part X.cls := by
  refine ⟨X.R.testSpan_iff.mp ht, fun a hp hc => ?_⟩
  obtain ⟨M, hr⟩ := hm a hp hc
  exact ⟨M.scale, fun δ ha => div_eq_one.mpr (hr δ ha), M.label, M.scaled.symm⟩

variable {W : Set (LineSlice A)}

theorem of_measures
    (ht : ∀ X ∈ W, ∀ Y ∈ W, X.part = Y.part → X.cls = Y.cls → X.MatchesTests Y)
    (hm : ∀ X ∈ W, ∃ Y ∈ W, X.part = Y.part ∧ X.cls = Y.cls ∧
      Y.J.TestSpan A Y.D Y.part Y.cls ∧ Y.Measures) :
    ∃! s, Realizes W s := by
  apply compatible_iff.mp
  refine ⟨fun X hx Y hy hp hc => Set.Subset.antisymm
    (MatchesTests.subset X Y (ht X hx Y hy hp hc))
    (MatchesTests.subset Y X (ht Y hy X hx hp.symm hc.symm)), fun X hx => ?_⟩
  obtain ⟨Y, hy, hp, hc, htest, hmeas⟩ := hm X hx
  exact ⟨Y, hy, hp, hc, Y.lines_of_measures htest hmeas⟩

end LineSlice
end Langlands.Stabilization.Geometric.Descent
