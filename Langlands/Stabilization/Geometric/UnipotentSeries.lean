import Langlands.Stabilization.Geometric.UnipotentIntegralProjection
import Langlands.Stabilization.Geometric.UnipotentInterpolation
import Langlands.Stabilization.Geometric.Descent.RawProjection

/-! # Ordinary unipotent coefficients on all rational components -/

noncomputable section

open Filter Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type u}

/-- One measure on a rational unipotent lift of each tagged rational class.
The coefficient is read from the same raw invariant family on all components. -/
structure UnipotentSeries (D : DistributionBasis ζ S T) (B : Type u) where
  K : ∀ i, Levels (G.component i).G
  good : ∀ i, HyperspecialOutside S (K i)
  raw : RawInvariant ζ S
  P : D.UnipotentLifts B
  identity : ∀ b, (P.rep b).s = 1
  labels : B ≃ ↥(G.rationalUnipotentLabels S)
  tag : ∀ b, (labels b).val = (P.rep b).unipotentFactorClass

namespace UnipotentSeries

/-- Select representatives and orbital measures from the rational label equivalence. -/
def ofRatios (hl : UnipotentLabelEquivalenceStatement.{u})
    (K : ∀ i, Levels (G.component i).G) (good : ∀ i, HyperspecialOutside S (K i))
    (raw : RawInvariant ζ S) (E : B ≃ ↥(G.rationalUnipotentLabels S))
    (hm : ∀ p : RationalOrbit ζ S, p.s = 1 → D.orbital p.orbitalClass ∈ D.Γunip →
      ∃ m c, p.HasOrbitalRatio D m c) : UnipotentSeries D B := by
  let e := ((hl D).2 K good).choose
  have h := ((hl D).2 K good).choose_spec
  let ix := fun b => e.symm (E b)
  choose p hp he using fun b => (h (ix b)).1
  have hu (b) : D.orbital (p b).orbitalClass ∈ D.Γunip := by
    rw [he b]
    exact (ix b).property.2
  choose m c hc using fun b => hm (p b) (hp b) (hu b)
  refine ⟨K, good, raw, ⟨p, hu, m, c, hc⟩, hp, E, ?_⟩
  intro b
  exact (congrArg Subtype.val (e.apply_symm_apply (E b))).symm.trans ((h (ix b)).2 (p b) (he b))

variable (U : UnipotentSeries D B)

def a (b : B) : ℂ := U.raw (U.P.rep b) (U.P.measure b)

theorem distinct : Function.Injective (fun b => (U.P.rep b).unipotentFactorClass) := by
  intro b b' h
  exact U.labels.injective (Subtype.ext ((U.tag b).trans (h.trans (U.tag b').symm)))

theorem independent [Finite B] (hi : UnipotentInterpolationStatement.{u,u,u})
    {X : Type u} (J : B → X → ℂ)
    (hm : ∀ f : T.space, ∃ d, ∀ b, J b d = OrbitalLift.value (U.P.measure b) f) :
    LinearIndependent ℂ J :=
  (hi U.K U.good U.P).2 U.distinct J hm

/-- The central torus is exhibited as a kernel. The raw projection (2.6)
is required only on admissible elliptic unipotent indices. -/
inductive FromInvariant : ∀ {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T},
    UnipotentSeries D B → CoefficientFamilies.{u,v,w,r} D → Prop
  | kernel {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {D : DistributionBasis χ S T}
      {U : UnipotentSeries D B} {C : CoefficientFamilies.{u,v,w,r} D}
      (arch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
      (levels : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ U.K i v)
      (finite : ∀ v : FinitePlace F, Sum.inr v ∉ S →
        (G.rationalUnipotentLabels {Sum.inr v}).Finite)
      (projection : ∀ e ∈ D.ΓellUnip, D.admissibleΓ e → U.raw.Projection C e U.K) :
      FromInvariant U C

section Kernel

variable {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T' : GeometricTests χ S} {D' : DistributionBasis χ S T'}
    (R : UnipotentSeries D' B)

def row (b : B) : InvariantRow D' where
  rep := R.P.rep b
  measure := R.P.measure b
  ratio := R.P.ratio b
  realizes := R.P.realizes b
  raw := R.a b

variable [Fintype B]

/-- Select the fibre of the rational family above an ordinary basis element. -/
def expansion (hl : UnipotentLabelEquivalenceStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hm : ∀ p : RationalOrbit χ S, D'.orbital p.orbitalClass ∈ D'.Γunip →
      p.pair.Meets S (R.K p.i)) (e : ↥D'.ΓellUnip) : InvariantExpansion D' e.val R.K where
  I := {b // D'.orbital (R.P.rep b).orbitalClass = e.val}
  row j := R.row j.val
  label j := j.property
  meets j := hm _ (R.P.unip j.val)
  unique j k h := Subtype.ext (R.distinct ((((hc q D' R.K R.good).1 _ (R.P.unip j.val)).2.2.2
    _ (R.P.unip k.val)).mp h))
  covers p hp _ := by
    obtain ⟨E, hE⟩ := (hl D').2 R.K R.good
    obtain ⟨b, hb⟩ := R.labels.surjective (E e)
    have hu : D'.orbital p.orbitalClass ∈ D'.Γunip := hp.symm ▸ e.property.2
    have he := (R.tag b).symm.trans ((congrArg Subtype.val hb).trans ((hE e).2 p hp))
    have hs := (((hc q D' R.K R.good).1 _ (R.P.unip b)).2.2.2 p hu).mpr he
    exact ⟨⟨b, (congrArg D'.orbital (hs.orbitalClass_eq (a := R.P.rep b) (b := p))).trans hp⟩, hs⟩

end Kernel

/-- Projection on the whole unipotent part. At an elliptic index use the
actual fibre of the chosen measures. Off that set both sides vanish. -/
theorem projectsAt [Fintype B] {C : CoefficientFamilies.{u,v,w,r} D}
    (h : U.FromInvariant C) (he : C.EllipticInputs)
    (hl : UnipotentLabelEquivalenceStatement.{u}) (hu : UnipotentClassStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hi : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (e : D.Γ) (hmem : e ∈ D.Γunip) : U.P.ProjectsAt C U.a e := by
  cases h with
  | @kernel Q q χ T D U C arch levels finite projection =>
    have facts := hu D U.K U.good
    by_cases hel : e ∈ D.Γell
    · let x : ↥D.ΓellUnip := ⟨e, hel, hmem⟩
      obtain ⟨E, hE⟩ := (hl D).2 U.K U.good
      obtain ⟨p, _, hp⟩ := (hE x).1
      have hp' : D.orbital p.orbitalClass = e := hp
      have hadm : D.admissibleΓ e := by
        rw [← hp']
        exact (facts p (hp'.symm ▸ hmem)).2.2.1
      have hproj := projection e x.property hadm
      have hall := (hi U.K arch U.good levels finite).2 q D
      let Y := U.expansion hl hc hall.1 x
      have hy : Y.Projects C := hproj.projects Y (fun _ => rfl)
      refine (((hall.2 e hmem Y).2.2 U.P U.a U.labels U.tag ?_ C hy).1)
      intro j b hb
      have hj : j.val = b := U.distinct hb
      subst b
      refine ⟨1, fun f => ?_, ?_⟩
      · rw [Units.val_one, one_mul]
        rfl
      · have hw := (facts (U.P.rep j.val) (U.P.unip j.val)).2.2.2.1
        have hs := ((hc q D U.K U.good).1 _ (U.P.unip j.val)).2.1
        change U.a j.val = _ * _ * _
        dsimp only [Y, expansion, row]
        rw [hw, hs, Nat.cast_one, inv_one, Units.val_one, div_one, one_mul, one_mul]
    · have hz : C.aEll e = 0 := by
        by_contra hn
        exact hel (he.1 e hn).1
      rw [DistributionBasis.UnipotentLifts.ProjectsAt, hz]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hn : D.orbital (U.P.rep b).orbitalClass ≠ e := by
        intro hbe
        exact hel (hbe ▸ (facts _ (U.P.unip b)).2.1)
      rw [DistributionBasis.UnipotentLifts.coord, ite_eq_right hn, mul_zero]

end UnipotentSeries
end Langlands.Stabilization.Geometric
