import Langlands.Stabilization.Geometric.Descent.OrbitalMeasureScale

/-! # Transport of pure rows by rational conjugation -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}

namespace LocalDescendant

variable {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {i : H.Index} (d : LocalDescendant q x (H.indices S i))
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt (H.indices S i)))
    {M : UnipotentIndices.Ratios D i hb hS} (N : NormalizedRows M.lifts (H.indices S i))

include h in
/-- Common ratios on component-group orbits give transport between the actual
measures of the normalized rows, at every lift giving the specified conjugacy. -/
theorem transport_normalized (hr : M.ConstantOnOrbits d) {l : localLifts q x}
    {b c : ↥(UnipotentIndices H S i)} (ht : d.Transportable (N.lift b))
    (hc : d.ConjugateAt l.val (N.lift b) (N.lift c)) :
    Nonempty (d.OrbitalTransport l (N.lift b).measure (N.lift c).measure) := by
  have he := (d.translatedLabel_iff h l _ _ ht (N.detects c)).mpr hc
  rw [h.action_projection] at he
  have hrat := hr N b c ⟨l, (h.translate_eq_iff _ _ _).mp he⟩
  exact transport_of_conjugateAt h (determinesMeasure D _) ht (N.detects c) hc
    ((N.ratio b).trans (hrat.trans (N.ratio c).symm))

private theorem replace_measures {l : localLifts q x} {y z y' z' : Z.domain S (H.indices S i)}
    {m : OrbitalLift.QuotientMeasure y} {n : OrbitalLift.QuotientMeasure z}
    {m' : OrbitalLift.QuotientMeasure y'} {n' : OrbitalLift.QuotientMeasure z'}
    (hy : y = y') (hz : z = z') (hm : HEq m.ν m'.ν) (hn : HEq n.ν n'.ν)
    (hp : Nonempty (d.OrbitalTransport l m n)) : Nonempty (d.OrbitalTransport l m' n') := by
  subst y' z'
  have he : m = m' := by
    have := eq_of_heq hm
    cases m
    cases m'
    congr
  have he' : n = n' := by
    have := eq_of_heq hn
    cases n
    cases n'
    congr
  rwa [← he, ← he']

/-- Return to the quotient measures attached to the pure rational points. -/
theorem transport_pure {l : localLifts q x} {b c : ↥(UnipotentIndices H S i)}
    (hp : Nonempty (d.OrbitalTransport l (N.lift b).measure (N.lift c).measure)) :
    Nonempty (d.OrbitalTransport l (M.measure b) (M.measure c)) :=
  d.replace_measures (Subtype.ext (M.point N b)) (Subtype.ext (M.point N c))
    (N.measure b) (N.measure c) hp

end LocalDescendant

namespace InvariantTerm

variable (X : InvariantTerm.{u,v,w,r} A e) (a : RawInvariant X.character S)

/-- Invariance of the raw invariant coefficient on pure rational unipotent
points under rational conjugation with matched quotient measures. -/
def RawConjugation (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) : Prop :=
  ∀ (g : (G.component X.i).points) (l : localLifts q (q.quotientAt S X.i X.s)),
    l.val = G.rationalAt S X.i g → ∀ {u v : (X.H.component X.l).points}
      (hu : (X.H.component X.l).Unipotent u) (hv : (X.H.component X.l).Unipotent v),
    let y := RationalOrbit.pure X.character hb hS hu
    let z := RationalOrbit.pure X.character hb hS hv
    ∀ (m : OrbitalLift.QuotientMeasure y.heightPoint) (n : OrbitalLift.QuotientMeasure z.heightPoint),
      X.d.OrbitalTransport l m n → a z n = a y m

variable {X a} {M : UnipotentIndices.Ratios X.D X.l hb hS}

/-- The pointwise raw invariance and local transportability suffice for
preservation of each system of normalized rows with orbitwise constant ratios. -/
theorem RawConjugation.preservesRows (ha : X.RawConjugation a hb hS)
    (hr : M.ConstantOnOrbits X.d) (N : NormalizedRows M.lifts (X.H.indices S X.l))
    (ht : ∀ b, X.d.Transportable (N.lift b)) : X.PreservesRows N a := by
  intro g l hl b c hc
  have hp := X.d.transport_normalized X.compatible N hr (l := l) (ht b) hc
  obtain ⟨P⟩ := X.d.transport_pure N hp
  exact ⟨ha g l hl (UnipotentIndices.unipotent b) (UnipotentIndices.unipotent c) _ _ P, hp⟩

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
