import Langlands.Stabilization.Global.HeckeOrdinaryTotal
import Langlands.Stabilization.Ordinary.Spectral.RadiusMetric
import Langlands.Stabilization.Spectral.LabelTransferLawsProof
import Mathlib.RingTheory.Ideal.Maps

/-! # Specializing the infinitesimal character in the connected comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Ordinary.Spectral.FixedRadius (RestrictionMetric)

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup HeckeOrdinarySites
universe r u v w a y

namespace HeckeRestriction

private theorem factor {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (p : A →ₐ[ℂ] B) (hp : Function.Surjective p) (ξ : A →ₐ[ℂ] ℂ)
    (h : ∀ x, p x = 0 → ξ x = 0) : ∃ χ : B →ₐ[ℂ] ℂ, ξ = χ.comp p := by
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker ξ.toRingHom :=
    fun x hx => h x hx
  let χ := p.toRingHom.liftOfSurjective hp ⟨ξ.toRingHom, hk⟩
  have ev (x : A) : χ (p x) = ξ x :=
    p.toRingHom.liftOfSurjective_comp_apply hp ⟨ξ.toRingHom, hk⟩ x
  have hc (c : ℂ) : χ (algebraMap ℂ B c) = algebraMap ℂ ℂ c := by
    rw [← p.commutes, ev, ξ.commutes]
  exact ⟨{ χ with commutes' := hc }, AlgHom.ext fun x => (ev x).symm⟩

variable {F : Type} [Field F] [NumberField F]

section Character
variable {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {T : AdelicTwist F G} {U : AdelicTwist F J}
  (R : InfinitesimalRestriction U T) (ξ : CanonicalInfinitesimalCharacter F J U.smooth)

theorem specializes_iff : (∃! ν, R.Related ξ ν) ↔ ∀ z, R.specialize z = 0 → ξ z = 0 := by
  rw [R.existsUnique_iff]
  refine ⟨?_, factor R.specialize R.onto ξ⟩
  rintro ⟨χ, rfl⟩ z hz
  rw [AlgHom.comp_apply, hz, map_zero]

end Character

section Rows
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
  (P : DiscreteSource.{v,w,v,w} S) {N : AdelicSpectralNorms T}

/-- Assign the unique related destination whenever the character descends. -/
def rows : TransferRows P.spectrum S :=
  { P.rows with dest := fun ξ =>
      if h : ∃ ν, P.rows.center.Related ξ ν then h.choose else P.rows.dest ξ }

theorem fixed {ξ} (h : P.rows.center.Related ξ (P.rows.dest ξ)) :
    (rows P).dest ξ = P.rows.dest ξ := by
  have he : ∃ ν, P.rows.center.Related ξ ν := ⟨_, h⟩
  have hu := (P.rows.center.existsUnique_iff ξ).mpr
    (by obtain ⟨χ, e, _⟩ := h; exact ⟨χ, e⟩)
  change (if h' : ∃ ν, P.rows.center.Related ξ ν then h'.choose else _) = _
  rw [dite_eq_left he]
  exact hu.unique he.choose_spec h

def normalized : DiscreteSource.{v,w,v,w} S := { P with rows := rows P }

theorem inputs [IsAffineHom G.X.hom] (h : P.Inputs N) : (normalized P).Inputs N := by
  have ctrl : (rows P).Controls P.norms N P.stable := by
    obtain ⟨h₁, h₂, hl, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h.bounds
    refine ⟨h₁, h₂, ?_, h₃, h₄, h₅, h₆, h₇, h₈⟩
    intro V hV ξ c i hi
    obtain ⟨hr, he, ht⟩ := hl V hV ξ c i hi
    refine ⟨?_, he.trans (fixed P hr).symm, ht⟩
    rw [fixed P hr]
    exact hr
  exact ⟨h.induction, ctrl, h.coherent, h.bad, h.comparison⟩

/-- The infinitesimal central character required at the auxiliary torus. -/
def Central : Prop :=
  ∀ i, P.stable i ≠ 0 → ∀ z, P.rows.center.specialize z = 0 → P.spectrum.infinitesimal i z = 0

theorem size [IsAffineHom G.X.hom] (h : Central P) (m : RestrictionMetric P N) (ξ)
    (he : ∃ i, P.stable i ≠ 0 ∧ P.spectrum.infinitesimal i = ξ) :
    N.imaginarySize ((rows P).dest ξ) = P.norms.imaginarySize ξ := by
  obtain ⟨i, hi, rfl⟩ := he
  have hu := (specializes_iff P.rows.center _).mpr (h i hi)
  apply m.size
  dsimp only [rows]
  rw [dite_eq_left hu.exists]
  exact hu.exists.choose_spec

variable (B : AdelicEndoscopicFamily.{v,w,v,w,0} S)

def family : AdelicEndoscopicFamily.{v,w,v,w,0} S :=
  { B with source := fun j => normalized (B.source j) }

theorem family_inputs [IsAffineHom G.X.hom] (hb : B.Inputs N) : (family B).Inputs N := by
  obtain ⟨he, hs, ha⟩ := hb
  exact ⟨fun j => inputs (B.source j) (he j), hs, ha⟩

theorem family_sizes [IsAffineHom G.X.hom] (hc : ∀ j, Central (B.source j))
    (hm : ∀ j, Nonempty (RestrictionMetric (B.source j) N)) :
    PreservesSize (family B) N := by
  intro j
  obtain ⟨m⟩ := hm j
  exact size (B.source j) (hc j) m

end Rows

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  (P : HeckeOrdinarySites.Data.{r,u,v,w} D)

/-- All tests and all spectral coefficients are kept. Only the auxiliary
destination function on the infinitesimal characters is chosen anew. -/
def sites : HeckeOrdinarySites.Data.{r,u,v,w} D where
  node := P.node
  tests := P.tests
  rows i hq c := by
    letI := (P.node i hq).finiteType
    letI := (P.node (A.next i c) (A.link i c).target_quasi).finiteType
    exact rows (P.source i hq c)

structure Conditions : Prop where
  spectral : ∀ i hq, let X := P.node i hq
    letI := X.finiteType
    letI := X.affineHom
    (P.system i hq).Inputs X.norms
  central : ∀ i hq c, letI := (P.node i hq).finiteType
    Central (P.source i hq c)
  metric : ∀ i hq c, let X := P.node i hq
    letI := X.finiteType
    letI := X.affineHom
    Nonempty (RestrictionMetric (P.source i hq c) X.norms)
  test : ∀ i hq c, Nonempty (P.Coordinates i hq c)

theorem unchanged (i : Idx) (hq : Quasi A i) : let X := P.node i hq
    letI := X.finiteType
    (sites P).coeff i hq = P.coeff i hq ∧
    ((sites P).system i hq).distribution = (P.system i hq).distribution ∧
    ((sites P).system i hq).atPair = (P.system i hq).atPair := by
  exact ⟨rfl, rfl, rfl⟩

theorem system (i : Idx) (hq : Quasi A i) : let X := P.node i hq
    letI := X.finiteType
    (sites P).system i hq = family (P.system i hq) := rfl

variable {P} (h : Conditions P)

include h in
theorem Conditions.hypotheses : (sites P).Hypotheses := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hq
    let X := P.node i hq
    let _ := X.finiteType
    let _ := X.affineHom
    exact family_inputs (P.system i hq) (h.spectral i hq)
  · intro i hq
    let X := P.node i hq
    let _ := X.finiteType
    let _ := X.affineHom
    exact family_sizes (P.system i hq) (h.central i hq) (h.metric i hq)
  · intro i hq c
    obtain ⟨x⟩ := h.test i hq c
    exact ⟨⟨x.points, x.ordinary, x.stable⟩⟩

include h in
theorem Conditions.link (hd : D.Inputs) (i : Idx) (hq : Quasi A i) (c : ProperClass (A.site i).S) :
    P.AtLink i hq c := by
  exact h.hypotheses.at_link i hq hd c

end HeckeRestriction

open HeckeRestriction HeckeOrdinaryTotal

/-- The ordinary comparison with sizes derived from the auxiliary central
specialization and a restriction metric on each proper link. -/
def HeckeRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} (P : HeckeOrdinarySites.Data.{r,u,v,w} D) (h : Conditions P),
    (∀ i hq, let X := P.node i hq
      letI := X.finiteType
      (sites P).coeff i hq = P.coeff i hq ∧
      ((sites P).system i hq).distribution = (P.system i hq).distribution ∧
      ((sites P).system i hq).atPair = (P.system i hq).atPair) ∧
    (D.Inputs → ∀ i hq c, P.AtLink i hq c) ∧
    ∀ {N : Diagram.Parameters.{r,u,a} A} {R : N.Radii}, D.Covers.{r,u,a,y} R →
      Heights h.hypotheses → ∀ i,
      (Quasi A i → (A.site i).S.IsRelevant (A.site i).S.principal) →
      ∀ f : (D.X i).D.space, Conclusion (h := h.hypotheses) i f

end Langlands.Stabilization.Global
