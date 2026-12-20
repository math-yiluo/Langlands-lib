import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement
import Langlands.Endoscopy.CoTempered.AubertLeviTermStatement
import Langlands.Endoscopy.CoTempered.FirstWitnessInputs
import Langlands.Endoscopy.CoTempered.RationalMaximal
import Langlands.Representation.Aubert.General.CanonicalRationalTheorem17Targets

/-! # Opposition geometry and the rational Aubert exponent implication -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing

universe u v

namespace AubertLevi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)

abbrev stdLevi (J : Finset D.chart.Roots) := levi D.chart.i D.chart.ν J
abbrev normalizer := Group.RelativeWeyl.normalizer (torusPoints D.chart.i)

abbrev coxeter := canonicalCoxeterSystem D.chart.reductive D.chart.i D.chart.maximal
  D.chart.ν D.chart.generic
abbrev weylFintype := canonicalWeylFintype D.chart.reductive D.chart.i D.chart.maximal
  D.chart.ν D.chart.generic

/-- The index carried back from `J` by the inverse longest representative. -/
abbrev opposite (J : Finset D.chart.Roots) :=
  letI := weylFintype D
  associatedSubset (coxeter D) J

def IsLongest (D : RationalRealization F G) (J : Finset D.chart.Roots) (w : normalizer D) : Prop :=
  letI := weylFintype D
  QuotientGroup.mk w = longestRep (coxeter D) J

/-- The pullback direction for conjugation in the Jacquet compatibility identity. -/
abbrev transport (J : Finset D.chart.Roots) (w : normalizer D) (hw : IsLongest D J w) :
    stdLevi D J ≃ₜ* stdLevi D (opposite D J) :=
  letI := weylFintype D
  conjugationEquiv (w : D.chart.X) (conjugationMembership_of_map_eq _
    (canonicalAssociatedLeviConjugation D.chart.reductive D.chart.i D.chart.maximal
      D.chart.ν D.chart.generic J w hw))

variable {D} {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]
  {P : Subgroup G} {L : ClassicalLevi E P}

/-- Standard product coordinates, allowing a change along equalities of the
simple-root subset and the size of the GL factor. -/
def coordinates (R : L.RationalData D) {J : Finset D.chart.Roots} (hJ : R.J = J)
    {n : ℕ} (hn : L.k = n) : stdLevi D J ≃ₜ* GeneralLinear n E × L.H := by
  subst J n
  exact R.standardEquiv.trans L.equiv

/-- Every inner standard parabolic of this Levi satisfies the block condition. -/
def StandardBlocks {D : RationalRealization F G} {E : Type u} [Field E] [TopologicalSpace E]
    {H : Type u} [Group H] [TopologicalSpace H] {n : ℕ} (J : Finset D.chart.Roots)
    (e : stdLevi D J ≃ₜ* GeneralLinear n E × H) : Prop :=
  ∀ I : Finset J, BlockCondition e
    ((parabolic D.chart.i D.chart.ν (leviIndex J I)).subgroupOf (stdLevi D J))
    ((unipotent D.chart.i D.chart.ν (leviIndex J I)).subgroupOf (stdLevi D J))

end AubertLevi

open AubertLevi

/-- The associated standard parabolic is realized in the system, with the
longest lift acting on the GL factor by field transport and inverse transpose
up to inner conjugacy. Only the associated Levi needs the inner block condition. -/
def ClassicalParabolics.RationalRealization.Opposition
    {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [TopologicalSpace E] [Algebra F E]
    [Group G] [TopologicalSpace G] {C : ClassicalParabolics E G}
    (R : C.RationalRealization F) (c : E ≃ₐ[F] E) (hc : Continuous c) (hc' : Continuous c.symm) : Prop :=
  let D := R.toRationalRealization
  ∀ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    let A := R.data P hP
    let n := (C.levi P hP).k
    ∃ (w : normalizer D) (hw : IsLongest D A.J w)
      (Q : Subgroup G) (hQ : Maximal (fun S => S ∈ C.parabolic ∧ S ≠ ⊤) Q)
      (B : (C.levi Q hQ).RationalData D) (hJ : B.J = opposite D A.J) (hn : (C.levi Q hQ).k = n),
      let e := coordinates B hJ hn
      StandardBlocks (D := D) (opposite D A.J) e ∧
        ∃ b : GeneralLinear n E, ∀ g : GeneralLinear n E,
          (transport D A.J w hw).symm (first e g) =
            first (coordinates A rfl rfl) (b * dualAction n c.toRingEquiv hc hc' g * b⁻¹)

/-- Rational Aubert reflection of GL exponents at maximal parabolics. -/
def RationalExponentReflectionStatement : Prop :=
  ∀ {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] (T : LocalFieldData E) [Algebra F E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G],
    letI := T.topology
    ∀ (C : ClassicalParabolics E G) (R : C.RationalRealization F)
      (c : E ≃ₐ[F] E) (hc : Continuous c) (hc' : Continuous c.symm),
      R.Opposition c hc hc' →
      ∀ (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G),
      π.IsIrreducible → π.IsAdmissible → π'.IsIrreducible → π'.IsAdmissible →
      R.toRationalRealization.IsAubertDual π π' → C.AubertExponentReflection T π π'

end Langlands.Endoscopy.CoTempered
