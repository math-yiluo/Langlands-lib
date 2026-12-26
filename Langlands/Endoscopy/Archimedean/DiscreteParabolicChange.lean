import Langlands.Endoscopy.Archimedean.InductionLimit

/-! # Ordinary parabolic change for discrete series on a real Levi -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Regard the same representation as one on the full Levi of `Q`. -/
abbrev sameLevi (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (Q : ParabolicPair R) (h : Q.leviSubgroup = P.leviSubgroup) :
    HilbertRepresentation.{u,w} Q.leviSubgroup where
  Space := σ.Space
  action := σ.action.comp (Subgroup.inclusion h.le)
  continuous_action := by
    have hc : Continuous (Subgroup.inclusion h.le) := continuous_subtype_val.subtype_mk _
    exact σ.continuous_action.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- A unitary discrete series of the full Levi with its actual imaginary exponent. -/
def DiscreteData (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (ν : P.ComplexDual) : Prop :=
  σ.IsUnitary ∧ P.leviGroup.IsIrreducibleDiscreteSeries σ ∧
  (∀ Y, (ν Y).re = 0) ∧ ∀ Y x, σ.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x

/-- For real points of a connected reductive group, induction of unitary
Levi discrete series admits an irreducible imaginary line and a unitary
change of parabolic specializing strongly along every imaginary line. -/
def DiscreteParabolicChangeStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
      DiscreteData P σ ν → HasIrreducibleLine P (σ.restrictToZeroLevi P) ν ∧
      ∀ (Q : ParabolicPair R) (h : Q.leviSubgroup = P.leviSubgroup) (η : Q.ComplexDual),
        (∀ Y, (η Y).re = 0) →
        (∀ Y x, (sameLevi P σ Q h).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x) →
        ∃ J, IsLimitIntertwiner Q ((sameLevi P σ Q h).restrictToZeroLevi Q) η
          P (σ.restrictToZeroLevi P) ν J

end Langlands.Endoscopy.Archimedean.Induction
