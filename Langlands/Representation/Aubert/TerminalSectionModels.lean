import Langlands.Representation.Aubert.TerminalSectionComparison
import Langlands.Representation.Parabolic.QuotientCompactProof

/-! # Section families for the actual and general signed complexes -/

noncomputable section
namespace Langlands.Aubert
open GeneralLinear

universe uF uV uI uG

namespace ActualCutComplex

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {n : ℕ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)

/-- The actual matrix terms have coefficient spaces canonically identified with the
ambient coinvariants by the unipotent subgroups. -/
def sectionFamily :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    (diagram T ρ).SectionFamily ρ (fun s => Transition.term T (shape s) ρ) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  { term := fun s =>
      { P := (shape s).parabolic F.Carrier
        U := (shape s).unipotentSubgroup F.Carrier
        C := (shape s).JacquetModule ρ
        σ := Transition.inducing T (shape s) ρ
        quotient := ((shape s).jacquetModuleEquiv ρ).symm
        covariant := Transition.inducing_mk T (shape s) ρ
        sections := Representation.Equiv.refl _ }
    transition := by
      intro s t h x g v hx
      have hst : (shape s).cuts ⊆ (shape t).cuts := by simpa using h
      exact congrArg (Transition.quotient ρ (unipotentSubgroup_le_of_cuts_subset hst)) hx }

theorem sectionFamily_compact :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ s, CompactSpace (Induction.LeftQuotient ((sectionFamily T ρ).term s).P) :=
  letI := T.topology
  fun s => Parabolic.parabolicQuotientCompact F T (shape s)

end ActualCutComplex

namespace General.Complex

variable {ι : Type uI} [LinearOrder ι]
    {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]
    (P M U : Finset ι → Subgroup G)
    (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
    (hclosed : ∀ s, IsClosed (U s : Set G))
    (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
    (hP : Antitone P) (hU : Monotone U)

/-- The normalized composite has the same sections as induction from ordinary
coinvariants, with the pointwise quotient transitions. -/
def sectionFamily (A : SmoothRep.{0,uG,max uG uV} ℂ G) :
    (diagram P M U h hclosed hδ hP hU A).SectionFamily A.representation
      (termRepresentation P M U h hclosed A) where
  term s :=
    { P := P s
      U := U s
      C := Jacquet.Localization.Coinvariants A.representation (U s) 1
      σ := SubgroupTransition.inducing (P s) (U s) (h s).le_normalizer A.representation
      quotient := (Jacquet.Localization.trivialEquiv A.representation (U s) (P s)
        (h s).le_normalizer).toLinearEquiv.symm
      covariant := fun _ _ => rfl
      sections := termEquiv P M U h hclosed hδ A s }
  transition {s t} hst _ _ _ hx :=
    congrArg (Jacquet.Localization.transitionLinear (U s) (U t) (hU hst) 1 1 (fun _ => rfl)
      A.representation) hx

end General.Complex
end Langlands.Aubert
