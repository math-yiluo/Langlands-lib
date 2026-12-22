import Langlands.Endoscopy.CoTempered.ComponentRanks
import Langlands.Representation.Character.SimpleDetection

/-! # Identifying full terminal summands from the two virtual distributions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted Langlands.Aubert.General Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis
universe g r v z i

namespace ComponentAssignment
variable {L : LocalGroup.{g}} (D : IndexTwo L.identity.toSubgroup)
  (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z})
  {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L.X V}

local notation "K" => L.identity.toSubgroup
local notation "Θ" => Character.distribution L.haar

/-- The inner trace formula uses the full split rank, independently of
which extension of the connected representation occurs. -/
def InnerFormula (a : IsAdmissible σ) : Prop :=
  ∀ f : SchwartzBruhat L.X, (∀ x, x ∉ L.identity → f x = 0) →
    (-1 : ℂ) ^ M.rank π * Θ σ a f = M.inner π f

/-- Agreement on the two cosets forces the full assigned model up to
the indicated twist and in particular gives irreducibility and overlap. -/
theorem summand_of_characters (χ : L.X →* ℂˣ) (hχ : K ≤ χ.ker)
    (a : IsAdmissible σ) (comp : M.Computes π)
    (inner : InnerFormula M π a) (outer : OuterFormula D M π χ a) :
    Summand D M π χ σ := by
  let τ := (M.sharp π).representation
  have ho := open_kernel D χ hχ
  have hl : IsLocallyConstant fun x => (χ x : ℂ) :=
    (isLocallyConstant_of_isOpen_character_ker χ ho).comp (fun u => (u : ℂ))
  have b := (isAdmissible_twist_iff χ τ ho).mpr (M.admissible π)
  have j := (isIrreducible_twist_iff χ τ).mpr (M.irreducible π)
  have hin (f : SchwartzBruhat L.X) (hf : ∀ x, x ∉ L.identity → f x = 0) :
      Θ σ a f = Θ (twist χ τ) b f := by
    have hw : Character.weightedTest χ hl f = f := by
      apply Hecke.TestFunction.ext
      intro x
      change (χ x : ℂ) * f x = f x
      by_cases hx : x ∈ L.identity
      · rw [show χ x = 1 from hχ hx, Units.val_one, one_mul]
      rw [hf x hx, mul_zero]
    rw [Character.distribution_twist_weightedTest _ _ (M.admissible π) χ hl, hw]
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
      ((inner f hf).trans ((comp f).1 hf))
  have hout (f : SchwartzBruhat L.X) (hf : ∀ x, x ∈ L.identity → f x = 0) :
      Θ σ a f = Θ (twist χ τ) b f := by
    rw [outer_twist D χ hχ (M.admissible π) b f hf]
    apply mul_left_cancel₀ (pow_ne_zero (M.rank π) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
    rw [outer f hf, (comp f).2 hf, mul_left_comm]
  have heq : Θ σ a = Θ (twist χ τ) b := by
    ext f
    let g := SchwartzBruhat.extendZero L.identity.isOpen
      (innerRestriction (H := K) L.identity.isOpen f)
    have hg : ∀ x, x ∉ L.identity → g x = 0 :=
      fun _ hx => SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen _ hx
    have hfg : ∀ x, x ∈ L.identity → (f - g) x = 0 := by
      intro x hx
      change f x - g x = 0
      exact sub_eq_zero.mpr (SchwartzBruhat.extendZero_apply_of_mem L.identity.isOpen
        (innerRestriction L.identity.isOpen f) hx).symm
    have eq := hout (f - g) hfg
    rw [map_sub, map_sub, hin g hg] at eq
    simpa only [sub_add_cancel] using congrArg (· + Θ (twist χ τ) b g) eq
  have i := (CharacterSeparation.matchesCorners_of_distribution_eq L.haar a b heq).irreducible j
  obtain ⟨e⟩ := CharacterSeparation.nonempty_equiv_of_distribution_eq L.haar a b i j heq
  refine ⟨comp, a, i, ?_, outer⟩
  have ht : (twist χ τ).comp (K).subtype = τ.comp (K).subtype := by
    have hc : χ.comp (K).subtype = 1 := MonoidHom.ext fun k => hχ k.property
    rw [twist_comp, hc, twist_one]
  change ∃ P : Representation.IntertwiningMap (σ.comp (K).subtype) (τ.comp (K).subtype), P ≠ 0
  rw [← ht]
  let P : Representation.IntertwiningMap (σ.comp (K).subtype) ((twist χ τ).comp (K).subtype) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ e.toLinearEquiv.toLinearMap
      (fun k x => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap k x)
  refine ⟨P, fun hz => ?_⟩
  have := CharacterSeparation.nontrivial_of_isIrreducible i
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply hx
  apply e.toLinearEquiv.injective
  rw [map_zero]
  change P x = 0
  rw [hz]
  rfl

end ComponentAssignment

namespace ComponentEuler
variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g r}) (π : L.Irr.{g,max g r}) (m : ℕ) (Z : CenterRanks)
  (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]

local notation "K" => L.identity.toSubgroup
local notation "R" => SmoothRep.restrictSubgroup (K) (L.model π)

/-- All terms, weighted by absolute split rank, on tests supported in
the identity subgroup. -/
def InnerTerms (E : ExactTerminal C (L.model π) m) : Prop :=
  ∀ f : SchwartzBruhat L.X, (∀ x, x ∉ L.identity → f x = 0) →
    M.inner π f = ∑ s : Finset ι, (-1 : ℂ) ^ (Z.total + s.card) * Character.distribution ν
      (Complex.termRepresentation C.P C.M C.U C.dec C.closed R s)
      (termAdmissible E.degrees s) (innerRestriction C.isOpen f)

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L.X V}

set_option maxHeartbeats 1600000 in
theorem inner_of_terms (E : ExactTerminal C (L.model π) m)
    (q : σ.Equiv (C.fullObj m (L.model π)).representation)
    (rank : M.rank π = m + Z.total) (measure : ν = L.haar.comap ((↑) : (K) → L.X))
    (terms : InnerTerms C M π m Z ν E) (a : IsAdmissible σ) :
    ComponentAssignment.InnerFormula M π a := by
  intro f hf
  have b := isAdmissible_of_equiv q a
  have ht := terminalExtension_inner D C.isOpen L.haar ν measure C.dec C.closed C.unimod C.anti
    C.mono C.action C.conj C.square R ((L.model π).representation D.ε) (C.component (L.model π))
    (D.epsilon_epsilon (L.model π).representation) E.degrees m E.exact_below E.vanish
    E.terminal b f hf
  rw [Character.distribution_eq_of_equiv L.haar a b q, rank, Nat.add_comm, pow_add, mul_assoc]
  refine (congrArg ((-1 : ℂ) ^ Z.total * ·) ht.symm).trans ?_
  rw [terms f hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [pow_add, mul_assoc]

/-- The signed terminal representation gives the assigned summand up to
the center correction for any restriction type. -/
theorem summand_of_terms (E : ExactTerminal C (L.model π) m)
    (q : σ.Equiv (C.fullObj m (L.model π)).representation)
    (rank : M.rank π = m + Z.total) (inner : InnerTerms C M π m Z ν E)
    (outer : StableTerms C M π m Z ν E) (comp : M.Computes π) :
    ComponentAssignment.Summand D M π (Z.correction D) σ := by
  obtain ⟨a, ho⟩ := outer_of_stable C M π m Z ν E q rank outer
  have hi := inner_of_terms C M π m Z ν E q rank outer.1 inner a
  exact ComponentAssignment.summand_of_characters D M π _ (Z.trivial_on D) a comp hi ho

end ComponentEuler
end Langlands.Endoscopy.CoTempered
