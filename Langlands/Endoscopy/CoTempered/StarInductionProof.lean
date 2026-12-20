import Langlands.Endoscopy.CoTempered.StarInduction

/-! # Strong induction for the three cases of the scalar comparison -/

namespace Langlands.Endoscopy.CoTempered
universe u g r i o w v j

private theorem chain_of_derivatives (chain : StarChainStatement.{w,v})
    {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
    {P : X.Parabolics} (h : ¬ X.Almost P)
    (data : StarCaseData.Derivatives.{u,g,r,i,o,w,v} X P) :
    ∃ C : StarChain X.φ₀ X.p₀, C.CaseA ∨ C.CaseB ∨ C.CaseC := by
  let _ := (LocalFactor.CommonClosure.fieldData X.D.factors.F X.D.factors.E).topology
  obtain ⟨S, σ, crit, ⟨R⟩, pair⟩ := data
  obtain ⟨ρ, l, hl, hmem, deriv⟩ := firstDerivativeWitness R h
  rw [← R.param] at pair ⊢
  obtain ⟨C, _, _, _, cases⟩ := chain S crit σ X.p₀ pair ρ l hl hmem deriv
  exact ⟨C, cases⟩

theorem starInduction : StarInductionStatement.{u,g,r,i,o,w,v,j} := by
  intro chain scalar endpoint W _ I X P initial derivatives caseA caseB caseC k
  generalize hn : (X k).D.factors.n = n
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : (X k).Almost (P k)
    · exact initial k h
    have step : (X k).Smaller X → (X k).D.Equation := by
      rintro ⟨Y, lt, compare, (⟨l, rfl⟩ | ⟨hb, hz, ha, he⟩)⟩
      · exact compare (ih _ (lt.trans_eq hn) l rfl)
      · exact compare (endpoint Y hb hz ha he)
    obtain ⟨C, a | b | c⟩ := chain_of_derivatives chain h (derivatives k h)
    · exact step (caseA k h C a)
    · exact step (caseB k h C b)
    · obtain ⟨Y, M, _, spec, ⟨z, ext, _, paths⟩, acts, compare⟩ := caseC k h C c
      exact compare ((scalar M spec z ext paths).mp acts)

end Langlands.Endoscopy.CoTempered
