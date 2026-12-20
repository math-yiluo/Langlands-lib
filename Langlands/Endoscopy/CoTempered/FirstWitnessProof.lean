import Langlands.Endoscopy.CoTempered.FirstWitnessStatement
import Langlands.AllField.Representation.Unitary.SupercuspidalUnitaryTwistProof

/-! # Proof of the first derivative witness of AGIKMS Lemma 7.2.3 for a Jacquet spectrum

`firstWitness` proves `FirstWitnessStatement`. The reduction
`firstWitnessStatement_of_twist` assembles a `FirstWitnessRealization` with
`FirstWitnessRealization.ofSpectrum` from the premises of the statement, taking its `twist`
clause from `Langlands.AllField.SupercuspidalUnitaryTwistStatement`, and applies
`firstDerivativeWitness`. The published proof `Langlands.AllField.supercuspidalUnitaryTwist`
discharges the twist statement. See the paired Markdown.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u g r i o w v a ti tj tk

/-- `FirstWitnessStatement` follows from the decomposition of every irreducible supercuspidal
representation of `GL_k(E)`, `k > 0`, as a unitarizable irreducible supercuspidal one twisted
by a real power of `|det|`. -/
theorem firstWitnessStatement_of_twist
    (htw : Langlands.AllField.SupercuspidalUnitaryTwistStatement.{u,r}) :
    FirstWitnessStatement.{u,g,r,i,o,w,v,a,ti,tj,tk} := by
  intro W _ X E _ t T hT C Y σ rep attached hp hau hca hgp hfc htop hdet h
  subst hT
  let : TopologicalSpace E := T.topology
  refine firstDerivativeWitness
    (FirstWitnessRealization.ofSpectrum Y σ T rep hp attached ?_ hau hca hgp hfc htop hdet) h
  intro k hk ρ hρ hsc
  obtain ⟨ρ₀, s, h1, h2, h3, e, he⟩ := htw E T k hk ρ hρ hsc
  exact ⟨ρ₀, s, h1, h2, h3, e, he⟩

/-- AGIKMS Lemma 7.2.3, first step, for the derivative system of a Jacquet spectrum. -/
theorem firstWitness : FirstWitnessStatement.{u,g,r,i,o,w,v,a,ti,tj,tk} :=
  firstWitnessStatement_of_twist Langlands.AllField.supercuspidalUnitaryTwist.{u,r}

end Langlands.Endoscopy.CoTempered
