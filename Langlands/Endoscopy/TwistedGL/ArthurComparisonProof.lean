import Langlands.Endoscopy.TwistedGL.ArthurComparisonStatement
import Langlands.Endoscopy.TwistedGL.StringProjectionProof
import Langlands.Endoscopy.TwistedGL.StandardDescentProof
import Langlands.Endoscopy.TwistedGL.StandardWhittakerProof
import Langlands.Endoscopy.TwistedGL.MainDiagramProof

/-! # Arthur's operator on the quotient of the ordered strings

The comparison `ArthurComparisonStatement` follows from the diagram
`MainDiagramStatement` and the Whittaker normalization
`StandardWhittakerStatement`. The operator statement on one induction is
`arthurOperators_of_comparesProjection`; `arthurComparison_of_diagram`
applies it to the sorted inductions of the strings, and `arthurComparison`
proves the statement with the Library theorems `mainDiagram` and
`standardWhittaker`. -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 1300000 in
/-- On a sorted induction of tempered blocks with a standard projection `d`
satisfying the comparison on `d`, the tempered equation at zero identifies the
upper operator with every Whittaker twist and the lower operator with every
Arthur descent of such a twist. -/
theorem arthurOperators_of_comparesProjection (hW : StandardWhittakerStatement.{u,v,z})
    (hn : 0 < n) (hψ : ∀ x, ψ (c x) = ψ x)
    (hT : HasTemperedComparison.{u,v,z} F c hc hcont ψ ν n)
    (B D : BlockShape n) (J' J : Blocks.{u,max u v} 𝕋 B)
    (π' π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin D.length))
    (b : BlockEquivalences 𝕋 B J' J) (e : BlockEquivalences 𝕋 D π' π)
    (d : InducedMap 𝕋 D π s J 0)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (hs : Antitone (fun i => (s i).re)) (hi : ∀ i, (s i).im = 0)
    (hq : IsStandardProjection d)
    (hd : ComparesProjection.{u,v,z} F c hc hcont ψ ν B D J' J π' π s σ w b e d) :
    ArthurOperators.{u,v,z} F c hc hcont ψ ν B D J' J π' π s σ w b e := by
  refine fun he U V hU hV => ?_
  have hWh := hW F c hc hcont ψ ν hn D π' π s w e hψ hπ hs hi (hT D π' π w e hπ he) U hU
  refine ⟨hWh, fun Ω T => ?_⟩
  have hOp := hWh.2.2 Ω T
  have hInv : Function.Involutive T.op := hOp.symm ▸ hWh.1
  have hdesc := standardDescent T hInv d hq
  have hsquare := (hd.2.2 U V hU hV).2.2
  obtain ⟨A, hA, hu⟩ := hdesc.1
  have hVA : V = A := by
    apply LinearEquiv.ext
    apply congrFun
    exact (hdesc.2 A hA V).mp (fun x => by
      rw [hOp]
      exact (hsquare x).symm)
  exact ⟨hVA.symm ▸ hA, fun W h => hVA.trans (hu W h).symm⟩

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
/-- Theorem 1.9.1 on the ordered strings from the diagram on the standard
projection and the Whittaker normalization of the standard module. -/
theorem arthurComparison_of_diagram (hD : MainDiagramStatement.{u,v,z})
    (hW : StandardWhittakerStatement.{u,v,z}) : ArthurComparisonStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n hn B A τ σ hψ hτ hm hT
  have h := hD F c hc hcont ψ ν hn A τ σ hψ hτ hm
  have hρ := h.2.2.choose_spec
  have hS := stringProjection.{u,v} F ψ ν hn A τ hτ
  have htemp := hS.2.2.2.1
  refine ⟨h.1, h.2.1, h.2.2.choose, hρ.1, hρ.2.1, ?_⟩
  intro Q R hQ hR
  have hq := hρ.2.2 Q R hQ hR
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro δ' J' q' hmatch e
  have hd := hq.2.2 δ' J' q' hmatch e
  refine ⟨hd, ?_⟩
  intro b hb
  exact arthurOperators_of_comparesProjection.{u,v,z} F c hc hcont ψ ν hW hn hψ hT B
    (permutedShape (B.flatten A.rows) A.secondOrder⁻¹) J' _
    (permutedBlocks A.secondOrder⁻¹ (firstBlocks.{u,v} F B A.rows δ'))
    (permutedBlocks A.secondOrder⁻¹ (firstBlocks.{u,v} F B A.rows (A.weightBlocks F τ)))
    (permutedParameter (B := B.flatten A.rows) A.secondOrder⁻¹
      (firstParameter B A.rows A.rowWeights)) σ _ b _ _
    (by
      intro i
      let j := (B.flattenBlockEquiv A.rows).symm (A.secondOrder i)
      exact htemp j.1 j.2) hS.2.2.1
    (by
      intro i
      change (firstParameter B A.rows A.rowWeights (A.secondOrder i)).im = _
      rw [hS.2.1]
      simp) hq.1 (hd.2 b hb)

/-- Theorem 1.9.1 on the ordered strings from the diagram on the standard
projection, with the Whittaker normalization `standardWhittaker`. -/
theorem arthurComparison_of_mainDiagram (hD : MainDiagramStatement.{u,v,z}) :
    ArthurComparisonStatement.{u,v,z} :=
  arthurComparison_of_diagram hD standardWhittaker

/-- AGIKMS, Theorem 1.9.1. Under the tempered hypothesis, the GL quotient
comparison holds on the ordered strings: the diagram `mainDiagram` on the
standard projection together with the Whittaker normalization
`standardWhittaker`. -/
theorem arthurComparison : ArthurComparisonStatement.{u,v,z} :=
  arthurComparison_of_mainDiagram mainDiagram

end Langlands.Endoscopy.TwistedGL
