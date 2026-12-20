import Langlands.Endoscopy.TwistedGL.StandardWhittakerStatement
import Langlands.Endoscopy.TwistedGL.FlatTwistedValueProof
import Langlands.Endoscopy.TwistedGL.FlatWhittakerProof
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.WhittakerNormalizationProof
import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation

/-! # The Whittaker twist of the sorted standard module

A twisted equivariant automorphism of the normalized GL induction of
irreducible tempered blocks with weakly decreasing real parts is the Whittaker
operator as soon as it fixes one nonzero Whittaker functional. The twisted
value at the sorted parameter is reached from zero along the complex line of
`FlatTwistedValueStatement`, and `FlatWhittakerStatement` carries the
normalization at zero along this line. -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

set_option maxHeartbeats 950000 in
/-- On the standard module with weakly decreasing real parts, an automorphism
that intertwines the action with its `glTwist` conjugate and fixes one nonzero
Whittaker functional is involutive, and every Whittaker twist has it as its
operator. The input is the Whittaker line of `TemperedInductionWhittakerStatement`. -/
theorem isWhittakerOperator_of_fixes (hW : TemperedInductionWhittakerStatement.{u,max u v})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (hψ : ∀ x, ψ (c x) = ψ x) {n : ℕ} (hn : 0 < n) (D : BlockShape n)
    (π : Blocks.{u,max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (hs : Antitone (fun i => (s i).re)) :
    letI := F.canonicalTopologicalData.topology
    let I := (induced F.canonicalTopologicalData D π s).representation
    let N := upperUnipotent n F.Carrier
    let χ := entrywiseCharacter ψ.complex n
    let θ := glTwist c n hc
    ∀ S : (induced F.canonicalTopologicalData D π s) ≃ₗ[ℂ]
      (induced F.canonicalTopologicalData D π s), (∀ g x, S (I g x) = I (θ g) (S x)) →
    (∃ Ω : functionals N χ I, Ω ≠ 0 ∧ ∀ f, Ω.val (S f) = Ω.val f) →
    IsWhittakerOperator θ I N χ S := by
  let := F.canonicalTopologicalData.topology
  dsimp only
  intro S hS hfix
  obtain ⟨Ω, hΩ, hline⟩ := hW F ψ hn D π s hπ
  have hEnd := standardEndomorphism.{u,v} F F.canonicalTopologicalData hn D π s hπ hs
  have hcψ : ∀ x, ψ.complex (c x) = ψ.complex x := by
    intro x
    simp only [UnitaryAdditiveCharacter.complex_apply, hψ]
  obtain ⟨T, hT, hu⟩ := whittakerNormalization (glTwist c n hc) (glTwist_involutive c n hc) _
    (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
    (fun g => ⟨upperTwist c hc n g, rfl, entrywiseCharacter_upperTwist c hc ψ.complex hcψ g⟩)
    Ω hΩ hline S hS (by
      intro f hf
      exact (hEnd ⟨f.toLinearMap, fun g => LinearMap.ext (hf g)⟩).exists)
  obtain ⟨ℓ, hℓ, hnorm⟩ := hfix
  have hST : S = T.op := hu ℓ ⟨S, hℓ, hS, hnorm⟩
  exact ⟨hST.symm ▸ hT, ⟨Ω, ⟨T⟩⟩, fun L U => (hu L U).trans hST.symm⟩

set_option maxHeartbeats 1400000 in
/-- `StandardWhittakerStatement` from the Whittaker lines of
`TemperedInductionWhittakerStatement`, the compact transport of
`FlatTwistedValueStatement` and the continuation of `FlatWhittakerStatement`. -/
theorem standardWhittaker_of (hW : TemperedInductionWhittakerStatement.{u,max u v})
    (hV : FlatTwistedValueStatement.{u,v,z}) (hF : FlatWhittakerStatement.{u,max u v,z}) :
    StandardWhittakerStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n hn D π' π s w e
  let := F.canonicalTopologicalData.topology
  dsimp only
  intro hψ hπ hs hi hzero U hU
  obtain ⟨W, h0, hval, hline⟩ := hV F c hc hcont ψ ν D π' π s w e hπ hs hi U hU
  have hflat : flatOperator W 0 = W := by
    have he : extendParameterEquiv π 0 0 = LinearEquiv.refl ℂ _ := by
      exact LinearEquiv.ext (extendParameterEquiv_refl_apply 0)
    unfold flatOperator
    rw [he]
    rfl
  have hcov := (hline 0).2
  rw [zero_smul, hflat] at hcov
  have hW₀ := isWhittakerOperator_of_fixes.{u,v,z} hW F c hc ψ hψ hn D π 0
    (fun i => ⟨(hπ i).1, (hπ i).2.2⟩) (fun _ _ _ => le_rfl) W hcov (hzero W h0)
  have lines := fun t => hW F ψ hn D π t (fun i => ⟨(hπ i).1, (hπ i).2.2⟩)
  have hpres := hF F c hc ψ D π s hψ (fun z => lines (z • s)) W hW₀.1
    (fun z => (hline z).2) (hzero W h0) 1
  have hcov1 := (hline 1).2
  rw [one_smul, hval] at hcov1 hpres
  obtain ⟨Ω, hΩ, _⟩ := lines s
  exact isWhittakerOperator_of_fixes.{u,v,z} hW F c hc ψ hψ hn D π s
    (fun i => ⟨(hπ i).1, (hπ i).2.2⟩) hs U hcov1 ⟨Ω, hΩ, hpres Ω⟩

/-- The twisted Whittaker normalization on sorted GL inductions. -/
theorem standardWhittaker : StandardWhittakerStatement.{u,v,z} :=
  standardWhittaker_of.{u,v,z} temperedInductionWhittaker flatTwistedValue flatWhittaker

end Langlands.Endoscopy.TwistedGL
