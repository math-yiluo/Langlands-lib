import Langlands.Endoscopy.TwistedGL.NormalizedArthurStatement
import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetStatement
import Langlands.Endoscopy.TwistedGL.StringProjectionProof

/-! # Reduction of the normalized twisted comparison to seven statements

`normalizedArthur_of_inputs` derives `NormalizedArthurStatement` from
`JacquetExistence`, `TwistedWhittaker`, `TemperedFromJacquetStatement`,
`ArthurComparisonStatement`, `RecoverRowMatchStatement`,
`RowNormalizationStatement` and `LeviQuotientNormalizationStatement`, together
with the theorem `stringProjection`. -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker
open GenericIntertwining.BlockModels

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 1100000 in
/-- If the projection `d` compares the upper and lower twisted operators formed
with `b₀` and `e`, the operators are identified with Arthur's descent once `e` is
Levi-normalized, and the lower value predicates for `b₀` and `b` agree, then the
lower value formed with `b` exists uniquely and equals every Arthur descent. -/
theorem agreesWithArthur_of_arthurOperators (B D : BlockShape n)
    (J' J : Blocks.{u,max u v} 𝕋 B)
    (π' π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin D.length))
    (b₀ b : BlockEquivalences 𝕋 B J' J) (e : BlockEquivalences 𝕋 D π' π)
    (d : InducedMap 𝕋 D π s J 0)
    (hd : ComparesProjection.{u,v,z} F c hc hcont ψ ν B D J' J π' π s σ w b₀ e d)
    (ha : ArthurOperators.{u,v,z} F c hc hcont ψ ν B D J' J π' π s σ w b₀ e)
    (he : IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w e)
    (hb : ∀ V, IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b₀ V ↔
      IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b V) :
    AgreesWithArthur.{u,v,z} F c hc hcont ψ ν B D J' J π s σ b := by
  obtain ⟨U, hU⟩ := hd.1.exists
  obtain ⟨V, hV, huniq⟩ := hd.2.1
  exact ⟨(ha he U V hU hV).1.2.1,
    ⟨V, (hb V).mp hV, fun W hW => huniq W ((hb W).mpr hW)⟩,
    fun W hW => (ha he U W hU ((hb W).mpr hW)).2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Given a common normalization `e` and the diagram for it, outer block maps
normalized on the standard module of the outer Levi exist, and every such
choice `b` gives a lower twisted value that agrees with Arthur's descent. -/
theorem agreesWithArthur_of_commonNormalization
    (hL : LeviQuotientNormalizationStatement.{u,v,z})
    (hn : 0 < n) (hψ : ∀ x, ψ (c x) = ψ x)
    (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} 𝕋 (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} 𝕋 B) (q' : RowMaps F B S δ' v₀ J')
    (q : RowMaps F B S δ v₀ J)
    (σ : Equiv.Perm (Fin B.length)) (ρ r : Equiv.Perm (Fin (B.flatten S).length))
    (d : InducedMap 𝕋 (permutedShape (B.flatten S) r⁻¹)
      (permutedBlocks r⁻¹ (firstBlocks F B S δ))
      (permutedParameter r⁻¹ (firstParameter B S v₀)) J 0)
    (hδ : TemperedRows F B S δ) (hv : ∀ i, Antitone (v₀ i))
    (hq : ∀ i, Function.Surjective (q i))
    (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i))
    (he : IsCommonNormalization.{u,v,z} F c hc hcont ψ B S δ' δ v₀ J' J q' q σ ρ r e)
    (hd : ArthurDiagram.{u,v,z} F c hc hcont ψ ν B S δ' δ v₀ J' J q' q e σ ρ r d) :
    let P := IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B S δ v₀ J' J q σ
    (∃ b, P b) ∧ ∀ b, P b →
      AgreesWithArthur.{u,v,z} F c hc hcont ψ ν B (permutedShape (B.flatten S) r⁻¹) J' J
        (permutedBlocks r⁻¹ (firstBlocks F B S δ))
        (permutedParameter (B := B.flatten S) r⁻¹ (firstParameter B S v₀)) σ b := by
  obtain ⟨b₀, hb₀⟩ := hd.1.1.exists
  have h₀ := he.2.2 b₀ hb₀
  refine ⟨⟨b₀, h₀⟩, fun b hb => ?_⟩
  have ht := (hL F c hc hcont ψ ν hn hψ B S δ v₀ J' J q σ hδ hv hq b₀ b h₀ hb).2
  exact agreesWithArthur_of_arthurOperators.{u,v,z} F c hc hcont ψ ν B _ J' J _ _ _ σ _
    b₀ b _ d (hd.1.2 b₀ hb₀) (hd.2 b₀ hb₀) he.2.1 ht

end

set_option maxRecDepth 12000 in
set_option maxHeartbeats 630000 in
/-- `NormalizedArthurStatement` follows from the existence of Jacquet families,
the twisted Whittaker equation on block models, and the five comparison
statements for the ordered strings. -/
theorem normalizedArthur_of_inputs (hJq : JacquetExistence.{u,max u v})
    (hW : TwistedWhittaker.{u,v,z}) (hT : TemperedFromJacquetStatement.{u,v,z})
    (hA : ArthurComparisonStatement.{u,v,z}) (hR : RecoverRowMatchStatement.{u,v,z})
    (hN : RowNormalizationStatement.{u,v,z})
    (hL : LeviQuotientNormalizationStatement.{u,v,z}) : NormalizedArthurStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n hn B A τ σ hψ hτ
  refine fun hJ => ?_
  let δ := A.weightBlocks F τ
  let v₀ := A.rowWeights
  have hS := stringProjection.{u,v} F ψ ν hn A τ hτ
  have hδ : TemperedRows F B A.rows δ := hS.2.2.2.1
  have hM := hR F c hc hcont hn A δ σ hδ hJ
  have hC := hA F c hc hcont ψ ν hn A τ σ hψ hτ hM.1 (hT hJq hW F c hc hcont ψ ν hn hψ)
  have hρ := hC.2.2.choose_spec
  refine ⟨hM.1, hC.1, hC.2.1, hC.2.2.choose, hρ.1, hρ.2.1, ?_⟩
  intro Q R hQ hRe
  let J := rowImages.{u,v} F B A.rows δ v₀ Q
  let q := imageRowMaps.{u,v} F B A.rows δ v₀ Q
  let d := langlandsProjection.{u,v} F B A.rows δ v₀ Q A.secondOrder R
  have hD := hρ.2.2 Q R hQ hRe
  refine And.intro ?_ ?_
  · exact hD.1
  refine And.intro ?_ ?_
  · exact hD.2.1
  intro δ' J' q' hmatch
  have hSp := hS.2.2.2.2.1
  have hU : UnitaryRowQuotients F B A.rows δ v₀ J :=
    (hS.2.2.2.2.2.2.2 hSp.choose hSp.choose_spec Q hQ).2.2.2.1
  have hMaps := (hM.2 J hU q δ' J' q' hmatch).2
  have hE := hN hJq F c hc hcont ψ hn hψ A σ hC.2.2.choose hM.1 hρ.1 δ' δ J' J q' q hδ
    hmatch hMaps
  let e := hE.choose
  have he := hE.choose_spec
  have hd := hD.2.2 δ' J' q' hmatch e
  refine And.intro ?_ ?_
  · exact ⟨e, he, hd⟩
  exact agreesWithArthur_of_commonNormalization.{u,v,z} F c hc hcont ψ ν hL hn hψ B A.rows
    δ' δ v₀ J' J q' q σ hC.2.2.choose A.secondOrder d hδ (fun i => (hS.1 i).antitone)
    (localImageQuot_surjective F.canonicalTopologicalData B A.rows δ (rowReversals B A.rows) v₀ Q)
    e he hd

end Langlands.Endoscopy.TwistedGL
