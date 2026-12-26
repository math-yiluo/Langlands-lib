import Langlands.Endoscopy.CoTempered.MixedPairInputs
import Langlands.Endoscopy.CoTempered.MixedNormalizedReductionStatement
import Langlands.Endoscopy.CoTempered.MixedPairNaturalityProof
import Langlands.Endoscopy.CoTempered.MixedNormalizedLift
import Langlands.Endoscopy.CoTempered.MixedNormalizedRatio
import Langlands.Endoscopy.CoTempered.MixedNormalizedExact
import Langlands.Endoscopy.CoTempered.MixedNormalizedMiddle
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Representation.RankinSelberg.HighlyRamified.EssentialInput

/-! # The normalized side of the mixed comparison from its inputs -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis NormalizedIntertwining
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l v z

namespace MixedOperators

section Twisted

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {n : ℕ}
  {K : Type z} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1) (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)

/-- A twisted operator normalized by reference blocks is twisted by the pinned twist. -/
theorem IsReferenceTwistedValue.twisted {D : BlockShape n}
    {π' π ρ : NormalizedIntertwining.Blocks.{u, max u v} F.canonicalTopologicalData D}
    {s : Fin D.length → ℂ} {w : Equiv.Perm (Fin D.length)}
    {e : TwistedGL.BlockEquivalences F.canonicalTopologicalData D π' π}
    {U : induced F.canonicalTopologicalData D π s ≃ₗ[ℂ] induced F.canonicalTopologicalData D π s}
    (hU : IsReferenceTwistedValue.{u, v} F ψ ν c hc hcont D π' π ρ s w e U) :
    letI := F.canonicalTopologicalData.topology
    ∀ g f, U ((induced F.canonicalTopologicalData D π s).representation g f) =
      (induced F.canonicalTopologicalData D π s).representation (glTwist c n hc g) (U f) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨P, R, -, hU⟩ := hU
  intro g f
  rw [hU, hU]
  have hP := TwistedGL.repEquiv_apply P.equiv (glTwist c n hc g) f
  change P.equiv.toLinearEquiv ((induced F.canonicalTopologicalData D π s).representation
    (glTwist c n hc (glTwist c n hc g)) f) = _ at hP
  rw [glTwist_glTwist] at hP
  rw [hP, R.isIntertwining _ _,
    (TwistedGL.induceBlocks F.canonicalTopologicalData D π' π e s).isIntertwining _ _]

end Twisted

set_option maxHeartbeats 1600000 in
/-- A twisted normalized operator on a two-block product is twisted by the pinned twist. -/
theorem IsPairTwistedValue.twisted {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW}
    {N a b : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N}
    {P ρP : MixedSign.Space.{u, max u l} F E a} {Q ρQ : MixedSign.Space.{u, max u l} F E b}
    {αP : P ≃ₗ[ℂ] P}
    {hP : letI := (fieldData F E).topology
      ∀ g x, αP (P.representation g x) = P.representation (glTwist σ a hσ g) (αP x)}
    {αQ : Q ≃ₗ[ℂ] Q}
    {hQ : letI := (fieldData F E).topology
      ∀ g x, αQ (Q.representation g x) = Q.representation (glTwist σ b hσ g) (αQ x)}
    {U : pairModel.{u, l} ha hb h P Q 0 0 ≃ₗ[ℂ] pairModel.{u, l} ha hb h P Q 0 0}
    (hU : IsPairTwistedValue.{u, l} σ hσ hc ψW ν ha hb h P ρP Q ρQ αP hP αQ hQ U) :
    letI := (fieldData F E).topology
    ∀ g x, U ((pairModel.{u, l} ha hb h P Q 0 0).representation g x) =
      (pairModel.{u, l} ha hb h P Q 0 0).representation (glTwist σ N hσ g) (U x) :=
  IsReferenceTwistedValue.twisted (E.asPadicField (p := p)) ψW ν (K := F.Carrier) σ hσ hc hU

set_option maxHeartbeats 1600000 in
/-- The induction side of the mixed comparison from the input statements, once a
`θ`-twisted automorphism `β` of the middle block `Î₀` is given that induces Arthur's
actions on the quotient `tgt₀` and on the submodule `low`. -/
theorem normalized_of_middle (hA : MixedPairArthurStatement.{u,t,l})
    (hB : MixedMiddleHolomorphyStatement.{u,t,l}) (hD : MixedPairNaturalityStatement.{u,l})
    (hE : MixedPairRenormalizationStatement.{u,t,l})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (hbase : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (hψμ : CommonClosureSpectral.IsSelfDual F E ψ μ)
    {m : ℕ} {d : Fin (m + 1) → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ}
    (hpar : ∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε)
    (htemp : ∀ j, j ≠ k → TemperedA (X j))
    (hX : Shape (X k)) (hd : ∀ j, 0 < d j)
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (hlift : σ = 1 ↔ lift = none)
    (ψW : AdditiveCharacter F E) (hψW : ∀ x, ψW (σ x) = ψW x)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p)))
    (hcorr : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (tgt : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
    (sub : ArthurRow.{u,t,l} σ hσ ψW c
      (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
    (hat : ArthurRow.{u,t,l} σ hσ ψW c (fun j : Fin m => swapRep (X (k.succAbove j))))
    (low : ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
    (base : ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
    (tgt₀ : ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
    (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
    (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
    (h₃ : 0 < ∑ _ : Fin 1, hX.e)
    (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
    (j₀ : letI := (fieldData F E).topology
      low.rep.representation.IntertwiningMap
        (pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation)
    (ι : letI := (fieldData F E).topology
      sub.rep.representation.Equiv (pairModel.{u,l} h₁ h₂ h hat.rep low.rep 0 0).representation)
    (ext : letI := (fieldData F E).topology
      MixedTransition.Extension sub.rep.representation
        (pairModel.{u,l} h₁ h₂ h hat.rep
          (pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)) 0 0).representation
        tgt.rep.representation)
    (hj : ∀ x, ext.j x = pairMap.{u,l} h₁ h₂ h hat.rep j₀ (ι x))
    (ext₀ : letI := (fieldData F E).topology
      MixedTransition.Extension low.rep.representation
        (pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
        tgt₀.rep.representation)
    (hext₀ : ∀ x, ext₀.j x = j₀ x)
    (β : pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2) ≃ₗ[ℂ]
      pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2))
    (hβ : letI := (fieldData F E).topology
      ∀ g x, β ((pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
          g x) =
        (pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
          (glTwist σ (∑ _ : Fin 1, d k) hσ g) (β x))
    (hβq : ∀ x, ext₀.q (β x) = tgt₀.action (ext₀.q x))
    (hβj : ∀ x, β (ext₀.j x) = ext₀.j (low.action x)) :
    Nonempty (Normalized ext (glTwist σ (∑ j, d j) hσ)
      (MixedSign.normalizer lift ψ μ X k (swapRep (X k)))
      (MixedSign.normalizer lift ψ μ X k (diagonalA (X k))) sub.action tgt.action) := by
  let := (fieldData F E).topology
  obtain ⟨c₀, hc₀1, hc₀⟩ := MixedSign.normalizer_div_extendsAtZero lift ψ μ X k hpar
  have hc₀ne : c₀ ≠ 0 := by rcases hc₀1 with rfl | rfl <;> norm_num
  have hj₀inj : Function.Injective j₀ := fun x y hxy =>
    ext₀.inj (by rw [hext₀, hext₀]; exact hxy)
  have hj₀range : LinearMap.range j₀.toLinearMap = LinearMap.ker ext₀.q.toLinearMap := by
    rw [← ext₀.exactness]
    ext y
    simp only [LinearMap.mem_range]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (hext₀ x).trans hx⟩, fun ⟨x, hx⟩ => ⟨x, (hext₀ x).symm.trans hx⟩⟩
  obtain ⟨τ, hτ⟩ := exists_equiv_pairModel h₁ h₂ h hat.rep j₀ ext₀.q hj₀inj ext₀.surj hj₀range
    ext ι hj
  obtain ⟨M, hM⟩ := hB lift hbase ψ μ hψμ X k hpar htemp hX hd σ hσ hc hlift ψW hψW ν c hcorr
    hat tgt₀ base h₁ h₂ h h₃ h₀ β hβ
  obtain ⟨⟨Ut, hUt⟩, hUtτ⟩ := hA σ hσ hc ψW hψW ν c hcorr hat tgt₀ tgt h₁ h₂ h τ
  obtain ⟨⟨Ul, hUl⟩, hUlι⟩ := hA σ hσ hc ψW hψW ν c hcorr hat low sub h₁ h₂ h ι
  obtain ⟨U'', hU'', hU''eq⟩ := hE lift hbase ψ μ hψμ X k hpar htemp hX hd σ hσ hc hlift ψW hψW
    ν c hcorr hat low tgt₀ h₁ h₂ h c₀ hc₀ Ul hUl
  have natq := hD σ hσ hc ψW ν h₁ h₂ h hat.rep hat.rep tgt₀.rep hat.action hat.twists β hβ
    tgt₀.action tgt₀.twists ext₀.q hβq M Ut hM hUt
  have hj₀β : ∀ x, j₀ (low.action x) = β (j₀ x) := fun x => by
    rw [← hext₀, ← hext₀, hβj]
  have natj := hD σ hσ hc ψW ν h₁ h₂ h hat.rep hat.rep tgt₀.rep hat.action hat.twists
    low.action low.twists β hβ j₀ hj₀β U'' M hU'' hM
  refine ⟨Normalized.ofLift M.toLinearMap c₀ hc₀ne ?_ ?_ ?_
    (MixedSign.normalizer_eventually_ne_zero lift ψ μ X k (swapRep (X k))) hc₀⟩
  · exact IsPairTwistedValue.twisted hM
  · intro x
    have h1 := hτ (M x)
    rw [natq x, ← hτ x, hUtτ Ut hUt] at h1
    exact τ.toLinearEquiv.injective h1
  · intro x
    change M (ext.j x) = c₀ • ext.j (sub.action x)
    rw [hj, hj, ← natj (ι x), hU''eq, map_smul, hUlι Ul hUl x]

/-- AGIKMS Proposition 4.5.2, the normalized side, from its inputs: realization of Arthur's
action on products of two rows (A), holomorphy on the middle term (B), the quotient of the
middle block (C), naturality in the second block (D), the change of normalization on the
submodule (E) and the single-block case. -/
theorem mixedNormalized_of_inputs (hA : MixedPairArthurStatement.{u,t,l})
    (hB : MixedMiddleHolomorphyStatement.{u,t,l}) (hC : MixedMiddleStructureStatement.{u,t,l})
    (hD : MixedPairNaturalityStatement.{u,l}) (hE : MixedPairRenormalizationStatement.{u,t,l})
    (hS : MixedNormalizedSingleStatement.{u,t,l}) : MixedNormalizedStatement.{u,t,l} := by
  intro p _ F E lift hbase ψ μ hψμ m d X k ε hpar htemp hX hd σ hσ hc hlift ψW hψW c hcorr
    tgt sub hat low base h₁ h₂ h h₃ h₀ j₀ ι ext hj
  obtain ⟨ν⟩ := Langlands.RankinSelberg.HighlyRamified.nonempty_selfDualHaar
    (E.asPadicField (p := p)) ψW
  obtain ⟨tgt₀, ext₀, hext₀⟩ := hC lift hbase ψ μ hψμ X k hpar htemp hX hd σ hσ hc hlift ψW
    hψW c hcorr tgt sub hat low base h₁ h₂ h h₃ h₀ j₀ ι ext hj
  obtain ⟨β, hβ, hβq, hβj⟩ := exists_middle_twist hS lift hbase ψ μ hψμ X k hpar hX hd σ hσ hc
    hlift ψW hψW c hcorr tgt₀ low base h₃ h₀ ext₀
  exact normalized_of_middle hA hB hD hE lift hbase ψ μ hψμ X k hpar htemp hX hd σ hσ hc hlift
    ψW hψW ν c hcorr tgt sub hat low base tgt₀ h₁ h₂ h h₃ h₀ j₀ ι ext hj ext₀ hext₀ β hβ hβq hβj

end MixedOperators

/-- The reduction of the normalized side of the mixed comparison to its inputs:
`mixedNormalized_of_inputs` with the naturality of the twisted normalized operators supplied
by `mixedPairNaturality`. -/
theorem mixedNormalizedReduction : MixedNormalizedReductionStatement.{u,t,l} :=
  fun hA hB hC hE hS =>
    MixedOperators.mixedNormalized_of_inputs hA hB hC mixedPairNaturality.{u,l} hE hS

end Langlands.Endoscopy.CoTempered
