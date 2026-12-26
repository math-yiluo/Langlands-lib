import Langlands.Endoscopy.CoTempered.MixedNormalizedEquiv

/-! # The twisted automorphism of the middle term of the single mixed block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

namespace MixedOperators

/-- Given `MixedNormalizedSingleStatement`, every extension of the swapped
single-block row `tgt₀` by the diagonal row `low` of a mixed block `X k`, with middle term
`Î₀ = base|det|^{-1/2} × base|det|^{1/2}`, carries a `θ`-twisted linear automorphism `β` of
`Î₀` (`θ` the pinned twist `glTwist σ`) that induces Arthur's action of `tgt₀` on the
quotient and restricts to Arthur's action of `low` on the submodule. -/
theorem exists_middle_twist (hS : MixedNormalizedSingleStatement.{u,t,l})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (hbase : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (hψμ : CommonClosureSpectral.IsSelfDual F E ψ μ)
    {m : ℕ} {d : Fin (m + 1) → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (k : Fin (m + 1)) {ε : ℂ}
    (hpar : ∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε)
    (hX : MixedOperators.Shape (X k)) (hd : ∀ j, 0 < d j)
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (hlift : σ = 1 ↔ lift = none) (ψW : AdditiveCharacter F E) (hψW : ∀ x, ψW (σ x) = ψW x)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p)))
    (hcorr : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
    (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
    (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
    (h₃ : 0 < ∑ _ : Fin 1, hX.e) (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
    (ext₀ : letI := (fieldData F E).topology
      MixedTransition.Extension low.rep.representation
        (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
        tgt₀.rep.representation) :
    letI := (fieldData F E).topology
    ∃ β : MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2) ≃ₗ[ℂ]
        MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2),
      (∀ g x, β ((MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2))
          (1 / 2)).representation g x) =
        (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2))
          (1 / 2)).representation (glTwist σ (∑ _ : Fin 1, d k) hσ g) (β x)) ∧
      (∀ x, ext₀.q (β x) = tgt₀.action (ext₀.q x)) ∧
      (∀ x, β (ext₀.j x) = ext₀.j (low.action x)) := by
  -- For a family over `Fin 1`, replacing the block at `0` by `diagonalA (X k)` gives the
  -- constant family `diagonalA (X k)`.
  have hfam : Function.update (fun j : Fin 1 => swapRep ((fun _ : Fin 1 => X k) j)) 0
      (diagonalA ((fun _ : Fin 1 => X k) 0)) = fun _ : Fin 1 => diagonalA (X k) := by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  -- The row `sub` of the statement: the row `low`, with its L-parameter read for the
  -- updated family.
  let sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
      (Function.update (fun j : Fin 1 => swapRep ((fun _ : Fin 1 => X k) j)) 0
        (diagonalA ((fun _ : Fin 1 => X k) 0))) :=
    { low with parameter := by rw [hfam]; exact low.parameter }
  obtain ⟨n⟩ := hS lift hbase ψ μ hψμ (fun _ : Fin 1 => X k) 0 (fun _ => hpar k) hX
    (fun _ => hd k) σ hσ hc hlift ψW hψW c hcorr tgt₀ sub base h₃ h₀ ext₀
  -- Both normalizers are empty products, so the ratio is `1`.
  have ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      MixedSign.normalizer lift ψ μ (fun _ : Fin 1 => X k) 0 (swapRep (X k)) z ≠ 0 :=
    Eventually.of_forall fun z => by
      rw [MixedSign.normalizer_fin_one]
      exact one_ne_zero
  have lim : ExtendsAtZero
      (fun z => MixedSign.normalizer lift ψ μ (fun _ : Fin 1 => X k) 0 (diagonalA (X k)) z /
        MixedSign.normalizer lift ψ μ (fun _ : Fin 1 => X k) 0 (swapRep (X k)) z) 1 :=
    ⟨fun _ => 1, analyticAt_const, rfl, Eventually.of_forall fun z => by
      simp only [MixedSign.normalizer_fin_one, div_one]⟩
  obtain ⟨β, -, htw, hq, hj⟩ := n.exists_equiv one_ne_zero ha lim
  exact ⟨β, htw, hq, fun x => (hj x).trans (one_smul ℂ _)⟩

end MixedOperators

end Langlands.Endoscopy.CoTempered
