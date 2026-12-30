import Langlands.Endoscopy.CoTempered.MixedPairStandard
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof

/-! # Arthur's descent from an induced representation with tempered blocks -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
open Langlands.Classification Whittaker Langlands.LocalFactor CommonClosure

universe u l

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
  {n : ℕ} {W : MixedSign.Space.{u,max u l} F E n} {act : W ≃ₗ[ℂ] W}

local notation "𝕋" => fieldData F E

set_option maxHeartbeats 1000000 in
/-- Let `I` be induced from irreducible tempered blocks with weakly decreasing real parts of
the parameters, and let `d : I → Y` be surjective with `Y ≅ W` irreducible. An automorphism
`A` of `Y` that is Arthur's descent for every Whittaker-normalized twist of `I` is Arthur's
action of `W` carried along `κ : Y ≅ W`. -/
theorem eq_of_isArthurDescent_induced (r : ArthurNormalized.{u,l} σ hσ ψ W act) (hn : 0 < n)
    (hW : letI := (fieldData F E).topology; W.representation.IsIrreducible)
    {D : BlockShape n} (π : NormalizedIntertwining.Blocks.{u, max u l} 𝕋 D) (s : Fin D.length → ℂ)
    (hπ : ∀ i, letI := (fieldData F E).topology
      (π i).representation.IsIrreducible ∧ (fieldData F E).IsTempered (π i).representation)
    (hs : Antitone fun i => (s i).re)
    {Z : Type (max u l)} [AddCommGroup Z] [Module ℂ Z]
    {Y : Representation ℂ (GeneralLinear n E.field) Z}
    (d : letI := (fieldData F E).topology; (induced 𝕋 D π s).representation.IntertwiningMap Y)
    (hd : Function.Surjective d)
    (κ : letI := (fieldData F E).topology; Y.Equiv W.representation) (A : Z ≃ₗ[ℂ] Z)
    (hA : letI := (fieldData F E).topology
      ∀ (Ω : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
        (induced 𝕋 D π s).representation)
      (T : WhittakerTwist (glTwist σ n hσ) (induced 𝕋 D π s).representation Ω),
        TwistedGL.IsArthurDescent Y T A) :
    ∀ y, κ (A y) = act (κ y) := by
  let := (fieldData F E).topology
  obtain ⟨e, ⟨i⟩⟩ := TwistedGL.StandardEndomorphism.exists_standardModule_iso.{u,l}
    (fieldData F E) hn D π s hπ hs
  let ei := SmoothRep.equivOfIso i
  have he : e.IsLanglandsQuotient W := by
    refine ⟨hW, (κ.toIntertwiningMap.comp d).comp ei.symm.toIntertwiningMap, fun w => ?_⟩
    obtain ⟨z, hz⟩ := hd (κ.symm w)
    refine ⟨ei z, ?_⟩
    change κ (d (ei.symm (ei z))) = w
    rw [ei.symm_apply_apply, hz, κ.apply_symm_apply]
  obtain ⟨Ψ⟩ := r.nonempty_equiv_standardModule hn e he
  exact r.eq_of_isArthurDescent (SmoothRep.equivOfIso (i ≪≫ (SmoothRep.mkIso Ψ).symm)) κ A hA

end Langlands.Endoscopy.CoTempered.MixedOperators.ArthurNormalized
