import Langlands.Endoscopy.CoTempered.MixedPairLeviRows
import Langlands.Endoscopy.CoTempered.MixedPairStandard

/-! # Arthur's actions on row quotients and the Whittaker normalization of the Levi -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
open Langlands.Classification Whittaker Langlands.LocalFactor CommonClosure

universe u l

section RowLift

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

local notation "𝕋" => fieldData F E

/-- A twisted automorphism of a row standard module, fixing a nonzero Whittaker
functional, that lifts Arthur's action on an irreducible quotient `W` of the row through
any map `q` to a representation `J ≅ W`. -/
theorem exists_rowLift {ψ : AdditiveCharacter F E} {n : ℕ}
    {W : MixedSign.Space.{u,max u l} F E n} {act : W ≃ₗ[ℂ] W}
    (r : ArthurNormalized.{u,l} σ hσ ψ W act) (hn : 0 < n) (S : BlockShape n)
    (δ : NormalizedIntertwining.Blocks.{u, max u l} 𝕋 S) (v : Fin S.length → ℝ)
    (hirr : ∀ j, letI := (fieldData F E).topology; (δ j).representation.IsIrreducible)
    (htemp : ∀ j, letI := (fieldData F E).topology
      (fieldData F E).IsTempered (δ j).representation)
    (hv : StrictAnti v)
    (hW : letI := (fieldData F E).topology
      IsIrreducibleQuotient ((fieldData F E).twistedProductInduced S δ v).representation
        W.representation)
    {J : MixedSign.Space.{u,max u l} F E n}
    (q : letI := (fieldData F E).topology
      ((fieldData F E).twistedProductInduced S δ v).representation.IntertwiningMap
        J.representation)
    (φ : letI := (fieldData F E).topology; J.representation.Equiv W.representation) :
    letI := (fieldData F E).topology
    ∃ a : (fieldData F E).twistedProductInduced S δ v ≃ₗ[ℂ]
        (fieldData F E).twistedProductInduced S δ v,
      (∀ g x, a (((fieldData F E).twistedProductInduced S δ v).representation g x) =
        ((fieldData F E).twistedProductInduced S δ v).representation
          (glTwist σ n hσ g) (a x)) ∧
      (∃ Ω : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
        ((fieldData F E).twistedProductInduced S δ v).representation,
          Ω ≠ 0 ∧ ∀ x, Ω.val (a x) = Ω.val x) ∧
      ∀ x, φ (q (a x)) = act (φ (q x)) := by
  let := (fieldData F E).topology
  let e : (fieldData F E).TemperedLanglandsDatum.{max u l,u} n :=
    ⟨S, δ, hirr, htemp, v, hv⟩
  obtain ⟨Ψ⟩ := r.nonempty_equiv_standardModule hn e hW
  exact r.exists_lift (Z := (fieldData F E).twistedProductInduced S δ v) Ψ q φ

end RowLift

section Levi

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  {N : ℕ} {D : BlockShape N}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

set_option maxHeartbeats 1000000 in
/-- If the blocks `J₀ i` carry Arthur's normalizations of twisted automorphisms `act i` and
are irreducible quotients of the strict tempered row standard modules, and `φ i : J i ≅ J₀ i`,
then the conjugates `β i` of `act i` to `J i` define block equivalences with which the Levi
identification of the row quotients `q` is Whittaker normalized. -/
theorem exists_isNormalizedLeviQuotient (ψW : AdditiveCharacter F E)
    {S : BlockRefinement D} {δ : ∀ i, NormalizedIntertwining.Blocks.{u, max u l} 𝕋 (S i)}
    {v₀ : ∀ i, Fin (S i).length → ℝ} {J J₀ : NormalizedIntertwining.Blocks.{u, max u l} 𝕋 D}
    (q : TwistedGL.RowMaps 𝔼 D S δ v₀ J)
    {w : Equiv.Perm (Fin D.length)} (hw : ∀ i, (w⁻¹ i).rev = i)
    (hD : ∀ i, 0 < D.size i)
    (hirr : ∀ i j, letI := (fieldData F E).topology; (δ i j).representation.IsIrreducible)
    (htemp : ∀ i j, letI := (fieldData F E).topology
      (fieldData F E).IsTempered (δ i j).representation)
    (hv : ∀ i, StrictAnti (v₀ i))
    (hJ₀ : ∀ i, letI := (fieldData F E).topology
      IsIrreducibleQuotient (refinedBlocks 𝕋 D S δ v₀ i).representation (J₀ i).representation)
    (φ : ∀ i, letI := (fieldData F E).topology; (J i).representation.Equiv (J₀ i).representation)
    (act : ∀ i, J₀ i ≃ₗ[ℂ] J₀ i)
    (hact : ∀ i, letI := (fieldData F E).topology
      ∀ g x, act i ((J₀ i).representation g x) =
        (J₀ i).representation (glTwist σ (D.size i) hσ g) (act i x))
    (r : ∀ i, ArthurNormalized.{u,l} σ hσ ψW (J₀ i) (act i)) :
    ∃ (β : ∀ i, J i ≃ₗ[ℂ] J i) (hβ : ∀ i, letI := (fieldData F E).topology
        ∀ g x, β i ((J i).representation g x) =
          (J i).representation (glTwist σ (D.size i) hσ g) (β i x)),
      (∀ i x, φ i (β i x) = act i (φ i x)) ∧
      TwistedGL.IsNormalizedLeviQuotient.{u,l,u} 𝔼 (K := F.Carrier) σ hσ hc ψW D S δ v₀
        (twistedBlocks.{u,l} σ hσ hc J) J q w
        (fun i => twistEquiv.{u,l} σ hσ hc (J i) (β i) (hβ i)) := by
  let := (fieldData F E).topology
  have key := fun i => exists_rowLift.{u,l} (r i) (hD i) (S i) (δ i) (v₀ i) (hirr i) (htemp i)
    (hv i) (hJ₀ i) (q i) (φ i)
  choose a ha hΩ hlift using key
  choose Ω hΩ0 hΩa using hΩ
  let β : ∀ i, J i ≃ₗ[ℂ] J i := fun i =>
    (φ i).toLinearEquiv.trans ((act i).trans (φ i).symm.toLinearEquiv)
  have hβ : ∀ i, ∀ g x, β i ((J i).representation g x) =
      (J i).representation (glTwist σ (D.size i) hσ g) (β i x) := by
    intro i g x
    change (φ i).symm (act i (φ i ((J i).representation g x))) =
      (J i).representation (glTwist σ (D.size i) hσ g) ((φ i).symm (act i (φ i x)))
    exact (congrArg (fun z => (φ i).symm (act i z))
      ((φ i).toIntertwiningMap.isIntertwining _ _ g x)).trans
      ((congrArg (φ i).symm (hact i g (φ i x))).trans
        ((φ i).symm.toIntertwiningMap.isIntertwining _ _ _ _))
  refine ⟨β, hβ, fun i x => (φ i).apply_symm_apply _, ?_⟩
  exact isNormalizedLeviQuotient_of_rows.{u,l} σ hσ hc ψW q hw a ha Ω hΩ0 hΩa β hβ
    (fun i x => ((φ i).symm_apply_apply _).symm.trans (congrArg (φ i).symm (hlift i x)))

end Levi

end Langlands.Endoscopy.CoTempered.MixedOperators
