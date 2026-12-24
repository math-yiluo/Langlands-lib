import Langlands.Endoscopy.CoTempered.ArthurRowInputs
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Endoscopy.TwistedGL.StandardDescentProof
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Endoscopy.WhittakerNormalizationProof
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.LanglandsDatumRealization
import Langlands.Representation.Classification.LinkedSegmentJuxtaposedCase
import Langlands.Representation.Classification.RegularLanglandsDataUniquenessProof
import Langlands.Representation.Classification.RegularLanglandsExhaustionProof
import Langlands.Representation.Induction.HeterogeneousPairs
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.RankinSelberg.LanglandsLFactor

/-! # Arthur's normalization for twist-stable irreducible representations of GL -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators

open _root_.CategoryTheory GeneralLinear NormalizedIntertwining TwistedGL Whittaker
open Langlands.Classification Langlands.LocalFactor CommonClosure

universe u l

section Standard

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {k : Type u} [Field k]
  [Algebra k K.Carrier] (σ : K.Carrier ≃ₐ[k] K.Carrier) (hσ : σ * σ = 1)
  (hc : letI := K.canonicalTopologicalData.topology; Continuous σ) {N : ℕ}

include hc

local notation "𝕋" => K.canonicalTopologicalData

set_option maxHeartbeats 1200000 in
/-- Pullback by the pinned twist reverses the ordered blocks and negates the
reversed real exponents, leaving the module in the regular chamber. -/
private theorem pinned_standard (d : K.canonicalTopologicalData.TemperedLanglandsDatum.{max u l,u} N) :
    letI := (𝕋).topology
    ∃ e : K.canonicalTopologicalData.TemperedLanglandsDatum.{max u l,u} N,
      Nonempty (Representation.Equiv (d.standardModule.representation.comp (glTwist σ N hσ).toMonoidHom)
        e.standardModule.representation) := by
  let := (𝕋).topology
  let := isTopologicalRing (𝕋)
  let ρ := thetaBlocks K σ hσ hc d.shape d.blocks
  let s : Fin d.shape.reverse.length → ℝ := fun i => -d.exponent i.rev
  let e : K.canonicalTopologicalData.TemperedLanglandsDatum.{max u l,u} N := {
    shape := d.shape.reverse
    blocks := ρ
    irreducible := fun i => (isIrreducible_comp_continuousMulEquiv_iff _
      (glTwistContinuous σ (d.shape.size i.rev) hσ hc)).mpr (d.irreducible i.rev)
    tempered := fun i => (𝕋).isTempered_comp_continuousMulEquiv _
      (glTwistContinuous σ (d.shape.size i.rev) hσ hc) (d.tempered i.rev)
    exponent := s
    strictAnti := fun _ _ h => neg_lt_neg (d.strictAnti (Fin.rev_lt_rev.mpr h)) }
  obtain ⟨P⟩ := (pinnedPullback K σ hσ hc d.shape d.blocks (fun i => (d.exponent i : ℂ))).1
  have hs : thetaParameter (fun i => (d.exponent i : ℂ)) = fun i => (s i : ℂ) :=
    funext fun _ => (Complex.ofReal_neg _).symm
  let a := (yEquiv 𝕋 d.shape d.blocks d.exponent).precomp (glTwist σ N hσ).toMonoidHom
  let b := inducedCast 𝕋 (B := d.shape.reverse) rfl (HEq.refl ρ) (heq_of_eq hs)
  exact ⟨e, ⟨((a.trans P.equiv).trans b).trans (yEquiv 𝕋 d.shape.reverse ρ s).symm⟩⟩

set_option maxHeartbeats 1200000 in
/-- Stability of the irreducible quotient implies stability of its standard module. -/
private theorem stable_standard (hn : 0 < N)
    (d : K.canonicalTopologicalData.TemperedLanglandsDatum.{max u l,u} N)
    (π : letI := (𝕋).topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear N K.Carrier))
    (hd : d.IsLanglandsQuotient π)
    (hπ : letI := (𝕋).topology
      Nonempty (π.representation.Equiv (π.representation.comp (glTwist σ N hσ).toMonoidHom))) :
    letI := (𝕋).topology
    Nonempty (d.standardModule.representation.Equiv
      (d.standardModule.representation.comp (glTwist σ N hσ).toMonoidHom)) := by
  let := (𝕋).topology
  let θ := (glTwist σ N hσ).toMonoidHom
  obtain ⟨e, ⟨i⟩⟩ := pinned_standard K σ hσ hc d
  obtain ⟨S⟩ := hπ
  have he : e.IsLanglandsQuotient π := by
    obtain ⟨hirr, q, hq⟩ := hd
    let q' : Representation.IntertwiningMap (d.standardModule.representation.comp θ)
        (π.representation.comp θ) :=
      ⟨q.toLinearMap, fun g => q.isIntertwining' (θ g)⟩
    exact IsIrreducibleQuotient.of_equiv i
      ⟨hirr, S.symm.toIntertwiningMap.comp q', S.symm.surjective.comp hq⟩
  obtain ⟨a, h, hb⟩ := glRegularLanglandsDataUniqueness.{u,l} p K 𝕋 N hn d e π π hd he ⟨Iso.refl π⟩
  obtain ⟨f⟩ := d.nonempty_standardModule_iso_of_matching e a h hb
  exact ⟨(SmoothRep.equivOfIso f).trans i.symm⟩

end Standard

set_option maxHeartbeats 1200000 in
/-- A standard induction with the smaller block carriers inherits scalar
endomorphisms through the isomorphism of the two standard modules. -/
private theorem scalar_standard {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}
    {T : K.TopologicalData} {N : ℕ} (hn : 0 < N)
    (d : T.TemperedLanglandsDatum.{max u l,u} N)
    (J : letI := T.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear N K.Carrier))
    (e : letI := T.topology; J.representation.Equiv d.standardModule.representation) :
    letI := T.topology
    ∀ A : J ≃ₗ[ℂ] J, (∀ g x, A (J.representation g x) = J.representation g (A x)) →
      ∃ a : ℂ, ∀ x, A x = a • x := by
  let := T.topology
  intro A hA
  let f : J.representation.IntertwiningMap J.representation :=
    ⟨A.toLinearMap, fun g => LinearMap.ext (hA g)⟩
  obtain ⟨a, ha, -⟩ := StandardEndomorphism.scalar_standardModule.{u,l} T hn d
    (e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap))
  refine ⟨a, fun x => ?_⟩
  apply e.injective
  have h : e (A (e.symm (e x))) = a • e x := ha (e x)
  rw [Representation.Equiv.symm_apply_apply] at h
  rw [map_smul]
  exact h

set_option maxHeartbeats 2000000 in
/-- A twist-stable irreducible admits Arthur's normalization at any invariant
nontrivial unitary additive character. -/
theorem exists_arthurNormalized {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (ψ : AdditiveCharacter F E) (hψ : ∀ x, ψ (σ x) = ψ x) {N : ℕ} (hn : 0 < N)
    (π : MixedSign.Space.{u,max u l} F E N)
    (hirr : letI := (fieldData F E).topology; π.representation.IsIrreducible)
    (hπ : letI := (fieldData F E).topology
      Nonempty (π.representation.Equiv (π.representation.comp (glTwist σ N hσ).toMonoidHom))) :
    letI := (fieldData F E).topology
    ∃ A : π ≃ₗ[ℂ] π,
      (∀ g x, A (π.representation g x) = π.representation (glTwist σ N hσ g) (A x)) ∧
      Nonempty (ArthurNormalized.{u,l} σ hσ ψ π A) := by
  let K := E.asPadicField (p := p)
  let T := fieldData F E
  let := T.topology
  have hadm := (CuspidalSupport.cuspidalEmbedding K T N π hirr).1
  obtain ⟨d, hd⟩ := glRegularLanglandsExhaustion.{u,l} p K T N hn π hirr hadm
  have hqπ :=
    PadicField.TopologicalData.TemperedLanglandsDatum.IsLanglandsHead.isLanglandsQuotient d hd
  obtain ⟨S⟩ := stable_standard K σ hσ hc hn d π hqπ hπ
  obtain ⟨b, -, -, ⟨i⟩⟩ := d.exists_realization.{u,max u l,l}
  let J := standardModule (F := F) (E := E) b.shape b.blocks b.exponent
  let e : J.representation.Equiv d.standardModule.representation :=
    (i.trans (yEquiv T b.shape b.blocks b.exponent)).symm
  let θ := glTwist σ N hσ
  let U := (e.trans S).trans (e.symm.precomp θ.toMonoidHom)
  have head : IsIrreducibleHead J.representation π.representation :=
    IsIrreducibleHead.of_equiv e.symm hd
  obtain ⟨q, hq, -⟩ := head.2
  have hs : IsStandardProjection q :=
    ⟨QuotientHom.IntertwiningMap.ne_zero_of_surjective hirr q hq, hq, head,
      exists_smul_eq_of_isIrreducibleHead head hadm q hq⟩
  obtain ⟨Ω, hΩ, hline⟩ := temperedInductionWhittaker.{u,l} K ψ hn b.shape b.blocks
    (fun j => (b.exponent j : ℂ)) (fun j => ⟨b.irreducible j, b.tempered j⟩)
  have hcψ : ∀ x, ψ.complex (σ x) = ψ.complex x := by
    intro x
    simp only [HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply, hψ]
  obtain ⟨W, hW, -⟩ := whittakerNormalization θ (glTwist_involutive σ N hσ) J.representation
    (upperUnipotent N E.field) (entrywiseCharacter ψ.complex N)
    (fun g => ⟨upperTwist σ hσ N g, rfl, entrywiseCharacter_upperTwist σ hσ ψ.complex hcψ g⟩)
    Ω hΩ hline U.toLinearEquiv
    (Representation.IntertwiningMap.isIntertwining _ _ U.toIntertwiningMap)
    (scalar_standard hn d J e)
  obtain ⟨A, hA, -⟩ := (standardDescent W hW q hs).1
  exact ⟨A, hA.2.1, ⟨⟨b.shape, b.blocks, b.exponent, b.irreducible, b.tempered, b.strictAnti,
    q, hs, Ω, W, hA.2.2 q⟩⟩⟩

end Langlands.Endoscopy.CoTempered.MixedOperators

namespace Langlands.Endoscopy.CoTempered

open Langlands.LocalFactor CommonClosure

universe u l

/-- Arthur's action on an irreducible representation stable under the pinned twist. -/
theorem twistStableNormalization : TwistStableNormalizationStatement.{u,l} := by
  intro p hp F E σ hσ hc ψ hψ N hn π hirr hstable
  obtain ⟨S, hS⟩ := hstable
  let := (fieldData F E).topology
  apply MixedOperators.exists_arthurNormalized.{u,l} σ hσ hc ψ hψ hn π hirr
  exact ⟨Representation.Equiv.mk S (fun g => LinearMap.ext (hS g))⟩

end Langlands.Endoscopy.CoTempered
