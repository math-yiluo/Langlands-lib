import Langlands.BaseChange.RegularNormTraceNonvanishingStatement
import Langlands.BaseChange.CharacterLocalIntegrabilityStatement
import Langlands.BaseChange.ConcordanceConjugation
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.NearIdentityConcordance
import Langlands.BaseChange.NormNeighbourhood
import Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction
import Langlands.Representation.Character.SeparationProof
import Langlands.Topology.CompactOpen.NeighborhoodBasis

/-!
# Nonzero ordinary traces on regularly supported norm tests from local integrability

The character of an irreducible admissible representation `π` of `GL_n(F)`, for a
nonarchimedean local field `F` of characteristic zero, is nonzero on some Schwartz–Bruhat
function that is supported in the regular semisimple set and in a neighbourhood of `1`
consisting of norms from a cyclic `F`-algebra `E`, provided the character is represented by a
locally integrable function that is locally constant near regular semisimple elements:
`RegularNormTraceNonvanishingFromLocalIntegrabilityStatement` states that
`CharacterLocalIntegrabilityStatement` implies `RegularNormTraceNonvanishingStatement`, and
`regularNormTraceNonvanishingFromLocalIntegrability` proves it (Harish-Chandra 1999,
Theorem 16.3; Henniart–Lemaire 2011, II.6.7). This module does not prove
`CharacterLocalIntegrabilityStatement`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Filter MeasureTheory HarmonicAnalysis JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV

/-- Local integrability of the characters of `GL_n(F)`, with local constancy near regular
semisimple elements (Harish-Chandra 1999, Theorem 16.3), implies that the character of every
irreducible admissible representation is nonzero on some Schwartz–Bruhat function supported in
the regular semisimple set, with orbital integrals vanishing at the regular semisimple non-norms
and with norm determinants on its support. The universes `u` of the local field and `uV` of the
representation space agree in the premise and the conclusion; the universe `v` of the cyclic
algebra occurs only in the conclusion. -/
def RegularNormTraceNonvanishingFromLocalIntegrabilityStatement : Prop :=
  CharacterLocalIntegrabilityStatement.{u, uV} →
    RegularNormTraceNonvanishingStatement.{u, v, uV}

/-- Proof of `RegularNormTraceNonvanishingFromLocalIntegrabilityStatement`. A compact open
subgroup `J` inside a neighbourhood of `1` of norms fixes a nonzero vector, so the trace on its
normalized indicator is `dim V^J ≠ 0`; the singular set is null, so the character function is
nonzero at a regular semisimple point of `J`, where it is locally constant; the indicator of a
small compact open neighbourhood of that point inside `J` and the regular set has nonzero trace,
its support consists of norms, and its determinants are norms. -/
theorem regularNormTraceNonvanishingFromLocalIntegrability :
    RegularNormTraceNonvanishingFromLocalIntegrabilityStatement.{u, v, uV} := by
  intro h
  unfold RegularNormTraceNonvanishingStatement
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hcyc _
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_nonarchimedean F n
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro V _ _ π hπ hirr μ _
  obtain ⟨U, hU, hUnorm⟩ := ((normNeighbourhood F n).2 E σ l hcyc).1
  have : Nontrivial V := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨z, hz⟩ := exists_ne (0 : V)
  obtain ⟨H, hH⟩ := hπ.1 z
  obtain ⟨J, hJc, hJ⟩ := compactOpenSubgroupBasis (GeneralLinear n F)
    (U ∩ (H : Set (GeneralLinear n F))) (inter_mem hU H.mem_nhds_one)
  have hzJ : z ∈ fixedVectors π J.toSubgroup := fun g => hH ⟨g, (hJ g.property).2⟩
  have : Nontrivial (fixedVectors π J.toSubgroup) :=
    ⟨⟨⟨z, hzJ⟩, 0, fun h => hz (congrArg Subtype.val h)⟩⟩
  let _ := Hecke.cornerModule μ π hπ.1 J hJc
  have := Hecke.cornerModule_isScalarTower μ π hπ.1 J hJc
  have := hπ.2 J
  let e : SchwartzBruhat (GeneralLinear n F) := Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ J hJc 1)
  have he : Character.distribution μ π hπ e ≠ 0 := by
    dsimp only [e]
    rw [CharacterSeparation.distribution_corner]
    have hid : Hecke.cornerAction μ π hπ.1 J hJc 1 = LinearMap.id := by
      change DistribSMul.toLinearMap ℂ (fixedVectors π J.toSubgroup)
        (1 : Hecke.HeckeAlgebra.Corner μ J hJc) = LinearMap.id
      ext x
      simp
    rw [hid, LinearMap.trace_id]
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := fixedVectors π J.toSubgroup)).ne'
  obtain ⟨Θ, hΘ, hloc⟩ := h F n π hπ hirr
  obtain ⟨hRopen, hRnull⟩ := regularSemisimpleOpenConull F n
  have hR : ∀ᵐ x ∂μ, IsRegularSemisimple x := ae_iff.2 (hRnull μ)
  have hex : ∃ x ∈ (J : Set (GeneralLinear n F)), IsRegularSemisimple x ∧ Θ x ≠ 0 := by
    by_contra hnone
    apply he
    rw [(hΘ μ).2 e]
    apply integral_eq_zero_of_ae
    filter_upwards [hR] with x hxr
    by_cases hxJ : x ∈ J
    · have hx : Θ x = 0 := by
        by_contra hx
        exact hnone ⟨x, hxJ, hxr, hx⟩
      simp [hx]
    · have he0 : e x = 0 := by
        change Hecke.HeckeAlgebra.normalizedIndicator μ J hJc x = 0
        simp [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hxJ]
      simp [he0]
  obtain ⟨x, hxJ, hxreg, hxΘ⟩ := hex
  obtain ⟨f, hf, hfne⟩ := exists_support_subset_ne_zero_of_hasLocalValue
    ((hΘ.hasCharacterValue (hloc x hxreg)) μ) hxΘ (hRopen.inter J.isOpen) ⟨hxreg, hxJ⟩
  have hfnorm : ∀ g, f g ≠ 0 → IsNorm σ l g := fun g hg => hUnorm g (hJ (hf hg).2).1
  refine ⟨f, fun g hg => (hf hg).1, ?_, ?_, hfne⟩
  · intro γ _ hnon μγ _ _ νγ _
    refine twistedOrbitalIntegral_eq_zero_of_forall _ _ _ fun y => ?_
    by_contra hy
    exact hnon ((isNorm_conj_iff hcyc.pow_eq_one y γ).1 (hfnorm _ hy))
  · intro g hg
    obtain ⟨δ, hδ⟩ := hfnorm g hg
    exact ⟨GeneralLinear.determinant δ, hδ.norm_determinant_units_eq hcyc⟩

end Langlands.BaseChange
