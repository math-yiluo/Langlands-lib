import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Langlands.BaseChange.TwistedCharacter.CharacterTwistMultiplicityOne

/-! # Twisted traces supported on a single constituent -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory HarmonicAnalysis MeasureTheory SmoothRep
open SmoothRep.IrreducibleGrothendieckProof

universe uG uV

private theorem nonempty_twistEquiv_of_ne_zero {G : Type uG} [Group G] [TopologicalSpace G]
    (χ : G →* ℂˣ)
    (D : SmoothRep.{0, uG, uV} ℂ G) (hD : D.IsIrreducible)
    (A : Module.End ℂ D) (hne : A ≠ 0)
    (hA : ∀ g, D.representation g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ D.representation g)) :
    Nonempty (D.representation.Equiv (twist χ D.representation)) := by
  have : D.representation.IsIrreducible := hD
  let e := LinearEquiv.ofBijective A
    (bijective_of_character_twisted (fun g => (χ g : ℂ)) (fun g => (χ g).ne_zero) A hne hA)
  let q : (twist χ D.representation).Equiv D.representation :=
    Representation.Equiv.mk e (fun g => LinearMap.ext fun x => by
      change A ((χ g : ℂ) • D.representation g x) = D.representation g (A x)
      rw [map_smul]
      exact (LinearMap.congr_fun (hA g) x).symm)
  exact ⟨q.symm⟩

section

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (χ : G →* ℂˣ) (B : SmoothRep.{0, uG, uV} ℂ G) (hB : B.IsAdmissible) (hfin : B.HasFiniteLength)
  (T : Module.End ℂ B)

include hfin in
/-- In the absence of twist-fixed irreducible subquotients, every twisted trace vanishes. -/
theorem twistedDistribution_eq_zero_of_no_twistFixedSubquotient
    (hT : ∀ g, B.representation g ∘ₗ T = (χ g : ℂ) • (T ∘ₗ B.representation g))
    (hfree : ∀ D : SmoothRep.{0, uG, uV} ℂ G, D.IsIrreducible → IsSubquotient D B →
      IsEmpty (D.representation.Equiv (twist χ D.representation))) :
    twistedDistribution μ B.representation hB T = 0 := by
  apply (Submodule.mem_bot ℂ).mp
  apply twistedDistribution_mem_of_finiteLength_character μ
    (fun g => (χ g : ℂ)) (fun g => (χ g).ne_zero) ⊥ B hB hfin T hT
  intro D hD hirr hsub A hA
  have hzero : A = 0 := by
    by_contra hne
    obtain ⟨q⟩ := nonempty_twistEquiv_of_ne_zero χ D hirr A hne hA
    exact (hfree D hirr hsub).false q
  subst A
  have he : twistedDistribution μ D.representation hD 0 = 0 :=
    twistedDistribution_zero μ D.representation hD
  exact he.symm ▸ Submodule.zero_mem _

/-- Restriction to a stable subrepresentation preserves the twisted distribution
if every twist-fixed irreducible constituent is equivalent to that subrepresentation
and occurs with multiplicity one. -/
def TwistFixedConstituentTraceStatement : Prop :=
  B.HasFiniteLength →
  (∀ g, B.representation g ∘ₗ T = (χ g : ℂ) • (T ∘ₗ B.representation g)) →
  ∀
    (S : Subrepresentation B.representation) (hS : ∀ x ∈ S.toSubmodule, T x ∈ S.toSubmodule),
    (∀ D : SmoothRep.{0, uG, uV} ℂ G, D.IsIrreducible → IsSubquotient D B →
      Nonempty (D.representation.Equiv (twist χ D.representation)) →
      Nonempty (D.representation.Equiv (B.subrepresentation S).representation) ∧
        HasJordanHolderMultiplicity B.obj D.obj 1) →
    ∃ hU : (B.subrepresentation S).IsAdmissible,
      twistedDistribution μ B.representation hB T =
        twistedDistribution μ (B.subrepresentation S).representation hU
          (subrepresentationRestrictEnd S T hS)

set_option maxHeartbeats 1500000 in
theorem twistFixedConstituentTrace : TwistFixedConstituentTraceStatement μ χ B hB T := by
  intro hfin hT S hS hfixed
  let U := B.subrepresentation S
  let Q := B.quotient S
  have hUfin : U.HasFiniteLength := smoothSubrepresentation_hasFiniteLength hfin S
  have hQfin : Q.HasFiniteLength := smoothQuotient_hasFiniteLength hfin S
  let i := SmoothRep.hom (B.subtype S)
  let q := SmoothRep.hom (B.mkQ S)
  have hseq : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hcofinal (K : OpenSubgroup G) :
      ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K := by
    obtain ⟨L, hLK, hL, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ K
    exact ⟨L, hL, hLK⟩
  obtain ⟨hU, hQ⟩ := (isAdmissible_iff_of_shortExact hcofinal i q
    (B.subtype_injective S) (B.mkQ_surjective S) hseq B.isSmooth).mp hB
  let TQ := quotientDescendEnd S T hS
  have hQzero : twistedDistribution μ Q.representation hQ TQ = 0 := by
    apply twistedDistribution_eq_zero_of_no_twistFixedSubquotient μ χ Q hQ hQfin TQ
      (quotientDescendEnd_twisted (hS := hS) (fun g => (χ g : ℂ)) hT)
    intro D hD hDQ
    refine ⟨fun f => ?_⟩
    obtain ⟨⟨a⟩, hmult⟩ := hfixed D hD
      (smoothIsSubquotient_trans hDQ (quotient_isSubquotient B S)) ⟨f⟩
    have hDU : IsSubquotient D U := isSubquotient_iff_exists.mpr
      ⟨U, 𝟙 U, SmoothRep.ofHom a.symm.toIntertwiningMap,
        fun _ _ h => h, a.symm.toLinearEquiv.surjective⟩
    have hUpos := (compositionMultiplicity_pos_iff_isSubquotient ⟨U, hUfin⟩ D hD).mpr hDU
    have hQpos := (compositionMultiplicity_pos_iff_isSubquotient ⟨Q, hQfin⟩ D hD).mpr hDQ
    have heq := (compositionMultiplicity_witness ⟨B, hfin⟩ D).unique hmult
    have hadd := compositionMultiplicity_eq_subrepresentation_add_quotient B hfin S D hD
    change compositionMultiplicity ⟨B, hfin⟩ D =
      compositionMultiplicity ⟨U, hUfin⟩ D + compositionMultiplicity ⟨Q, hQfin⟩ D at hadd
    omega
  refine ⟨hU, ?_⟩
  rw [twistedDistribution_shortExact μ hU hB hQ i q (B.subtype_injective S)
    (B.mkQ_surjective S) hseq (subrepresentationRestrictEnd S T hS) T TQ
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl), hQzero, add_zero]

end

end Langlands.BaseChange
