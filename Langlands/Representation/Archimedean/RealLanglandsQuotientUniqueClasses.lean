import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueLeading
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueSeparation

/-! # The dual quotients of corresponding Levi classes -/

noncomputable section

open Finset
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealLanglandsDominance

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealLeviDuality RealLeviPairing RealLeviDensity RealTieClasses RealStrictCharacterLanglandsQuotient

variable {c : ℕ} {s : Fin c → ℕ} {dss ess : Fin c → List RealBlock}

private theorem class_properties (hs : sz dss = s)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j, realBlockExponent y < realBlockExponent x) :
    realRank (flat dss) = (∑ i, s i) ∧
      (∀ p q : Fin (∑ i, s i), p ≤ q →
        realPositionBlockExponent (flat dss) q ≤ realPositionBlockExponent (flat dss) p) ∧
      (∀ p q : Fin (∑ i, s i), cls s p < cls s q →
        realPositionBlockExponent (flat dss) q < realPositionBlockExponent (flat dss) p) ∧
      (∀ i, IsIrreducibleGKModule (zRep (s i) (cl dss i)) (zLie (s i) (cl dss i))) ∧
      scaleExponent s (fun l => (GramFormula.realPositionExponent (flat dss) l).re) =
        scaleExponent s (realPositionBlockExponent (flat dss)) := by
  subst s
  exact ⟨realRank_flat dss, anti_of_tieClasses heq hlt, strict_of_tieClasses hlt,
    fun i => (hyp_z (sz dss i) (cl dss i) (realRank_cl dss i)
      (irreducible_cl realTemperedStandardIrreducible heq i)).irreducible,
    scaleExponent_re_flat dss⟩

private theorem exists_leading_witness (hs : sz dss = s)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j, realBlockExponent y < realBlockExponent x)
    {W : Submodule ℂ (StdSpace (∑ i, s i) (flat dss))}
    (hW : IsGKSubmodule (realStandardRep (∑ i, s i) (flat dss))
      (realStandardLie (∑ i, s i) (flat dss)) W) (hne : W ≠ ⊤) :
    ∃ (z : DualSpace (∑ i, s i) (flat dss)) (h : StdSpace (∑ i, s i) (flat dss)),
      z ∈ annW W ∧ theta (sz := s) (slots (flat dss) (∑ i, s i)) z h ≠ 0 := by
  subst s
  exact realStandardLeviWitness c dss heq hlt W hW hne

universe uV

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (∑ i, s i)) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin (∑ i, s i)) (Fin (∑ i, s i)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {A : StdSpace (∑ i, s i) (flat dss) →ₗ[ℂ] V}
  {B : StdSpace (∑ i, s i) (flat ess) →ₗ[ℂ] V}

/-- A common standard quotient with aligned real position exponents determines the
dual quotient of each shifted Levi class up to compact and Lie equivariance. -/
theorem classDualEquiv_of_common_quotient (hsD : sz dss = s) (hsE : sz ess = s)
    (heqD : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (heqE : ∀ i, ∀ x ∈ ess i, ∀ y ∈ ess i, realBlockExponent x = realBlockExponent y)
    (hltD : ∀ i j, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j, realBlockExponent y < realBlockExponent x)
    (hltE : ∀ i j, i < j → ∀ x ∈ ess i, ∀ y ∈ ess j, realBlockExponent y < realBlockExponent x)
    (hpos : ∀ l < ∑ i, s i, realPositionBlockExponent (flat dss) l =
      realPositionBlockExponent (flat ess) l)
    (hirr : IsIrreducibleGKModule ρ π)
    (hA0 : A ≠ 0) (hA : IsRealStandardIntertwiner _ ρ π (flat dss) A)
    (hB0 : B ≠ 0) (hB : IsRealStandardIntertwiner _ ρ π (flat ess) B) (i : Fin c) :
    ∃ e : Zq (s i) (cl dss i) ≃ₗ[ℂ] Zq (s i) (cl ess i),
      (∀ k v, e (zRep (s i) (cl dss i) k v) = zRep (s i) (cl ess i) k (e v)) ∧
      ∀ Y v, e (zLie (s i) (cl dss i) Y v) = zLie (s i) (cl ess i) Y (e v) := by
  classical
  obtain ⟨hRankD, hantiD, hstrictD, hirrD, hscaleD⟩ := class_properties hsD heqD hltD
  obtain ⟨hRankE, hantiE, hstrictE, hirrE, hscaleE⟩ := class_properties hsE heqE hltE
  have hscale : scaleExponent s (fun l => (GramFormula.realPositionExponent (flat dss) l).re) =
      scaleExponent s (fun l => (GramFormula.realPositionExponent (flat ess) l).re) := by
    rw [hscaleD, hscaleE]
    unfold scaleExponent
    exact Finset.sum_congr rfl fun p _ => by rw [hpos p p.2]
  obtain ⟨z, h, hz, hnonzero⟩ := exists_leading_witness hsE heqE hltE hB.isGKSubmodule_ker
    (fun hker => hB0 (LinearMap.ker_eq_top.mp hker))
  obtain ⟨u, hu⟩ := exists_quotientDualRelated hA hB (hB.surjective hirr hB0) hz
  obtain ⟨w, hw⟩ := hA.surjective hirr hA0 (B h)
  obtain ⟨_, _, v, hv⟩ := exists_classProductForm hsD u
  obtain ⟨_, _, v', hv'⟩ := exists_classProductForm hsE z
  by_contra hne
  obtain ⟨b, hbD, hbE⟩ := GKModuleDensity.exists_separating_word (hirrD i) (hirrE i) hne
    (fun a => (nullSpace (s i) (cl dss i)).mkQ (v a i))
    (fun a => (nullSpace (s i) (cl ess i)).mkQ (v' a i))
  have hmc := matrixCoefficient_eq_of_quotientDualRelated hA hB (related_class_lift s i hA hB hu b) hw
  have hzero := theta_eq_zero_iff_of_mc hRankD hRankE hantiD hantiE hstrictD hstrictE hscale hmc
  have hD := theta_classLift_eq hsD w hv i b 0 (fun a => by simpa only [zero_smul] using hbD a)
  have hE := theta_classLift_eq hsE h hv' i b 1 (fun a => by simpa only [one_smul] using hbE a)
  simp only [zero_smul, Submodule.coe_zero, theta_zero_dual] at hD
  simp only [one_smul] at hE
  exact hnonzero (hE.symm.trans (hzero.mp hD))

end Langlands.Archimedean.RealLanglandsDominance
