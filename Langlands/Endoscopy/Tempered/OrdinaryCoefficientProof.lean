import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Langlands.Endoscopy.Tempered.LatticeTestProof
import Langlands.Endoscopy.Tempered.OrbitCellProof
import Langlands.Endoscopy.Generic.CompactTraceProof

/-! # Extraction of an ordinary Whittaker coefficient from a local germ -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open Langlands.Endoscopy.Generic (indicator compactTrace)

universe g i v y o k f r

/-- Evaluate the ordinary character on a compact type and on its lattice
test to identify the selected regular coefficient with Whittaker multiplicity. -/
theorem ordinaryCoefficient : OrdinaryCoefficientStatement.{g,i,v,y,o,k,f,r} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ μ _ _ _ _ I π O _ D e
    r₀ x U χ h0 _ hgerm hreg hlow hsr hsl hlatt hm a
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := t2Space_of_finiteDimensional F Y
  obtain ⟨V, hv, hg⟩ := hgerm a
  obtain ⟨C, L, t, ha, hst, ho, hc, ht, hp, hphase⟩ := hlatt

  have htrace := compactTrace μ (π.rep a) (π.adm a) U χ C (1 : Module.End ℂ (π.V a)) 1
    ha hst (hm a) (by intro ℓ v; simp) (Eventually.of_forall fun _ _ hw => hw)
  rw [BaseChange.twistedDistribution_one] at htrace

  -- Choose bounds for all the unwanted terms of this finite expansion.
  obtain ⟨hsmall, hone, hzero⟩ := orbitCell ψ hs hn G x (D.regular r₀) D.dim L t
    ho hc ht (hreg r₀) hp
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let S (n : ℕ) := dualCell hB (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • x)
  have hother : ∀ᶠ n in atTop, ∀ b : {r : O // r ≠ r₀}, ∀ φ : SchwartzBruhat Y,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → D.regular b.val φ = 0 :=
    eventually_all.mpr fun b => hzero _ _ (hreg b.val) (hsr _ b.property)
  have hlower : ∀ᶠ n in atTop, ∀ j, ∀ φ : SchwartzBruhat Y,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → D.lower j φ = 0 :=
    eventually_all.mpr fun j => hzero _ _ (hlow j) (hsl j)

  suffices h : ∀ᶠ _n : ℕ in atTop, D.coeff a r₀ =
      indicator (Nontrivial (functionals U χ (π.rep a))) from eventually_const.mp h
  filter_upwards [htrace, hsmall _ (inter_mem hv (e.open_source.mem_nhds h0)),
    hphase, hone, hother, hlower] with n htr hsub hph hselected hrest hlowZero
  obtain ⟨hopen, hcomp, hsub⟩ := hsub
  obtain ⟨g, hph⟩ := hph
  have hsrc := hsub.trans Set.inter_subset_right
  obtain ⟨φ, b, hφ, hb, hbe, hft, heq⟩ := latticeTest.{g,y,r} dY.measure hB e
    (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • x) _ hopen hcomp hsrc hph
  have hchart : InChart e φ b := by
    refine ⟨hφ.trans hsrc, ?_, hbe⟩
    intro u hu
    obtain ⟨y, hy, rfl⟩ := hb hu
    exact e.map_source (hsrc hy)

  -- Compare the compact trace with the expansion on the transported test.
  have hinv := Character.distribution_isConjugationInvariant μ (π.rep a) (π.adm a)
  have htst := heq _ hinv
  rw [(Distribution.isConjugationInvariant_iff _).mp hinv, htr,
    hg φ b (hφ.trans (hsub.trans Set.inter_subset_left)) hchart] at htst
  let T := pairingFourierSB ψ hs hn dY
  have hf : ∀ y, T φ y = ActionOrbital.unitTest (S n) y := hft
  have hr : (∑ r, D.coeff a r * D.regular r (T φ)) = D.coeff a r₀ := by
    rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ _), hselected _ hf, mul_one]
    intro r _ hr
    rw [hrest ⟨r, hr⟩ _ hf, mul_zero]
  have hl : (∑ j, D.lowerCoeff a j * D.lower j (T φ)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hlowZero j _ hf, mul_zero]
  rw [hr, hl, add_zero] at htst
  exact htst.symm

end Langlands.Endoscopy.Tempered
