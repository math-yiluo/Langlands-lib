import Langlands.Global.GeneralLinearResidualHeightTwist

/-! # Norm twists of the detecting cuspidal blocks -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

open Filter CuspidalPairFunctionalEquation
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
local notation "N" => (a + 1)

/-- The translate span contains a nonzero continuous eigenfunction along the projected
block directions, with exponents in the norm twist convention. -/
def HasDatumHeightExponent {r : ℕ} (D : Fin r → ℕ) (f : (Fin r → ℝ) → ℂ) (s : Fin r → ℂ) : Prop :=
  ∃ g ∈ heightTranslateSpan f, Continuous g ∧ g ≠ 0 ∧
    ∀ i (t : ℝ) x, g (x + t • cuspidalDatumCentreProjection D (Pi.single i 1)) =
      Complex.exp (-(s i) * t) * g x

private theorem val_map_sum {α β : Type*} (t : Finset α) (f : α → β) :
    t.val.map f = ∑ x ∈ t, ({f x} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton (t.val.map f)).symm.trans (by rw [Multiset.map_map]; rfl)

private theorem grouped_map {r : ℕ} (D : Fin r → ℕ) (u : ∀ i, Fin (D i + 1) → ℂˣ)
    (z : Fin r → ℂˣ) :
    Finset.univ.val.map (fun j : (Σ i, Fin (D i + 1)) => u j.1 j.2 * z j.1) =
      ∑ i, (Eigenvalues.scale (z i) (Eigenvalues.ofTuple (u i)) : Multiset ℂˣ) := by
  rw [val_map_sum, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Eigenvalues.scale_ofTuple]
  change _ = (List.ofFn (fun l => z i * u i l) : Multiset ℂˣ)
  rw [← Fin.univ_val_map, val_map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

/-- For higher packet detection the supplied spectrum agrees, with multiplicities,
with the spectra of the detecting blocks twisted by fixed complex norm powers. -/
theorem exists_datum_normPower_spectrum
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hne : HasHigherPacketDetection F a W) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = N)
      (T : ∀ i, CuspidalOperatorRealization F (D i)) (x : U.Space)
      (φ : AdelicGL F N → ℂ) (h : (Fin r → ℝ) → ℂ)
      (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
      let f := datumTranslatePairing F a D hD φ (j x) h
      3 ≤ r ∧ (∀ i, IsTrivialOnSplitCentre (T i)) ∧ IsCuspidalDatumSection D hD T φ ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ Continuous f ∧ f 0 ≠ 0 ∧
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
      ∃ s, HasDatumHeightExponent D f s ∧ ∀ᶠ p in cofinite, ∃ (hp : p ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional)
        (hq : ∀ j, p ∉ (Q j).exceptional),
        (∑ i, ((R i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) p hp i) : Multiset ℂˣ)) =
        ∑ i, (Eigenvalues.scale ((HeckeCharacter.normPower F (s i)).finiteUniformizerValue p)
          ((Q i).spectralSystem.eigenvalues p (hq i)) : Multiset ℂˣ) := by
  obtain ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, hc, hf0, hQ, hrel⟩ :=
    exists_continuous_heightHeckeSolution F a hj hW R hR hU hne
  let Y := fun l : (Σ i, Fin (D i + 1)) => cuspidalDatumCentreProjection D (Pi.single l.1 1)
  have hex := exists_height_normPower_twist (F := F) (Y := Y) (datumIndex_card a D hD)
    hc (fun e => hf0 (congrFun e 0)) (by
      filter_upwards [hrel] with p hp
      obtain ⟨_, α, _, u, _, _, he⟩ := hp
      exact ⟨fun l => u l.1 l.2, α, he⟩)
  obtain ⟨g, t, hg, hgc, hgn, hsame, htrans, hspec⟩ := hex
  let s := fun i => t ⟨i, 0⟩
  refine ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, hc, hf0, hQ, s,
    ⟨g, hg, hgc, hgn, fun i => htrans ⟨i, 0⟩⟩, ?_⟩
  filter_upwards [hrel] with p hp
  obtain ⟨hp, α, hq, u, ha, hu, he⟩ := hp
  refine ⟨hp, hq, ha.symm.trans ((hspec p _ α he).trans ?_)⟩
  have et : t = fun l => s l.1 := funext fun l => hsame l ⟨l.1, 0⟩ rfl
  rw [et, grouped_map D u (fun i => (HeckeCharacter.normPower F (s i)).finiteUniformizerValue p)]
  exact Finset.sum_congr rfl fun i _ => by rw [hu i]

end Langlands.Global.GeneralLinearResidual
