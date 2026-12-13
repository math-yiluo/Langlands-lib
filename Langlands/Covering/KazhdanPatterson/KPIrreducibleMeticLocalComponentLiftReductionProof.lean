import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftReductionStatement
import Langlands.Covering.KazhdanPatterson.KPSplitSteinbergDatum
import Langlands.Covering.KazhdanPatterson.KPTraceLocalCentre
import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W)

private def HasGenuineLift (d : KPSplitSteinbergDatum hn hA H c r) : Prop :=
  let K := steinbergKPCocycle d.hc d.ψ n hn hA H 0
  let G := K.pointwiseMul (determinantTwist H c)
  ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt) (πt : Representation ℂ G.Extension Wt),
    IsKPCharacterLift hn K H c d.D ε πt π

set_option maxHeartbeats 1600000 in
private theorem liftInFamily (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (d : ∀ s, KPSplitSteinbergDatum hn hA H c s)
    (hsq : KPMetaplecticCorrespondenceStatement) (hirr : KPMeticProductIrreducibilityStatement)
    (hind : KPInducedProductLiftStatement) (hr : 0 < r)
    (hmet : IsKPMeticRepresentation n π) (hi : π.IsIrreducible) :
    HasGenuineLift hn hA H c ε π (d r) := by
  let hc := fun s => (d s).hc
  let ψ := fun s => (d s).ψ
  let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
  let G := fun s => (K s).pointwiseMul (determinantTwist H c)
  let D := fun s => (d s).D
  have hψ := fun s => (d s).defect
  have calcP := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H
    (.inr hH) c hc ψ hψ D ε
  obtain ⟨B, V, hV, mV, ρ, ω, hρ, he⟩ := hmet
  have hB : 0 < B.length := by
    by_contra! h
    have : IsEmpty (Fin B.length) := ⟨fun i => (Nat.not_lt.mpr h) (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    have heq := B.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at heq
    exact hr.ne heq
  have hfi (i : Fin B.length) :
      ∃ L : KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε,
        letI := (D (B.size i)).topology
        letI := (D (B.size i)).isTopologicalGroup
        let Q := (G (B.size i)).Extension ⧸ Subgroup.center (G (B.size i)).Extension
        letI : MeasurableSpace Q := borel Q
        letI : BorelSpace Q := ⟨rfl⟩
        L.obj.IsIrreducible ∧
          (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
          IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε L.obj.representation (ρ i) := by
    obtain ⟨hi', he', hsc, htr⟩ := hρ i
    obtain ⟨η, hη, hz⟩ := (exists_compatible_centerCharacter_iff (G (B.size i)) H c hA
      (calcP.torus _) (B.positive i) ε.val (ω i)).mpr htr
    obtain ⟨L, hL, hlift, -⟩ := (hsq F n hζ hn hA H (.inr hH) (B.size i) (B.positive i) c
      (hc _) (ψ _) (hψ _) (D _) ε (ω i) η hη (fun z => hz z _)).1 (V i) (ρ i) ⟨hi', he', hsc⟩
    exact ⟨L, hL.1, hL.2.1, hlift⟩
  choose πt ht using hfi
  obtain ⟨η, P, hP⟩ := calcP.exists_character_isKPInducedProduct hr B hB (π := πt)
    (fun i => (ht i).1)
  have hip := hirr F n hζ hn hA H (.inr hH) c hc ψ hψ D ε r hr B hB πt V ρ η P W π
    (fun i => ⟨ω i, hρ i⟩) ht hP he hi
  let := (D r).topology
  exact ⟨_, _, _, P.obj.representation, hind F n hζ hn hA H (.inr hH) c hc ψ hψ D ε r B hB
    πt V ρ η P W π (fun i => (ht i).2.2) hP he hip hi⟩

private theorem liftAtRank (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (d : KPSplitSteinbergDatum hn hA H c r)
    (hsq : KPMetaplecticCorrespondenceStatement) (hirr : KPMeticProductIrreducibilityStatement)
    (hind : KPInducedProductLiftStatement) (hr : 0 < r)
    (hmet : IsKPMeticRepresentation n π) (hi : π.IsIrreducible) :
    HasGenuineLift hn hA H c ε π d := by
  have hS (a b : Fˣ) (hab : (a : F) + b = 1) : H a b = 1 := by
    rw [hH, MonoidHom.inv_apply, MonoidHom.inv_apply]
    exact inv_eq_one.mpr (hilbertNormResidue_steinberg hζ a b hab)
  obtain ⟨f, hf⟩ := KPSplitSteinbergDatum.exists_family hn hA H c hS d
  rw [← hf]
  exact liftInFamily hn hA H c ε π hζ hH f hsq hirr hind hr hmet hi
end Local

set_option maxHeartbeats 800000 in
theorem kpIrreducibleMeticLocalComponentLiftReduction :
    KPIrreducibleMeticLocalComponentLiftReductionStatement := by
  intro hsq hirr hind K _ _ _ n _ hζ r' _ c hc ρ hcoeff v ε hε ev _ _ _ S hS D
  obtain ⟨W, hW, mW, π, hcomp, hmet, hi⟩ := hS
  let d : KPSplitSteinbergDatum (kpFinitePlace_natCast_ne_zero v)
      (kpFinitePlace_rootsOfUnity_pow v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
      c (r' + 1) :=
    ⟨hc (.inl v), kpFinitePlaceKernelCharacter hζ v ρ,
      WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff, D⟩
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).injective
  obtain ⟨Wt, hWt, mWt, πt, hl⟩ := liftAtRank _ _ _ c
    (kpFinitePlaceCoefficientCharacter hζ v ε hε) π
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) rfl d hsq hirr hind
    (Nat.succ_pos _) hmet hi
  exact ⟨W, hW, mW, π, Wt, hWt, mWt, πt, hcomp, hl⟩

end Langlands.KazhdanPatterson
