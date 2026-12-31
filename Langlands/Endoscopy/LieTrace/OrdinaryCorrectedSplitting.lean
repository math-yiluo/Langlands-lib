import Langlands.Endoscopy.LieTrace.OrdinaryCentralSplitting
import Langlands.Endoscopy.TransferFactor.ChoiceSplitting

/-! # Ordinary splitting from corrected Weyl representatives -/

noncomputable section
namespace Langlands.Endoscopy

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "coeff" => CommAlgCat.of F K

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

namespace TransferFactor.Splitting

variable (d : GaloisPinningData F K G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {h : affinePoints G (CommAlgCat.of F K)}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
local notation "pin" => d.toSplitPinning
private local instance : Mono (pin).inclusion.hom.hom.left := (pin).isMaximalTorus.2.1.mono

variable (n : d.toSplitPinning.rootDatum.weylGroup → normalizerPoints d.toSplitPinning.inclusion)

/-- The corrected representative determines the normalizer coset once the
result of conjugating it by the two frames lies in the target torus. -/
theorem coset_of_factor (he : IsConjugatingIso d i h e) (A : d.rootIndex → Kˣ)
    (w : (pin).rootDatum.weylGroup) (σ : K ≃ₐ[F] K) (z : affinePoints T.toGrp coeff)
    (hz : affinePointsTarget T.toGrp i coeff z = h * factor d n A w * (σ • h : affinePoints G coeff)⁻¹) :
    ∃ t, h⁻¹ * (σ • h) = basePoints F K G (n w).val * embed d t := by
  obtain ⟨x, hx⟩ := exists_embed_of_isConjugatingIso d he z
  rw [hx, factor_eq] at hz
  let y := x⁻¹ * torusPart (pin) A w
  have hg : h⁻¹ * (σ • h) = embed d y * basePoints F K G (n w).val := by
    have h' := congrArg (fun a => (embed d x)⁻¹ * h⁻¹ * a * (σ • h)) hz
    group at h'
    unfold y
    rw [map_mul, map_inv]
    simpa only [zpow_neg, zpow_one] using h'
  let t := rationalPoints.map (CommGroupScheme.groupHom
    (normalizingAut (pin).inclusion (n w)⁻¹).hom) y
  have ht : (basePoints F K G (n w).val)⁻¹ * embed d y * ((basePoints F K G (n w).val)⁻¹)⁻¹ =
      embed d t := by
    rw [← map_inv]
    exact conj_embed d (n w)⁻¹ y
  exact ⟨t, by rw [hg, ← ht]; group⟩

open private weyl_mul from Langlands.Endoscopy.TransferFactor.ChoiceSplitting

variable [LocallyOfFiniteType G.X.hom] [IsSepClosure F K] [IsAlgClosed K] [Infinite K]

/-- A version of the splitting construction with prescribed Weyl elements
and values. It retains the formula for the cocycle in the ambient group. -/
theorem corrected_cocycle (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (hn : IsCanonicalTitsSection (pin) n)
    (w : (K ≃ₐ[F] K) → (pin).rootDatum.weylGroup) (A : d.rootIndex → Kˣ)
    (hneg : ∀ j, A (d.rootDatum.reflectionPerm j j) = -A j)
    (hgal : ∀ σ j, A ((w σ).val.indexEquiv ((d.galoisAction σ).indexEquiv j)) =
      Units.map σ.toMonoidHom (A j))
    (hm : ∀ σ : K ≃ₐ[F] K, ∃ z, affinePointsTarget T.toGrp i coeff z =
      h * factor d n A (w σ) * (σ • h : affinePoints G coeff)⁻¹)
    (B : splitCharacters F K T → Kˣ) (hB : B ∘ transportedRoot d e = A) :
    ∃ s : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp coeff),
      IsLocallyConstant s.val ∧ IsSplittingCocycle d i B s ∧
      ∀ σ : K ≃ₐ[F] K, affinePointsTarget T.toGrp i coeff (s.val σ) =
        h * factor d n A (w σ) * (σ • h : affinePoints G coeff)⁻¹ := by
  choose z hz using hm
  choose t ht using fun σ => coset_of_factor d n he A (w σ) σ (z σ) (hz σ)
  have hnw := titsWordComparison.1 K _ (pin) n hn
  have hmul (σ τ : Gal(K/F)) : factor d n A (w (σ * τ)) =
      factor d n A (w σ) * (σ • factor d n A (w τ)) := by
    obtain ⟨v, hv, hsv⟩ := (titsWordComparison.2 simpleTitsComparison F K G d hd n hn).2 σ (w τ)
    let a := A ∘ (w σ).val.indexEquiv
    rw [smul_factor d hd n σ (w τ) v hv hsv A a (hgal σ),
      factor_mul d n hn A a hneg (w σ) v (hnw _) (fun _ => rfl),
      weyl_mul d n hi he hn w t ht σ τ v hv]
  let s : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp coeff) :=
    ⟨z, fun σ τ => by
      apply target_injective hi
      rw [map_mul, ← smul_target, hz, hz, hz, hmul, smul_mul', smul_mul', smul_inv', mul_smul]
      group⟩
  refine ⟨s, ?_, ⟨h, e, he, fun σ => ?_⟩, hz⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(InnerFormGalois.isLocallyConstant_smul h).eventually_eq σ] with τ hτ
    change τ • h = σ • h at hτ
    have heq : (n (w τ)).val * rationalPoints.map (pin).inclusion (t τ) =
        (n (w σ)).val * rationalPoints.map (pin).inclusion (t σ) := by
      apply (basePoints F K G).injective
      rw [map_mul, map_mul]
      exact (ht τ).symm.trans ((congrArg (h⁻¹ * ·) hτ).trans (ht σ))
    have hwt := (pinnedNormalizerCosets K _ (pin) n hnw).2 _ _ _ _ heq
    change z τ = z σ
    apply target_injective hi
    rw [hz, hz, hτ, hwt]
  · refine ⟨w σ, (n (w σ)).val, t σ, titsSection (pin) hn _, ht σ, ?_⟩
    rw [cocycle_eq d hd hi he σ n (w σ) (hnw _) (t σ) (ht σ) B, hB]
    exact hz σ

end TransferFactor.Splitting

namespace LieTrace.OrdinaryContext

open GroupScheme.Lie Weighted Weighted.RationalLie LieKernel StableOrbit Weighted.GeometricLie
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

variable [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G G H} {x : Space G}

local notation "P" => C.pinSC.toSplitPinning

/-- One frame and a system of root values in the pinned cover. The last
condition tests the corrected products after projection to the ambient group. -/
structure SplittingFrame (C : OrdinaryContext K G G H) (Z : RegularChart x)
    (f : Gal(K/F) → Points K G) where
  h : Points K C.sc.cover
  e : C.pinSC.toSplitPinning.torus ≅ (CBC).obj (choiceWithTorus C.sc Z.i Z.maximal).scTorus
  conj : IsConjugatingIso C.pinSC (choiceWithTorus C.sc Z.i Z.maximal).scInclusion h e
  A : C.pinSC.rootIndex → Kˣ
  roots : ∀ j, ∃ α ∈ rootFinset K Z.i,
    characterLattice.precompose ((CBC).map (choiceWithTorus C.sc Z.i Z.maximal).scToTorus) α =
      transportedRoot C.pinSC e j ∧
    (characterValue α (Z.geometricPoint K).val : DualNumber K).snd = (A j : K)
  neg : ∀ j, A (C.pinSC.rootDatum.reflectionPerm j j) = -A j
  w : Gal(K/F) → C.pinSC.toSplitPinning.rootDatum.weylGroup
  galois : ∀ σ j, A ((w σ).val.indexEquiv ((C.pinSC.galoisAction σ).indexEquiv j)) =
    Units.map σ.toMonoidHom (A j)
  product : ∀ n, IsCanonicalTitsSection C.pinSC.toSplitPinning n → ∀ σ,
    coverPoints F K C.sc (h * Splitting.factor C.pinSC n A (w σ) * (σ • h)⁻¹) = f σ

variable [IsSepClosure F K] [IsAlgClosed K] {Z : RegularChart x} {f : Gal(K/F) → Points K G}

theorem SplittingFrame.splitsOver (R : SplittingFrame C Z f)
    (hc : ∀ σ, f σ ∈ Subgroup.center (Points K G)) : C.SplitsOver Z f := by
  let a := choiceWithTorus C.sc Z.i Z.maximal
  have : Infinite K := _root_.infinite_of_isSepClosed K
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension C.pinS.isConnectedReductive
  obtain ⟨n, hn⟩ := canonicalTitsProduct K _ (P)
  have hm (σ : Gal(K/F)) : ∃ z, scTorusPoints F K a z =
      R.h * Splitting.factor C.pinSC n R.A (R.w σ) * (σ • R.h)⁻¹ := by
    obtain ⟨t, ht⟩ := TransferFactor.Weil.Inner.mem_torusPoints_of_commute hG a (f σ)
      (fun t => (Subgroup.mem_center_iff.mp (hc σ) _).symm)
    exact exists_scTorusPoints_eq F K a _ t ((R.product n hn σ).trans ht.symm)
  intro A hA B hB
  have hv : B ∘ transportedRoot C.pinSC R.e = R.A := by
    funext j
    obtain ⟨α, hα, hα', ha⟩ := R.roots j
    rw [Function.comp_apply, ← hα', hB α hα]
    exact Units.ext ((hA α hα).trans ha)
  obtain ⟨s, hs, hsc, he⟩ := Splitting.corrected_cocycle C.pinSC n C.split.2.2
    a.scInclusion_isMaximalTorus R.conj hn R.w R.A R.neg R.galois hm B hv
  refine ⟨s, hs, hsc, fun σ => ?_⟩
  exact (congrArg (coverPoints F K a) (he σ)).trans (R.product n hn σ)

end LieTrace.OrdinaryContext
end Langlands.Endoscopy
