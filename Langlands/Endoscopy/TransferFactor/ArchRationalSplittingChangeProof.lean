import Langlands.Endoscopy.TransferFactor.RationalSplittingCocycle
import Langlands.Endoscopy.TransferFactor.ArchInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.ArchDualityProof
import Langlands.Endoscopy.TransferFactor.ArchTorusComparison
import Langlands.Endoscopy.TransferFactor.ArchFirstComparisons

/-! # Independence of the archimedean relative factor under a change of rational splitting -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor.Weil.Inner (sc)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil
universe u

/-- For a single torus the multiplier is the character of the image of the
central defect in the relative quotient. -/
private theorem changeValue {F K : Type u} [Field F] [Field K] [Algebra F K]
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d d' : GaloisPinningData F K a.cover)
    (hd' : IsRationalSplitting d') (A : splitCharacters F K a.torus → Kˣ)
    (s : Multiplicative (a.lattice K) →* ℂˣ)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (l : a.scTorus ⟶ U)
    (κ : fixedDual (torusAction F K U)) (χ : TorusH1 F K U →* ℂˣ)
    (hχ : ∀ y v, HasSignValue F K U κ y v ↔ χ y = v)
    (hs : ∀ ν : a.scLattice K,
      κ.val (ofAdd (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map l)) =
      s (ofAdd (a.corootMap K ν)))
    (y : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)))
    (hy : IsLocallyConstant y.val)
    (hc : ∀ B z, IsSplittingCocycle d a.scInclusion B z →
      IsSplittingCocycle d' a.scInclusion B (mulCocycle z y))
    (hv : ∃ w, IsDeltaIValue F K a d A s w) :
    IsDeltaIValue F K a d' A s (deltaI F K a d A s * χ (torusH1Map F K l (lcClass y hy))) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨-, ha, B, _, κT, hB, ⟨z, hz, hzs, rfl⟩, hκ, hw⟩ :=
    isDeltaIValue_deltaI F K a d A s hv
  have hp : IsDualPullback F K l κT κ := by
    intro ν
    rw [hκ]
    exact (hs ν).symm
  obtain ⟨φ, hφ⟩ := exists_hom_hasSignValue_iff _ a.scPreimage_isTorus κT
  have he := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ l hp
    ((hφ (lcClass y hy) _).mpr rfl))
  refine ⟨hd', ha, B, lcClass z hz * lcClass y hy, κT, hB, ?_, hκ, (hφ _ _).mpr ?_⟩
  · exact ⟨_, isLocallyConstant_mulCocycle hz hy, hc B z hzs, lcClass_mulCocycle_eq z y hz hy⟩
  · rw [map_mul, (hφ _ _).mp hw, he]

/-- LS Lemma 3.2.A for the relative factor of an inner form. -/
theorem innerFormSplittingChange : InnerFormSplittingChangeStatement.{u} := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  intro F K _ _ _ _ _ _ W _ _ L aL D q G G' H _ _ _ _ _ a₀ _ _ dsc dsc' dG dH ℓ pair art jH
    s₀ sH v ψ u u' hd hconj _ γH γH' γG γG' r r' hreg hreg' hr hr'
  have hd' : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc' dG dH ℓ pair art jH s₀ sH :=
    {hd with rational := ⟨hd.rational.1, hd.rational.2.1, hconj.2.1⟩}
  -- Transport the first witness with the same cochain and quotient. Fixed-splitting
  -- independence then compares it with the arbitrary second witness.
  refine Inner.independence (u := u) v hd' hreg hreg' ?_ hr'
  obtain ⟨c, b, U, l, m, hc, rfl⟩ := hr
  -- The two restrictions of the dual element in Δ_III₁ control both Δ_I multipliers.
  obtain ⟨_, _, κ, _, hs, _⟩ := hc.deltaIIIOne
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hs₁, hs₂, -⟩ := hs
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff U hc.quotient.isTorus κ
  obtain ⟨g, hg, hchange⟩ := RationalChange.change hconj
  obtain ⟨y, hy, hx⟩ := RationalChange.defect (sc a₀ c) g hg
  obtain ⟨y', hy', hx'⟩ := RationalChange.defect (sc a₀ b) g hg
  have him := RationalChange.images_eq hc.quotient hg hy hy' hx hx'
  have compareChoice (t : QuasiSplitChoice F K L G H) (f : (sc a₀ t).scTorus ⟶ U)
      (ht : ∀ ν : (sc a₀ t).scLattice K,
        κ.val (ofAdd (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)) =
          t.sT (ofAdd ((sc a₀ t).corootMap K ν)))
      (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints (sc a₀ t).scTorus.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (hzt : ∀ σ, scTorusPoints F K (sc a₀ t) (z.val σ) = g * (σ • g)⁻¹)
      (pointH : affinePoints H (CommAlgCat.of F F))
      (htc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH pointH t.imageInG t) :
      IsQuasiSplitChoice D q a₀ dsc' dG dH ℓ pair art jH s₀ sH pointH t.imageInG t ∧
      deltaQuasiSplitPart D q a₀ dsc' pair s₀ sH v t = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v t *
        (χ (torusH1Map F K f (lcClass z hz)) : ℂ) := by
    have hval := changeValue (sc a₀ t) dsc dsc' hconj.2.1 t.aData t.sT f
      κ χ hχ ht z hz (fun B x h => hchange _ _ B x z h hzt) htc.deltaI
    refine ⟨{htc with deltaI := ⟨_, hval⟩}, ?_⟩
    have he := IsDeltaIValue.unique_of_rootDatum (sc a₀ t) dsc' t.rootDatum hd.reductive htc.rootDatum
      (isDeltaIValue_deltaI F K (sc a₀ t) dsc' t.aData t.sT ⟨_, hval⟩) hval
    unfold deltaQuasiSplitPart
    rw [he, Units.val_mul]
    ring
  obtain ⟨hc₁, he₁⟩ := compareChoice c l hs₁ y hy hx γH hc.choice
  obtain ⟨hc₂, he₂⟩ := compareChoice b m hs₂ y' hy' hx' γH' hc.choice'
  refine ⟨c, b, U, l, m, ⟨hc.twist, hc.quotient, hc₁, hc₂, hc.deltaIIIOne⟩, ?_⟩
  rw [he₁, he₂, him, mul_div_mul_right _ _ (Units.ne_zero _)]

end Langlands.Endoscopy.TransferFactor.Arch.Weil
