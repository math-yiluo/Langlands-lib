import Langlands.Endoscopy.TransferFactor.WeilPointCoordinates
import Langlands.Endoscopy.TransferFactor.WeilLocalConjugacyProof

/-! # Pulling a system of transfer choices back to the source group -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.PointTransport

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {E : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}

/-- Replace only the inclusion of the endoscopic torus and the data whose
index type records that inclusion. -/
def pull (α : H ≅ J) (c : QuasiSplitChoice F K L.untwisted G J)
    (P : RootPairing (rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding) ℤ
      (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (β : P.Base) (r : rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding →
      Multiplicative ℂ →* ComplexGL L.n) : QuasiSplitChoice F K L.untwisted G H :=
  ⟨c.torus, c.inclusion, c.isMaximal, c.torusH, c.inclusionH ≫ α.inv, c.embedding, c.point,
    c.aData, c.chi, c.weilChi, c.sT, c.rootDatum, c.base, P, β, c.dualTorus, c.rootHom, r⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H} {dJ : GaloisPinningData F K J}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {jJ : PinnedDualTorus dJ →* ComplexGL L.n}
  {s₀ sH : W → ComplexGL L.n} {x : ComplexGL L.n} {α : H ≅ J}

/-- Pull a choice at `α(h)` back to `h` for the same datum `E` and the same sections.
This preserves both the four factors used in the relative quotient and the full product. -/
theorem pull_choice (v : AbsoluteValue F ℝ) (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (hd : IsRationalSplitting dH)
    {h : affinePoints H (CommAlgCat.of F F)} {g : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L.untwisted G J}
    (hc : IsQuasiSplitChoice E q a₀ dsc dG dJ m pair art jJ s₀ sH
      (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g c) :
    ∃ P β r, let b := pull α c P β r
      IsQuasiSplitChoice E q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH) s₀ sH h g b ∧
      deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v b = deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v c ∧
      deltaZero E q a₀ dsc pair s₀ sH v g b = deltaZero E q a₀ dsc pair s₀ sH v g c := by
  classical
  have hr := pull_roots K α c.inclusionH
  have he : rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by simp only [rootFinsetFrom, hr]
  have hf : rootFinset K (c.inclusionH ≫ α.inv) = rootFinset K c.inclusionH :=
    congrArg (fun S : Set (splitCharacters F K c.torusH) => if h : S.Finite then h.toFinset else ∅) hr
  obtain ⟨P, β, r, hsub, hroots, hval, hIII⟩ := LocalConjugacy.reindex hc _ he
  have hII : deltaIIOf K c.inclusion (c.inclusionH ≫ α.inv) c.embedding c.aData c.chi c.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point := by
    unfold deltaIIOf
    rw [he]
  have hIV : deltaIVOf K v c.inclusion (c.inclusionH ≫ α.inv) c.embedding c.point =
      deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point := by
    unfold deltaIVOf
    rw [hf]
  refine ⟨P, β, r, ?_, ?_, ?_⟩
  · exact ⟨⟨hc.rational.1, hd⟩, (admissible ht _ _ _).mp hc.admissible, pull_point α hc.point,
      hc.aDatum, hc.chiDatum, hc.chi_weilChi, hc.rootDatum, hsub, hroots,
      dual ht _ _ _ hc.dualTorus_eq, hc.sT, hc.deltaI, hc.deltaIIIOne, hval⟩
  · unfold deltaQuasiSplitPart
    rw [← hII, ← hIV, hIII]
    rfl
  · unfold deltaZero
    rw [← hII, ← hIV, hIII]
    rfl

end Langlands.Endoscopy.TransferFactor.Weil.PointTransport
