import Langlands.Endoscopy.TransferFactor.ADataChangeRoots
import Langlands.Endoscopy.TransferFactor.ADataChangeSplitting
import Langlands.Endoscopy.TransferFactor.ADataChangeValue
import Langlands.Endoscopy.TransferFactor.ScRootPullbackProof

/-! # Change of Δ_I values using only reductivity and the choices -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Once both choices are admissible, the change formula requires no global
hypothesis about the correspondence or the image of the Weil group. -/
theorem IsQuasiSplitChoice.deltaIValue_of_aDataChange
    {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
    {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H} {A' : splitCharacters F K c.torus → Kˣ}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hred : IsConnectedReductive G)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG { c with aData := A' })
    {v : ℂˣ} (hv : IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v) :
    IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc A' c.sT
      (v * aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
        (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
        c.chi c.aData A') := by
  obtain ⟨_, hgal, _, _, _, _, ⟨hG, hH, _⟩, _⟩ := hc.deltaIIITwo
  obtain ⟨v', hv'⟩ := hc'.deltaI
  refine ADataChange.value (a := choiceWithTorus a₀ c.inclusion c.isMaximal)
    (d := dsc) (A' := A') (v' := v') c.rootDatum scRootPullback hred hc.rootDatum
    hgal ?_ hc.chiDatum hv hv'
  intro i
  exact (mem_endoscopic_roots_iff D hG hH hc.rootSubpairing hc.sT i).symm.trans
    (Set.ext_iff.mp hc.rootsH _)

/-- Specialization to the hypotheses of `ADataChangeValue`. -/
theorem deltaIValueADataChange : DeltaIValueADataChangeStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c A' _ hc hc' v hv
  exact hc.deltaIValue_of_aDataChange (A' := A') hdata.reductive hc' hv

end Langlands.Endoscopy.TransferFactor
