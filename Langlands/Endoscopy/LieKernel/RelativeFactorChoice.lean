import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison

/-! # The splitting term of an ordinary Lie algebra diagram -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G} {d : C.Diagram y x}

/-- Every conjugating isomorphism for the endoscopic torus gives the prescribed element. -/
theorem FactorChoice.transport_eq (c : FactorChoice d)
    {h : affinePoints H (CommAlgCat.of F K)}
    {e : C.pinH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.target.Y.T}
    (he : IsConjugatingIso C.pinH d.target.Y.i h e) :
    C.jH (c.sT.comp (cocharacterTransport C.pinH e d.target.a.hom).toMultiplicative) = C.datum.s := by
  obtain ⟨h₀, e₀, he₀, hs⟩ := c.transport
  obtain ⟨xH, sH, hL⟩ := C.dualH
  have hker := apply_corootSpan_eq_one C.datum (MonoidHom.id _) hL.1 hs
  refine Eq.trans (congrArg C.jH ?_) hs
  refine MonoidHom.ext fun ξ => ?_
  let y₀ := Multiplicative.toAdd ξ
  have hm := sub_mem_corootSpan_of_isConjugatingIso C.pinH he₀ he y₀
  change c.sT (Multiplicative.ofAdd (cocharacterTransport C.pinH e d.target.a.hom y₀)) =
    c.sT (Multiplicative.ofAdd (cocharacterTransport C.pinH e₀ d.target.a.hom y₀))
  rw [← cocharacterTransport_trans C.pinH e₀ e d.target.a.hom y₀,
    ← sub_add_cancel (y₀ ≫ (e ≪≫ e₀.symm).hom) y₀, map_add, ofAdd_add, map_mul]
  rw [show c.sT (Multiplicative.ofAdd (cocharacterTransport C.pinH e₀ d.target.a.hom
    (y₀ ≫ (e ≪≫ e₀.symm).hom - y₀))) = 1 from hker _ hm, one_mul]

/-- The character of the target torus is determined by the diagram. -/
theorem FactorChoice.sT_eq (c c' : FactorChoice d) : c.sT = c'.sT := by
  obtain ⟨h, e, he, hs⟩ := c.transport
  obtain ⟨xH, sH, hL⟩ := C.dualH
  have heq := hL.1.injective (hs.trans (c'.transport_eq he).symm)
  refine MonoidHom.ext fun ξ => ?_
  let a := (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso d.target.a
  let y₀ : cocharacterLattice C.pinH.toSplitPinning.torus :=
    Multiplicative.toAdd ξ ≫ a.inv ≫ e.inv
  have hξ : cocharacterTransport C.pinH e d.target.a.hom y₀ = Multiplicative.toAdd ξ := by
    change (Multiplicative.toAdd ξ ≫ a.inv ≫ e.inv) ≫ e.hom ≫ a.hom = _
    simp
  have hv := DFunLike.congr_fun heq (Multiplicative.ofAdd y₀)
  change c.sT (Multiplicative.ofAdd (cocharacterTransport C.pinH e d.target.a.hom y₀)) =
    c'.sT (Multiplicative.ofAdd (cocharacterTransport C.pinH e d.target.a.hom y₀)) at hv
  rw [hξ] at hv
  exact hv

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 800000 in
/-- The splitting value is independent of all auxiliary choices for a given diagram. -/
theorem FactorChoice.I_eq (c c' : FactorChoice d) (hS : IsConnectedReductive S) :
    c.I = c'.I := by
  have hv : IsDeltaIValue F K d.choice C.pinSC c.aData c.sT c'.I := by
    obtain ⟨hd, _, B, z, κ, hB, hz, hκ, hp⟩ := c'.splitting
    refine ⟨hd, c.splitting.2.1, B, z, κ, ?_, hz, ?_, hp⟩
    · intro α hα
      exact (hB α hα).trans (Units.ext ((c'.values α hα).trans (c.values α hα).symm))
    · rw [c.sT_eq c']
      exact hκ
  have : Smooth S.X.hom := hS.smooth
  have hi := d.target.Z.maximal
  have hiK := (maximalTorusBaseChange F K S _ _ hi.1 hi.2.1).mp hi
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) d.target.Z.T hi.1
  have hSK := hS.baseChange_fieldPoint (algebraBaseMap F K)
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hSK _ hsplit _ hiK
  exact IsDeltaIValue.unique_of_rootDatum d.choice C.pinSC P hS hP c.splitting hv

/-- The character and splitting term of a diagram admitting factor choices.
For connected reductive `S`, `FactorChoice.splittingData_eq` identifies this
pair with the one computed from any choice. -/
def Diagram.splittingData (d : C.Diagram y x) (h : Nonempty (FactorChoice d)) :
    (Multiplicative (d.choice.lattice K) →* ℂˣ) × ℂˣ :=
  ((Classical.choice h).sT, (Classical.choice h).I)

theorem FactorChoice.splittingData_eq (c : FactorChoice d) (hS : IsConnectedReductive S)
    (h : Nonempty (FactorChoice d)) : d.splittingData h = (c.sT, c.I) :=
  Prod.ext ((Classical.choice h).sT_eq c) ((Classical.choice h).I_eq c hS)

end Langlands.Endoscopy.LieTrace.OrdinaryContext
