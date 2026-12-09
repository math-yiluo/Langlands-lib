import Langlands.AlgebraicGeometry.Picard.AmpleTensorProof
import Langlands.AlgebraicGeometry.Picard.ClosedImmersionPullbackAmpleProof

/-! # The ample line bundle of an endomorphism graph -/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Langlands.AlgebraicGeometry.Picard

open Langlands.SchemeModule Langlands.Scheme.Modules

variable {X : Scheme.{u}}

/-- The bundle `f^* L ⊗ L` on the graph of `f`, identified with `X`.
It is the restriction of the external tensor product on the ambient product. -/
def LineBundle.graphBundle (f : X ⟶ X) (L : LineBundle X) : LineBundle X :=
  LineBundle.tensor pullbackTensorComparisonIsIso ((LineBundle.pullback f).obj L) L

/-- Taking the graph bundle of a tensor power agrees with powering the graph bundle. -/
def LineBundle.graphBundleTensorPowIso (f : X ⟶ X) (L : LineBundle X) (n : ℕ) :
    (graphBundle f ⟨tensorPow L.obj n, tensorPow_isLocallyFreeRankOne X L n⟩).obj ≅
      tensorPow (graphBundle f L).obj n :=
  (Langlands.Scheme.Modules.tensorFunctor X).mapIso
      ((actualPullbackTensorPowIso f L.obj n).prod (Iso.refl _)) ≪≫
    (tensorPowTensorIso ((LineBundle.pullback f).obj L).obj L.obj n).symm

/-- The graph bundle of an ample line bundle is ample for every endomorphism. -/
theorem LineBundle.graphBundle_isAmple (f : X ⟶ X) {L : LineBundle X} (hL : L.IsAmple) :
    (graphBundle f L).IsAmple := by
  refine ⟨hL.compactSpace, fun x => ?_⟩
  obtain ⟨i, hi, s, hxs, hs⟩ := hL.exists_section x
  obtain ⟨j, hj, t, hxt, _⟩ := hL.exists_section (f x)
  let Li : LineBundle X := ⟨tensorPow L.obj i, tensorPow_isLocallyFreeRankOne X L i⟩
  let Lj : LineBundle X := ⟨tensorPow L.obj j, tensorPow_isLocallyFreeRankOne X L j⟩
  let Lij : LineBundle X :=
    ⟨tensorPow L.obj (i * j), tensorPow_isLocallyFreeRankOne X L (i * j)⟩
  let es := tensorPowMulIso L.obj i j
  let et := tensorPowMulIso L.obj j i ≪≫
    eqToIso (congrArg (tensorPow L.obj) (Nat.mul_comm j i))
  let s' : L.powSections (i * j) := es.hom.app ⊤ (sectionPow Li.obj s j)
  let t' : L.powSections (i * j) := et.hom.app ⊤ (sectionPow Lj.obj t i)
  have hs' : L.sectionOpen s' = L.sectionOpen s := by
    change trivializationOpen _ (es.hom.app ⊤ _) = _
    rw [trivializationOpen_mapIso es]
    exact trivializationOpen_sectionPow Li s hj
  have ht' : L.sectionOpen t' = L.sectionOpen t := by
    change trivializationOpen _ (et.hom.app ⊤ _) = _
    rw [trivializationOpen_mapIso et]
    exact trivializationOpen_sectionPow Lj t hi
  let Lf := (LineBundle.pullback f).obj L
  let M : LineBundle X :=
    ⟨tensorPow Lf.obj (i * j), tensorPow_isLocallyFreeRankOne X Lf (i * j)⟩
  let q : GlobalSections M.obj := L.pullbackPowSection f t'
  let E : tensorObj M.obj Lij.obj ≅ tensorPow (graphBundle f L).obj (i * j) :=
    (tensorPowTensorIso Lf.obj L.obj (i * j)).symm
  let r : (graphBundle f L).powSections (i * j) :=
    E.hom.app ⊤ (tensorSection M.obj Lij.obj q s')
  have hq : trivializationOpen M.obj q = f ⁻¹ᵁ L.sectionOpen t := by
    rw [← ht']
    exact LineBundle.sectionOpen_pullbackPowSection f L t'
  have hopen : (graphBundle f L).sectionOpen r =
      trivializationOpen M.obj q ⊓ L.sectionOpen s := by
    change trivializationOpen _ (E.hom.app ⊤ (tensorSection M.obj Lij.obj q s')) = _
    rw [trivializationOpen_mapIso E, tensorSectionGenerationLocus X M Lij q s']
    exact congrArg (trivializationOpen M.obj q ⊓ ·) hs'
  refine ⟨i * j, by simpa using Nat.mul_le_mul hi hj, r, ?_, ?_⟩
  · rw [hopen, hq]
    exact ⟨hxt, hxs⟩
  · rw [hopen, inf_comm]
    exact affineGenerationLocusIntersection X M q (L.sectionOpen s) hs

end Langlands.AlgebraicGeometry.Picard
