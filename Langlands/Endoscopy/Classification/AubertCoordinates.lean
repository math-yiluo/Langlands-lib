import Langlands.Endoscopy.Classification.AubertPacketRows

/-! # Principal matching in the GL coordinates of the cut complex -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer HarmonicAnalysis TraceFormula
universe m n u v w i g r o a b d l
namespace PrincipalCuts

/-- Calibrate an orbit chart on the image of one compact set with nonempty interior. -/
def OrbitChart.ofVolume {A : LocalGroup.{m}} {B : LocalGroup.{n}} {θ : MulAut A.X} {τ : MulAut B.X}
    [SecondCountableTopology A.X] (e : A.X ≃ₜ* B.X) (hθ : ∀ z, e (θ z) = τ (e z))
    (Ω : TopologicalSpace.PositiveCompacts A.X) (h : A.haar Ω = B.haar (e '' (Ω : Set A.X))) :
    OrbitChart A B θ τ where
  e := e
  twist := hθ
  haar := by
    let := e.toHomeomorph.symm.secondCountableTopology
    apply Calibrated.map_eq
    refine ⟨Ω.map e e.continuous e.toHomeomorph.isOpenMap, ?_⟩
    change A.haar (e ⁻¹' (e '' (Ω : Set A.X))) = B.haar (e '' (Ω : Set A.X))
    rw [Set.preimage_image_eq _ e.injective, h]

end PrincipalCuts

open PrincipalCuts Langlands.GroupScheme
open scoped PointInstances
variable {F : Type l} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)}

namespace PacketTable
open PrincipalCuts.Rational
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {L : PadicField.{b} p}
    {H : L.TopologicalData}

namespace GLComparison
variable (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

/-- The rational GL model, with a common Haar normalization in the two realizations. -/
structure Coordinates (P : Source α) where
  matrix : letI := H.topology; rationalPoints G ≃ₜ* Langlands.GeneralLinear x.G.degree L.Carrier
  twist : ∀ z, matrix (rationalPoints.mapEquiv α z) = Y.X.θ (matrix z)
  Ω : TopologicalSpace.PositiveCompacts (rationalPoints G)
  targetVolume : P.dg Ω = (D.gl x).glGroup.haar ((fun z => Y.target (matrix z)) '' (Ω : Set _))
  sourceVolume : P.dg Ω = (D.gl s.original).glGroup.haar ((fun z => Y.source (matrix z)) '' (Ω : Set _))

namespace Coordinates
variable {Y} (Z : Y.Coordinates P)

def target : OrbitChart (Rational.group P.dg) (D.gl x).glGroup
    (rationalPoints.mapEquiv α) (D.gl x).twist := by
  letI := H.topology
  refine OrbitChart.ofVolume (Z.matrix.trans Y.target) ?_ Z.Ω Z.targetVolume
  intro z
  exact (congrArg Y.target (Z.twist z)).trans (Y.newTwist _)

def source : OrbitChart (Rational.group P.dg) (D.gl s.original).glGroup
    (rationalPoints.mapEquiv α) (D.gl s.original).twist := by
  letI := H.topology
  refine OrbitChart.ofVolume (Z.matrix.trans Y.source) ?_ Z.Ω Z.sourceVolume
  intro z
  exact (congrArg Y.source (Z.twist z)).trans (Y.oldTwist _)

omit [CharZero F] [IsAffineHom G.X.hom] in
theorem change (z : rationalPoints G) : Y.transport.changeGL (Z.target.e z) = Z.source.e z := by
  let := H.topology
  exact congrArg Y.source (Y.target.symm_apply_apply (Z.matrix z))

end Coordinates

variable (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)

/-- The ordinary chart at the old key, obtained by transport along the catalog equality. -/
def sourceConnected (s : B.Swap x) :
    OrbitChart (Rational.group S.dg) (connected (B.group s.original)) 1 1 where
  e := J.e.trans (connectedMap (B := B) s.packetGroup_eq.symm)
  twist _ := rfl
  haar := by
    erw [← Measure.map_map (connectedMap (B := B) s.packetGroup_eq.symm).continuous.measurable
      J.e.continuous.measurable, J.haar, connectedMap_haar]

namespace Coordinates
variable {Y} (Z : Y.Coordinates P) (M : MatchingData N P S)

theorem principalKeys (hm : D.UsesMatchingData x M Z.target J)
    (hm₀ : D.UsesMatchingData s.original M Z.source (sourceConnected J s)) :
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      ∃ f', (D.L s.original).matching (D.L s.original).principal f' (s.connected t) ∧
        Y.transport.inputTrace f = (D.L s.original).extendedTheta f' := by
  let := Z.target.e.toHomeomorph.symm.secondCountableTopology
  let := Z.source.e.toHomeomorph.symm.secondCountableTopology
  let := J.e.toHomeomorph.symm.secondCountableTopology
  let := (sourceConnected J s).e.toHomeomorph.symm.secondCountableTopology
  exact Y.principalKeys_of_matchingData M Z.target J Z.source (sourceConnected J s)
    Z.change (fun _ => rfl) hm hm₀

end Coordinates
end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
