import Langlands.Endoscopy.Weighted.LieClassAutomorphism
import Langlands.Endoscopy.Weighted.CoverMeasures

/-! # Iwasawa factors and transport of a weighted cell -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)

namespace TwistedHeightData

/-- A map respecting the Levi, the unipotent groups and the level.
    Only characters used in the height have to be fixed. -/
structure IwasawaMap where
  map : rationalPoints G →* rationalPoints G
  levi : rationalPoints M →* rationalPoints M
  embeds : ∀ m, map (D.embedM m) = D.embedM (levi m)
  chars : ∀ (χ : fixedCharacters M D.θ) m,
    rationalCharacterEval χ.val (levi m) = rationalCharacterEval χ.val m
  radical : ∀ p ∈ parabolics R a, ∀ u ∈ D.N p, map u ∈ D.N p
  level : ∀ k ∈ U.K, map k ∈ U.K

namespace IwasawaMap

variable {D} (A : D.IwasawaMap)

omit [IsAffine M.X.left] in
theorem levi_height (m : rationalPoints M) : D.leviHeight (A.levi m) = D.leviHeight m := by
  apply D.separates
  intro χ
  rw [leviHeight, leviHeight, D.evaluate, D.evaluate]
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, A.chars]

theorem height (g : rationalPoints G) (p : parabolics R a) :
    D.height (A.map g) p.val = D.height g p.val := by
  obtain ⟨m, u, hu, t, ht, rfl⟩ := D.factor p.val p.property g
  rw [map_mul, map_mul, A.embeds, D.height_eq p.property (A.radical _ p.property u hu)
    _ (A.level t ht), D.height_eq p.property hu m ht, A.levi_height]

theorem centered (g : rationalPoints G) (m : rationalPoints M) :
    D.centered (D.embedM m * A.map g) = D.centered g := by
  rw [D.centered_left]
  funext p
  simp only [TwistedHeightData.centered, vertex, A.height]

end IwasawaMap
end TwistedHeightData

namespace RationalLie.CellPoints

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffineHom H.X.hom]
  {S : IntegralModel ↥𝒪[F] F H}
  {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ S.group}
  [IsAffine (S.cellLevi χ).X.left] [IsAffineHom (S.cellLevi χ).X.hom]
  [LocallyOfFiniteType (S.cellLevi χ).X.hom]
  (P : CellPoints.{u,k} S χ)
  (e : rationalPoints (S.cellLevi χ) →* rationalPoints G)

set_option maxHeartbeats 900000

/-- The automorphism and rational correction are given on the cell Levi.
    In the height group the correction lies in the fixed Levi. -/
structure Motion (i j : P.C) where
  α : rationalPoints (S.cellLevi χ) ≃ₜ* rationalPoints (S.cellLevi χ)
  φ : Space (S.cellLevi χ) ≃ₗ⁅F⁆ Space (S.cellLevi χ)
  action : ∀ g v, φ (g • v) = α g • φ v
  level : ∀ g, rationalPoints.map (S.cellLeviHom χ) (α g) ∈ S.integralPoints ↔
    rationalPoints.map (S.cellLeviHom χ) g ∈ S.integralPoints
  lattice : ∀ v, Lie.targetMapLieHom (S.cellLeviHom χ) F (φ v) ∈ RationalLie.lattice S ↔
    Lie.targetMapLieHom (S.cellLeviHom χ) F v ∈ RationalLie.lattice S
  r : rationalPoints (S.cellLevi χ)
  point : r • φ (P.point i) = P.point j
  levi : e r ∈ D.embedM.range
  iwasawa : D.IwasawaMap
  intertwines : ∀ g, e (α g) = iwasawa.map (e g)

namespace Motion

variable {P D e} {i j : P.C} (A : P.Motion D e i j)
  (hK : ∀ l, rationalPoints.map (S.cellLeviHom χ) l ∈ S.integralPoints → e l ∈ U.K)
  (hT : ∀ c, stabilizer (rationalPoints (S.cellLevi χ)) (P.point c) ≤ D.embedM.range.comap e)

def change : (P.heights D e hK hT).row.ClassAutomorphism i j where
  α := A.α
  e := A.φ
  equivariant := A.action
  level := rationalPoints.map (S.cellLeviHom χ) ⁻¹' S.integralPoints
  measurable := (CentralizerArrangement.unitOn S (S.cellLeviHom χ)
    (S.cellLeviHom_closed χ)).isOpen.measurableSet
  mass := P.mass
  preserves := Set.ext A.level
  lattice := A.lattice
  r := A.r
  rational := ⟨RationalLie.conjugation _ A.r, fun _ => rfl⟩
  point := A.point
  vertices := by
    intro g
    change rationalPoints (S.cellLevi χ) at g
    refine ⟨0, fun p => ?_⟩
    change parabolics R a at p
    rw [zero_add]
    change D.centered (e (A.r * A.α g)) p = D.centered (e g) p
    obtain ⟨r, hr⟩ := A.levi
    rw [map_mul, ← hr, A.intertwines, A.iwasawa.centered]

variable (hH : IsConnectedReductive H) (m : (P.heights D e hK hT).row.Measures)

def transport (hm : (m.dt i).map (A.change hK hT).onStabilizer = m.dt j) :
    (P.heights D e hK hT).row.TermTransport m i j := by
  let W := (P.heights D e hK hT).row
  let : SecondCountableTopology W.G := rationalPoint_secondCountableTopology F (S.cellLevi χ)
  have hL := dynamicCentralizerReductive F H hH (S.genericCocharacter χ) (S.cellLevi χ)
    (S.cellLeviHom χ) (S.cellLeviHom_closed χ) (S.isRepresentedBy_cellLeviHom χ)
  let : W.dg.IsMulRightInvariant := haar_right hL P.dl
  exact (A.change hK hT).transport m hm

def ofStandard (hm : m.Standard) : (P.heights D e hK hT).row.TermTransport m i j := by
  let W := (P.heights D e hK hT).row
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space W.G := rationalPoint_t2Space F (S.cellLevi χ)
  let : SecondCountableTopology W.G := rationalPoint_secondCountableTopology F (S.cellLevi χ)
  exact A.transport hK hT hH m ((A.change hK hT).map_standard m hm)

end Motion
end RationalLie.CellPoints
end Langlands.Endoscopy.Weighted
