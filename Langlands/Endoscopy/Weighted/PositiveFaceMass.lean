import Langlands.Endoscopy.Weighted.PairedLocalMass
import Langlands.Endoscopy.Weighted.InducedClassModel

/-! # Positive stabilizer masses on Levi faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction Filter
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual CentralProjection
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
open scoped _root_.Topology NNReal ENNReal

universe u v w a b c i j k l r s x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Elements whose successive powers of exponent `p` converge to the identity. -/
def powerLimitSet (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  {g | Tendsto (fun n : ℕ => g ^ (p ^ n)) atTop (𝓝 1)}

theorem powerLimitSet_mass (p : ℕ) {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (f : G ≃ₜ* H) {mG : Measure G} {ν : Measure H} (hm : mG.map f = ν) :
    ν (powerLimitSet p H) = mG (powerLimitSet p G) := by
  have hf : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  rw [← hm, hf.map_apply]
  congr 1
  ext g
  change Tendsto (fun n : ℕ => f g ^ (p ^ n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => g ^ (p ^ n)) atTop (𝓝 1)
  conv_rhs => rw [f.toHomeomorph.isEmbedding.isInducing.tendsto_nhds_iff]
  change _ ↔ Tendsto (f ∘ _) _ (𝓝 (f 1))
  simp only [Function.comp_def, map_pow, map_one]

namespace LieSumData
variable {D : LieSumData.{u,a,b,i,j,k} F} {E : LieSumData.{u,c,l,r,s,x} F}
  {c : D.C} {d : E.C} (T : D.StandardChart E c d)

include T in
theorem StandardChart.positive_mass [T2Space E.G] [SecondCountableTopology E.G]
    {m : D.Measures} {n : E.Measures} (hm : m.Standard) (hn : n.Standard) :
    n.dt d (E.positiveSet d) = m.dt c (D.positiveSet c) := by
  let H := stabilizer E.G (E.point d)
  let : LocallyCompactSpace H := (E.closed d).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (E.closed d).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let f := subgroupContinuousMulEquiv T.conjugate _ _ T.mem
  have hp := measurePreserving_of_largestCompact f (m.dt c) (n.dt d) (hm c) (hn d)
  exact powerLimitSet_mass (ringChar 𝓀[F]) f hp.map_eq

end LieSumData

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem cell_power_mass {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    {B : CellRow.{u,i,j,k} M χ} {c : B.C} {m : B.row.Measures}
    (t : OrbitMeasure (groupHaar M) (B.T c)) (A : B.Comparison c m t.ν) :
    m.dt c (B.row.positiveSet c) = t.dh (powerLimitSet (ringChar 𝓀[F]) _) := by
  have hmap := A.map_stabilizer t
  exact (powerLimitSet_mass (ringChar 𝓀[F]) A.stabilizerIso hmap).symm

private theorem mass_orbitAt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {z y : Space G} (e : y = z)
    (t : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) :
    (orbitAt e t).dh (powerLimitSet (ringChar 𝓀[F]) _) =
      t.dh (powerLimitSet (ringChar 𝓀[F]) _) := by
  subst z
  rfl

variable {Γ : Type v} [Group Γ] [Finite Γ] {D D' : BasedDatum.{a,b,c}}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {e' : V ≃ₗ[ℝ] RealCocharacters D'}

namespace LocalLieFamily
variable {C : LocalLevi π ρ S} {C' : LocalLevi π ρ' S'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (U' : LocalLieFamily C' e') (b' : RegularParameter π ρ' S')

/-- Coefficient converting a class to the positive subgroup normalization. -/
def positiveCoeff (c : LeviClasses (U.y b)) : ℂ :=
  (((U.measures b).dt c ((U.family.data b).positiveSet c)).toNNReal : ℂ)

theorem face_positive_mass (c : LeviClasses (U.y b)) :
    (U.faceMeasures h ν hs b).dt c ((U.faceRow h ν hs b).row.positiveSet c) =
      (U.measures b).dt c ((U.family.data b).positiveSet c) := by
  let t := orbitAt (U.facePoint_image h ν hs b c) (U.ambientMeasure b c)
  have hA : Nonempty ((U.faceRow h ν hs b).Comparison c (U.faceMeasures h ν hs b) t.ν) := by
    unfold t
    rw [orbitAt_quotient]
    exact (U.exists_faceMeasures h ν hs b).choose_spec c
  have hcell := cell_power_mass (B := U.faceRow h ν hs b) (c := c)
    (m := U.faceMeasures h ν hs b) t hA.some
  have hamb := mass_orbitAt (U.facePoint_image h ν hs b c) (U.ambientMeasure b c)
  exact hcell.trans hamb

variable {U h ν hs b U' b'} (T : U.FaceIso h ν hs b U' b')

theorem FaceIso.positiveCoeff_eq (hu : U.Standard) (hu' : U'.Standard) (c : LeviClasses (U.y b)) :
    U'.positiveCoeff b' (T.classes c) = U.positiveCoeff b c := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space (U'.family.data b').G := rationalPoint_t2Space F C'.G
  let : SecondCountableTopology (U'.family.data b').G := rationalPoint_secondCountableTopology F C'.G
  have heq := ((T.chart c).positive_mass (U.faceMeasures_standard h ν hs b hu) (hu' b')).trans
    (U.face_positive_mass h ν hs b c)
  exact congrArg (fun z : ℝ≥0∞ => (z.toNNReal : ℂ)) heq

end LocalLieFamily

namespace InducedBlocks.ClassModel
variable {R : Node S} {B : InducedBlocks.{u,x,y} ρ R e} {b : RegularParameter π ρ S}
  (K : B.ClassModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.ClassModel b)

/-- The retained block uses the positive subgroup masses of its standard model. -/
def UsesPositive : Prop := K.coeff = K.U.positiveCoeff (B.datum.restrict.map b)

/-- A geometric face comparison of standard models automatically matches
these coefficients, independently of the correction of representatives. -/
def matchOfPositive (hp : K.UsesPositive) (hp' : K'.UsesPositive)
    (ν : cocharacterLattice K.C.P.torus) (hz : (K.C.direction ν).zeros = A.roots)
    (T : K.U.FaceIso K.pinning ν (A.contains.trans hz.ge) (B.datum.restrict.map b)
      K'.U (B'.datum.restrict.map b)) (hl : T.PreservesLevi)
    (hc : ∀ χ, B.datum.restrict.e (LeviHeight.restrict K.C.P K.C.L χ) =
      B'.datum.restrict.e (LeviHeight.restrict K'.C.P K'.C.L (characterRestrict hl.iso.hom χ))) :
    K.Match A K' where
  ν := ν
  zeros := hz
  face := T
  levi := hl
  characters := hc
  coeff c := by
    unfold UsesPositive at hp hp'
    rw [hp, hp']
    exact T.positiveCoeff_eq K.standard K'.standard c

end InducedBlocks.ClassModel
end Langlands.Endoscopy.Weighted
