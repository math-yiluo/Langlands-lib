import Langlands.Endoscopy.Weighted.CoverOriginal
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof
import Langlands.Representation.Plancherel.RationalNormKernelTopology

/-! # Standard Haar measures on the original centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RationalLie

open Plancherel

/-- The group form of the mass-one convention in `LieSumData.Measures.Standard`. -/
def CompactUnit {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (m : Measure H) : Prop :=
  ∃ K : Subgroup H, IsCompact (K : Set H) ∧
    (∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K) ∧ m (K : Set H) = 1

/-- The normalization passes to the image under any topological group isomorphism. -/
theorem CompactUnit.map {H J : Type*} [Group H] [Group J] [TopologicalSpace H]
    [TopologicalSpace J] [MeasurableSpace H] [MeasurableSpace J] [BorelSpace H] [BorelSpace J]
    {m : Measure H} (hm : CompactUnit m) (f : H ≃ₜ* J) : CompactUnit (m.map f) := by
  obtain ⟨K, hc, ht, hv⟩ := hm
  refine ⟨K.map f.toMulEquiv.toMonoidHom, hc.image f.continuous, ?_, ?_⟩
  · intro L hL y hy
    have h := ht (L.map f.symm.toMulEquiv.toMonoidHom) (hL.image f.symm.continuous)
    exact ⟨f.symm y, h ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩
  · have hf : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
    change (m.map f) (f '' (K : Set H)) = 1
    rwa [hf.map_apply, Set.preimage_image_eq _ f.injective]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {p : Space G →ₗ[F] Space H}

set_option maxHeartbeats 900000 in
/-- Realize the standard measure using the common norm kernel of a torus
representing the full algebraic centralizer. -/
theorem RegularTorus.exists_orbit (M : LocalFieldIntegralModel F G)
    (hG : IsConnectedReductive G) {x : Space G} (hx : RegularTorus x) :
    ∃ m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) x), CompactUnit m.dh := by
  obtain ⟨_, S, t, ht, hr⟩ := hx
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ ht.1
  have : Smooth S.toGrp.X.hom := ht.1.smooth
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F S.toGrp
  let := rationalPoint_locallyCompactSpace F S.toGrp
  let := rationalPoint_secondCountableTopology F S.toGrp
  let : IsCommMonObj S.toGrp.X := S.comm
  let K := rationalCommonNormKernel S.toGrp
  have hc := torusNormKernelCompactness F S.toGrp ht.1
  have ho := isOpen_rationalCommonNormKernel S.toGrp
  let V : TopologicalSpace.PositiveCompacts (rationalPoints S.toGrp) :=
    ⟨⟨K, hc⟩, by rw [ho.interior_eq]; exact ⟨1, K.one_mem⟩⟩
  let dt := Measure.haarMeasure V
  have hv : CompactUnit dt :=
    ⟨K, hc, compactSubgroup_le_rationalCommonNormKernel S.toGrp,
      Measure.haarMeasure_self (K₀ := V)⟩
  obtain ⟨f, _⟩ := (stabilizerStatement G x).2 t ht.2.1 hr
  have := f.isHaarMeasure_map dt
  have := isMulRightInvariant_map f dt
  obtain ⟨ν, hν⟩ := quotient_exists hG (groupHaar M) x (dt.map f)
  exact ⟨{ closed := (stabilizerStatement G x).1, dh := dt.map f, ν := ν, compat := hν }, hv.map f⟩

omit [LocallyOfFiniteType H.X.hom] in
/-- Two original orbits above one projected point have identical conjugated
stabilizer measures under the mass-one convention. -/
theorem OrbitChart.volume_eq (U V : OrbitChart M) (hp : IsCoverLieProjection i M N p)
    (he : p (U.a⁻¹ • U.Y) = p (V.a⁻¹ • V.Y)) (hu : CompactUnit U.m.dh)
    (hv : CompactUnit V.m.dh) : U.volume = V.volume := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  let : LocallyCompactSpace V.torus := V.m.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology V.torus :=
    V.m.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hm := measurePreserving_of_largestCompact (U.equiv V hp he) U.m.dh V.m.dh hu hv
  unfold volume
  rw [← hm.map_eq, Measure.map_map (by fun_prop) hm.measurable]
  congr 1
  funext t
  rw [Function.comp_apply, equiv_apply]
  group

end RationalLie

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {X₀ : Cv.Representatives.{u,v,w,k}}
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,u,e,l} F} {q : Q.L.rows.regular}
  {B₀ : Alignment X₀ (Q := Q) (J := J)}

attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

namespace ClassChart

/-- Construct a chart from the geometric lifts, with standard original orbit measure. -/
theorem exists_standard {y : Fin n} {x : J y} (Y : Space P.D) (hy : RegularTorus Y)
    (r : (B₀.R y).R →* rationalPoints P.D) (h : Lifts B₀ y x r Y) :
    ∃ R : ClassChart B₀ y x, R.Y = Y ∧ R.r = r ∧ CompactUnit R.orbit.dh := by
  obtain ⟨m, hm⟩ := hy.exists_orbit C.model Cv.isCover.isConnectedReductive
  exact ⟨⟨Y, hy, m, r, h⟩, rfl, rfl, hm⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
/-- Agreement across all twists and representatives follows from the standard
normalization on the original classes alone. -/
theorem agrees_of_standard (D : Cv.TorusModel) (hp : CoverLieProjectionStatement.{u})
    (R : ∀ y x, ClassChart B₀ y x) (hm : ∀ y x, CompactUnit (R y x).orbit.dh) : Agrees R := by
  have : CharZero F := T.charZero
  have : Smooth Cv.cover.X.hom := Cv.group.smooth
  obtain ⟨p, hproj⟩ := D.exists_projection hp
  have point (y : Fin n) (x : J y) (c : (B₀.R y).orbit x) :
      X₀.image (label B₀ y x c) = p (((R y x).atRep c).a⁻¹ • (R y x).Y) :=
    chart_point B₀ y x (R y x).r (R y x).Y hproj (R y x).lifts c
  intro y x c y' x' c' he
  exact OrbitChart.volume_eq ((R y x).atRep c) ((R y' x').atRep c') hproj
    ((point y x c).symm.trans ((congrArg X₀.image he).trans (point y' x' c'))) (hm y x) (hm y' x')

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
