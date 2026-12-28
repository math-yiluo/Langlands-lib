import Langlands.Endoscopy.Weighted.LocalOrbitSection
import Langlands.Endoscopy.Weighted.LieSectionCentralizer
import Langlands.Endoscopy.Weighted.LieSectionIntegralProof
import Langlands.Endoscopy.Nonstandard.FullLeviClassPoints
import Langlands.Ngo.LieSectionCoordinatesProof
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Comparing the unit sum at the identity embedding with a stable Lie section -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration Langlands.Ngo
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open StableOrbit TwistedConjugacy ActionOrbital GeometricLie RationalLie LocalGalois.Separable

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RelativeVector.affine

private theorem compatible_congr {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [MeasurableSpace R] [BorelSpace R] {H : Subgroup R} [MeasurableSpace H] [BorelSpace H]
    [MeasurableMul H] {dg : Measure R} {ds dt : Measure H} [ds.IsMulRightInvariant]
    [dt.IsMulRightInvariant] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {ν : Measure (LeftQuotient H)} (hm : IsCompatible H dg ds ν) (he : ds = dt) :
    IsCompatible H dg dt ν := by
  subst dt
  exact hm

private theorem map_transport {A B H : Type*} [Group A] [Group B] [Group H]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace H]
    [BorelSpace A] [BorelSpace B] [BorelSpace H] (e : A ≃ₜ* B) (f : A ≃ₜ* H)
    (dt : Measure A) : dt.map f = (dt.map e).map (e.symm.trans f) := by
  have he : Measurable (e : A → B) := e.continuous.measurable
  have hf : Measurable (e.symm.trans f : B → H) := (e.symm.trans f).continuous.measurable
  rw [Measure.map_map hf he]
  exact congrArg (fun g => dt.map g) (funext fun t => by
    simp only [Function.comp_apply, ContinuousMulEquiv.trans_apply, e.symm_apply_apply])

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance : MeasurableSpace (rationalPoints G) := borel _
local instance : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
local instance [LocallyOfFiniteType J.X.hom] : IsTopologicalGroup (rationalPoints J.toGrp) :=
  rationalPoint_isTopologicalGroup F J.toGrp

/-- Abstract the family of representatives so that replacing all of them
at once also replaces the dependent family of quotient spaces. -/
private def UnitFormula [LocallyOfFiniteType J.X.hom] (B : IntegralModel ↥𝒪[F] F G)
    {C : Type} [Finite C] (p : C → Space G)
    (dt : pointMeasure J) [dt.IsHaarMeasure] (z : ℂ) : Prop :=
  let H := fun c => stabilizer (rationalPoints G) (p c)
  letI : ∀ c, MeasurableSpace (LeftQuotient (H c)) := fun _ => borel _
  letI : ∀ c, BorelSpace (LeftQuotient (H c)) := fun _ => ⟨rfl⟩
  ∀ (ν : ∀ c, Measure (LeftQuotient (H c))),
    (∀ c, ∃ e : rationalPoints J.toGrp ≃ₜ* H c,
      letI := isMulRightInvariant_map e dt
      IsCompatible (H c) (groupHaar B) (dt.map e) (ν c)) →
    letI := Fintype.ofFinite C
    (∑ c, orbitalIntegral (rationalPoints G) (p c) (ν c) (unitTest (lattice B))) = z

private def pointEquiv {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (a : T.toGrp ≅ J.toGrp) : rationalPoints T.toGrp ≃ₜ* rationalPoints J.toGrp where
  toMulEquiv := rationalPoints.mapEquiv a
  continuous_toFun := continuous_rationalPointMap F a.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F a.inv.hom.hom

/-- The integral compares the same rational classes at the identity embedding,
with the torus measure transported along the specified isomorphism. -/
theorem localOrbitSection : LocalOrbitSectionStatement := by
  intro F _ _ _ _ G _ _ _ _ hG B U W x O T J _ _ _ hJ φ i hi
  let a : T.toGrp ≅ J.toGrp := ⟨CommGroupScheme.groupHom φ.hom, CommGroupScheme.groupHom φ.inv,
    congrArg Additive.toMul φ.hom_inv_id, congrArg Additive.toMul φ.inv_hom_id⟩
  let j := a.symm ≪≫ LieSection.fibreIso W x i hi
  let K := SeparableClosure F
  let : TopologicalSpace K := sepClosureTopology F
  let : IsTopologicalRing K := by let := sepClosureNormedField F; exact inferInstance
  let : T2Space K := by let := sepClosureNormedField F; exact inferInstance
  have hind : IsInducing (algebraMap F K) := by
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_ultrametric F
    let := LocalGalois.localNormedField_complete F
    let := sepClosureNormedField F
    let := spectralNorm.normedAlgebra F K
    exact (algebraMap_isometry F K).isEmbedding.isInducing
  let := O.finite
  have h := lieSectionIntegral lieSectionCoordinates hG B U W K hind x hJ j O.A
  refine ⟨j, h.1, ?_⟩
  intro s dt hdt
  let e := pointEquiv (T := T) (J := J) a
  have : IsTopologicalGroup (rationalPoints T.toGrp) :=
    IsInducing.isTopologicalGroup e.toMulEquiv e.toHomeomorph.isInducing
  have he := e.isHaarMeasure_map dt
  refine ⟨dt.map e, he, rfl, ?_⟩
  have hsum : UnitFormula (J := J) B (point K G (𝟙 G) x O.A) (dt.map e)
      (s.orbital (dt.map e)) := by
    rw [show point K G (𝟙 G) x O.A = fun c => endpoint K G x (O.A.repr c) from
      funext (FullLevi.point_id x O.A)]
    exact @h.2 h.1 (dt.map e) he
  intro D V _ _ _ _ _ pr dv _ m f hm
  refine hsum m.ν fun c => ⟨e.symm.trans (f c), ?_⟩
  let H := stabilizer (rationalPoints G) (point K G (𝟙 G) x O.A c)
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let := isMulRightInvariant_map (e.symm.trans (f c)) (dt.map e)
  let := m.right c
  exact compatible_congr (H := H) (m.compatible c) ((hm c).trans (map_transport e (f c) dt))

end
end Langlands.Endoscopy.Weighted
