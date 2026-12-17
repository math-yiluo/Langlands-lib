import Langlands.Endoscopy.StableOrbit.SchemeFamily
import Langlands.Endoscopy.StableOrbit.NormalizationProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.IntegralModel.FixedHaar
import Langlands.GroupScheme.IntegralModel.LieSections
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Stable orbital integral of the integral Lie test -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel Topology

universe u

namespace Langlands.GroupScheme.GaloisPoint

/-- For the Krull topology the orbit map of each coefficient point is locally constant. -/
theorem conjugate_isLocallyConstant (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (g : G.affinePoints (CommAlgCat.of k L)) :
    IsLocallyConstant (fun σ : L ≃ₐ[k] L => conjugate k L G σ g) := by
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms k L
    (fun _ : PUnit.{u+1} => coordinates k G L g)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ho : IsOpen ((fun τ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set (L ≃ₐ[k] L))) :=
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with τ hτ
  have he : conjugate k L G (σ⁻¹ * τ) g = g := by
    apply (coordinates k G L).injective
    ext a
    rw [coordinates_conjugate]
    exact DFunLike.congr_fun (hfix _ hτ PUnit.unit) a
  simpa only [← conjugate_mul, mul_inv_cancel_left] using congrArg (conjugate k L G σ) he

end Langlands.GroupScheme.GaloisPoint

namespace Langlands.Ngo

open Endoscopy.ActionOrbital Endoscopy.StableOrbit Endoscopy.TwistedConjugacy

variable {k : Type u} [Field k] [ValuativeRel k] {G : GroupScheme (Spec (CommRingCat.of k))}
  (M : IntegralModel ↥𝒪[k] k G) (V : RelativeVector M.group) (W : RelativeVector G)
  (L : Type u) [Field L] [Algebra k L]

local notation "X" => (cover k L ⟶ W.X)
local notation "Y" => (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ W.X)
local notation "B" => G.affinePoints (CommAlgCat.of k L)
local notation "F" => fixedGroup (L ≃ₐ[k] L) B

/-- On the geometric orbit the unit test uses the extensions of rational
integral Lie points from the model over the base valuation ring. -/
def lieUnitSet : Set X := (fun x : Y => sectionProjection L k ≫ x) '' M.integralLiePoints V W

theorem mem_lieUnitSet (x : Y) :
    sectionProjection L k ≫ x ∈ lieUnitSet M V W L ↔ x ∈ M.integralLiePoints V W := by
  have : Epi (sectionProjection L k) := by
    have := FieldPoints.effectiveEpi_specMap k L
    have : Epi (sectionProjection L k).left := inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    exact Over.epi_of_epi_left _
  constructor
  · rintro ⟨y, hy, he⟩
    exact ((cancel_epi (sectionProjection L k)).mp he) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem lieUnitTest_apply (x : Y) :
    unitTest (lieUnitSet M V W L) (sectionProjection L k ≫ x) = unitTest (M.integralLiePoints V W) x := by
  classical
  simp only [unitTest, Set.indicator_apply, mem_lieUnitSet]

variable [TopologicalSpace k] [IsNonarchimedeanLocalField k] [TopologicalSpace L]
  [IsGalois k L] [IsAffine G.X.left] (h : IsInducing (algebraMap k L))

local instance : TopologicalSpace B := G.affinePointsTopologicalSpace _
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private theorem rationalFixed_val (g : rationalPoints G) :
    (GaloisPoint.rationalFixedHomeomorph k L G h g).val = sectionProjection L k ≫ g := by
  change GaloisPoint.extend k L G (rationalCoeffEquiv k G g) = _
  apply Over.OverMorphism.ext
  change baseMap k L ≫ (rationalCoeffEquiv k G g).left = _
  rw [rationalCoeffEquiv_left]
  rfl

theorem act_mem_lieUnitSet {g : F} (hg : g ∈ M.fixedIntegral L h) {x : X}
    (hx : x ∈ lieUnitSet M V W L) : W.adjointAction.act g.val x ∈ lieUnitSet M V W L := by
  obtain ⟨a, rfl⟩ := (GaloisPoint.rationalFixedHomeomorph k L G h).surjective g
  obtain ⟨x, hx, rfl⟩ := hx
  rw [rationalFixed_val, ← SchemeAction.naturality]
  exact (mem_lieUnitSet M V W L _).mpr (M.act_mem_integralLiePoints V W
    ((M.mem_fixedIntegral L h a).mp hg) hx)

theorem lieUnitTest_act {g : F} (hg : g ∈ M.fixedIntegral L h) (x : X) :
    unitTest (lieUnitSet M V W L) (W.adjointAction.act g.val x) = unitTest (lieUnitSet M V W L) x := by
  classical
  have he : W.adjointAction.act g.val x ∈ lieUnitSet M V W L ↔ x ∈ lieUnitSet M V W L := by
    refine ⟨fun hx => ?_, act_mem_lieUnitSet M V W L h hg⟩
    have hi := act_mem_lieUnitSet M V W L h ((M.fixedIntegral L h).inv_mem hg) hx
    change W.adjointAction.act (g.val⁻¹) _ ∈ _ at hi
    rwa [← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one] at hi
  simp only [unitTest, Set.indicator_apply, he]

section Integral

attribute [local instance] RelativeVector.affine

variable [LocallyOfFiniteType G.X.hom] [IsTopologicalRing L] [T2Space L]
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ W.X) {J : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of k))) ≅ fibreGroup W.adjointAction x)

local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
local instance : MeasurableSpace F := borel _
local instance : IsTopologicalGroup B := affinePointsIsTopologicalGroup G (CommAlgCat.of k L)
local instance : IsTopologicalGroup (rationalPoints J.toGrp) := rationalPoint_isTopologicalGroup k J.toGrp
local instance : BorelSpace F := ⟨rfl⟩
local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩

/-- The model normalization in the fixed group used by stable orbital integrals. -/
def lieGroupHaar : Measure F := M.fixedHaar L h

instance lieGroupHaar_isHaarMeasure : (lieGroupHaar M L h).IsHaarMeasure :=
  M.fixedHaar_isHaarMeasure L h

/-- The compact open subgroup in the same coordinates as the action. -/
def lieIntegralSubgroup : OpenSubgroup F := M.fixedIntegral L h

omit [LocallyOfFiniteType G.X.hom] [IsTopologicalRing L] [T2Space L] in
theorem lieIntegralSubgroup_compact : IsCompact (lieIntegralSubgroup M L h : Set F) :=
  M.fixedIntegral_compact L h

omit [LocallyOfFiniteType G.X.hom] [T2Space L] in
theorem lieGroupHaar_self : lieGroupHaar M L h (lieIntegralSubgroup M L h : Set F) = 1 :=
  M.fixedHaar_self L h

omit [T2Space L] in
theorem lieGroupHaar_eq_iff (dg : Measure F) [dg.IsHaarMeasure] :
    lieGroupHaar M L h = dg ↔ dg (lieIntegralSubgroup M L h : Set F) = 1 :=
  @IntegralModel.fixedHaar_eq_iff k _ _ _ _ G _ M L _ _ _ _ h _ _ dg
    (inferInstanceAs dg.IsHaarMeasure)

open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily in
omit [T2Space L] in
/-- For a connected reductive group, unimodularity in affine coordinates
transports to the fixed subgroup used to define orbital integrals. -/
theorem lieGroupHaar_right (hG : IsConnectedReductive G) :
    (lieGroupHaar M L h).IsMulRightInvariant := by
  have := hG.isAffineHom
  let e : F ≃ₜ* rationalPoints G := (GaloisPoint.rationalFixedHomeomorph k L G h).symm
  let := rationalPoint_locallyCompactSpace k G
  let := rationalPoint_secondCountableTopology k G
  have : LocallyCompactSpace F := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology F := e.toHomeomorph.isEmbedding.secondCountableTopology
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
  intro g
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of k k)) := G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup (G.affinePoints (CommAlgCat.of k k)) :=
    G.affinePointsIsTopologicalGroup _
  let f := e.trans (rationalPointContinuousMulEquiv k G)
  have : LocallyCompactSpace (G.affinePoints (CommAlgCat.of k k)) :=
    f.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : T2Space (G.affinePoints (CommAlgCat.of k k)) := G.affinePointsT2Space _
  have hdet : Lie.adjointDeterminantCharacter G = 0 :=
    Lie.connectedReductiveAdjointDeterminant_of_centralDerivedProduct
      reductiveCentralDerivedProduct k G hG
  rw [← modularCharacter_continuousMulEquiv f g]
  exact affinePoints_modularCharacter_eq_one k G hG.smooth hdet (f g)

variable [(lieGroupHaar M L h).IsMulRightInvariant] (dt : Measure (rationalPoints J.toGrp)) [dt.IsHaarMeasure]

set_option maxHeartbeats 900000 in
/-- The unit stable integral of the Lie action for the mass-one group measure
and the specified measure on the identified commutative stabilizer. -/
def stableLieIntegral :
    letI := galoisOnSections L W.X
    letI := actionOnSections L W.adjointAction
    ∀ [Finite (RationalClasses B (fixedSection L x))], ℂ := by
  let := galoisOnSections L W.X
  let := actionOnSections L W.adjointAction
  intro hf
  exact stableSectionIntegral L W.adjointAction x j h (lieGroupHaar M L h) dt
    (unitTest (lieUnitSet M V W L))

set_option maxHeartbeats 900000 in
theorem stableLieIntegral_eq :
    letI := galoisOnSections L W.X
    letI := actionOnSections L W.adjointAction
    ∀ [Finite (RationalClasses B (fixedSection L x))] (A : OrbitalFamily B (fixedSection L x)),
      IsNormalized B (fixedSection L x) (sectionIsotropy L W.adjointAction x j)
        (lieGroupHaar M L h) dt A →
      stableLieIntegral M V W L h x j dt =
        stableOrbitalIntegral B (fixedSection L x) A (unitTest (lieUnitSet M V W L)) := by
  let := galoisOnSections L W.X
  let := actionOnSections L W.adjointAction
  intro hf A ha
  exact stableSectionIntegral_eq L W.adjointAction x j h (lieGroupHaar M L h) dt
    orbitalTransport (GaloisPoint.conjugate_isLocallyConstant k L G) A ha (unitTest (lieUnitSet M V W L))

end Integral
end Langlands.Ngo
