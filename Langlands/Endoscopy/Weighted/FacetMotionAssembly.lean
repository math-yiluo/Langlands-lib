import Langlands.Endoscopy.Weighted.FacetMotionTransfer
import Langlands.Endoscopy.Weighted.FacetMotionLift
import Langlands.Endoscopy.Weighted.FacetMotionKernel
import Langlands.Endoscopy.Weighted.FacetMotionContraction
import Langlands.Endoscopy.Weighted.FacetNormalizerMotionReduction
import Langlands.Endoscopy.Weighted.FacetDirectionNormalizer
import Langlands.Endoscopy.Weighted.FacetShiftedIntegral
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetDirectionKernelParametersProof
import Langlands.Endoscopy.Weighted.FacetExtensionProof
import Langlands.Endoscopy.Weighted.FacetTameRepresentativeProof

/-! # From transfer of a constrained fibre to paired motion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {C : Chart R P} {E : Chart R P'} {t : Transport R k}
  {m : rationalPoints C.G} {m' : rationalPoints E.G}
  {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}

private theorem exists_transported_pair (hm : C.NormalizesSplitTorus m) (ht : C.Realizes t)
    (l : D.X →ₗ[ℤ] ℤ) (hl : ∀ τ χ, l (t.weight τ χ) = l χ) :
    ∃ l' : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l' (t.weight τ χ) = l' χ) ∧
      C.TransportsPair (geometricPoint C.G m) l l' := by
  obtain ⟨l', hl', he⟩ := hm.conjugatesDirections ht l hl
  exact ⟨l', hl', fun s => he s _ _ (C.characterValue_directionPoint l s)
    (C.characterValue_directionPoint l' s)⟩

/-- Take the graph of conjugation on invariant cocharacters. Surjectivity
comes from the inverse normalizer. -/
theorem NormalizesSplitTorus.exists_directionRelation (hm : C.NormalizesSplitTorus m)
    (ht : C.Realizes t) :
    ∃ L, t.DirectionRelation L ∧ ∀ l l', L l l' → C.TransportsPair (geometricPoint C.G m) l l' := by
  let L := fun l l' : D.X →ₗ[ℤ] ℤ => (∀ τ χ, l (t.weight τ χ) = l χ) ∧
    (∀ τ χ, l' (t.weight τ χ) = l' χ) ∧ C.TransportsPair (geometricPoint C.G m) l l'
  refine ⟨L, ⟨fun hl => ⟨hl.1, hl.2.1⟩, ?_, ?_⟩, fun _ _ hl => hl.2.2⟩
  · intro l hl
    obtain ⟨l', hl', he⟩ := exists_transported_pair hm ht l hl
    exact ⟨l', hl, hl', he⟩
  · intro l' hl'
    obtain ⟨l, hl, he⟩ := exists_transported_pair hm.inv ht l' hl'
    refine ⟨l, hl, hl', ?_⟩
    simpa only [map_inv, inv_inv] using he.inv

/-- A point with all the prescribed pairs normalizes the split torus and
induces the same action as the original point on integral directions. -/
theorem normalizer_of_directionRelation (ht' : E.Realizes t) (ha' : E.MaxApartment)
    (hL : t.DirectionRelation L) (hl : ∀ l l', L l l' → C.TransportsPair (geometricPoint C.G m) l l')
    (hl' : ∀ l l', L l l' → E.TransportsPair (geometricPoint E.G m') l l') :
    E.NormalizesSplitTorus m' ∧ C.MatchingCocharacters E t m m' := by
  refine ⟨normalizesSplitTorus_of_directions ht' ha' ?_ ?_, ?_⟩
  · intro l hf
    obtain ⟨n, hn⟩ := hL.forward l hf
    exact ⟨n, (hL.fixed hn).2, (hl' _ _ hn).eval⟩
  · intro n hf
    obtain ⟨l, hn⟩ := hL.backward n hf
    refine ⟨l, (hL.fixed hn).1, ?_⟩
    rw [map_inv]
    exact (hl' _ _ hn).inv.eval
  · intro l hf
    obtain ⟨n, hn⟩ := hL.forward l hf
    exact ⟨n, (hL.fixed hn).2, (hl _ _ hn).at_uniformizer, (hl' _ _ hn).at_uniformizer⟩

end Chart

/-- Comparison at a prescribed pair of tame endpoints, conditional on geometric
lifting and descent in the constrained fibre and extension of motion. -/
theorem tameNormalizerMotion_of_fibre (hgeom : MotionGeometricLiftStatement.{i,x,y,r,u,u'})
    (hpar : MotionTameParametersStatement.{i,x,y,r,u'})
    (hext : FacetExtensionStatement.{i,x,y,r,u'}) : TameNormalizerMotionStatement.{i,x,y,r,u,u'} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ F' _ _ _ _ A B P A' B' P' W t t₀ h C C₀ E E₀ j j'
    hres ht ht' ht₀ ht₀' hn hn' hn₀ hn₀' hj hj' hmax hmax' hmax₀ hmax₀' f f₀ b b₀ m hm
    v w hv₀ hw₀ hv hw hd hg hg₀
  obtain ⟨S, hs, hsr, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank
    hp hr hn₀
  obtain ⟨M⟩ := originModelExistence hp hr hn₀ S hs
  obtain ⟨M'⟩ := originModelExistence hp hr hn₀' S hs
  have hst := splitRealization hp hr hn₀ ht₀ hv₀ (fun i => hv _) S hs hsr
  obtain ⟨a₁, ha₁⟩ := C₀.exists_fullShift hv
  obtain ⟨a₂, ha₂⟩ := C₀.exists_fullShift hw
  obtain ⟨a₁', ha₁'⟩ := E₀.exists_fullShift hv
  obtain ⟨a₂', ha₂'⟩ := E₀.exists_fullShift hw
  obtain ⟨s, hs₀⟩ := M.shifted_integral ht₀ hv hw ha₁ ha₂ hd hg₀
  have hgen := (MulEquiv.symm_apply_eq (sectionsEquiv C₀.G)).mpr hs₀
  have hx : M.ShiftedFibre a₁ a₂ (M.reduce s) (geometricPoint C₀.G (rationalPoints.map j m)) :=
    ⟨s, hgen, rfl⟩
  obtain ⟨L, hL, hl⟩ := hm.exists_directionRelation ht
  obtain ⟨m', ⟨s', hs₀', hr'⟩, hl'⟩ := M.exists_motion_partner M' hgeom hpar hp hr hres
    ht' ht₀ ht₀' hn hn' hn₀ hn₀' hj hj' hmax' hmax₀' hs hsr hst hv₀ hw₀ hd ha₁ ha₂ ha₁' ha₂'
    hL hx hl
  obtain ⟨hm', hc⟩ := Chart.normalizer_of_directionRelation ht' hmax' hL hl hl'
  have hg₀' : E₀.Carries v w (rationalPoints.map j' m') :=
    M'.carries_of_shifted_integral hv hw ha₁' ha₂' ⟨s', (MulEquiv.symm_apply_eq _).mp hs₀'⟩
  have hg' := (hext hp hr W t₀ hn₀' ht₀' h j' hj' v w hv₀ hw₀ m').mp hg₀'
  have h₁ : C₀.ReducesMotion S v w (rationalPoints.map j m) (M.reduce s) :=
    ⟨M, a₁, a₂, s, ha₁.shift, ha₂.shift, hgen, rfl⟩
  have h₂ : E₀.ReducesMotion S v w (rationalPoints.map j' m') (M.reduce s) :=
    ⟨M', a₁', a₂', s', ha₁'.shift, ha₂'.shift, hs₀', hr'⟩
  exact ⟨m', hm', hc, hg', hg₀', h₁.leading_eq_restrict h₂ hj hj' f b, h₁.leading_eq h₂ f₀ b₀⟩

/-- The comparison for all positions follows by extending the tame comparison. -/
theorem normalizerPairedMotion_of_fibre (hgeom : MotionGeometricLiftStatement.{i,x,y,r,u,u'})
    (hpar : MotionTameParametersStatement.{i,x,y,r,u'})
    (hext : FacetExtensionStatement.{i,x,y,r,u}) (hext' : FacetExtensionStatement.{i,x,y,r,u'})
    (hrep : FacetTameRepresentativeStatement.{i,x,y,r,u}) :
    NormalizerPairedMotionStatement.{i,x,y,r,u,u'} :=
  normalizerPairedMotion_of_tame hrep hext (tameNormalizerMotion_of_fibre hgeom hpar hext')

/-- The geometric and descent comparisons use only one-field inputs at
this stage. The parameters are needed in the target
field, the choice of representatives in the source field. -/
theorem normalizerPairedMotion_of_integral (hi : OriginIntegralRestrictionStatement.{i,x,y,r,u})
    (hi' : OriginIntegralRestrictionStatement.{i,x,y,r,u'})
    (hpar : DirectionKernelParametersStatement.{i,x,y,r,u'})
    (hext : FacetExtensionStatement.{i,x,y,r,u}) (hext' : FacetExtensionStatement.{i,x,y,r,u'})
    (hrep : FacetTameRepresentativeStatement.{i,x,y,r,u}) :
    NormalizerPairedMotionStatement.{i,x,y,r,u,u'} :=
  let h : OriginRestrictionStatement.{i,x,y,r,u} := originRestriction_of_integral hi
  let h' : OriginRestrictionStatement.{i,x,y,r,u'} := originRestriction_of_integral hi'
  normalizerPairedMotion_of_fibre (motionGeometricLift_of_originRestriction h h')
    (motionTameParameters_of_directionKernel h' hpar) hext hext' hrep

/-- After comparing the integral models, only the parameters,
extension and initial representative theorems are needed. -/
theorem normalizerPairedMotion_of_parameters
    (hpar : DirectionKernelParametersStatement.{i,x,y,r,u'})
    (hext : FacetExtensionStatement.{i,x,y,r,u}) (hext' : FacetExtensionStatement.{i,x,y,r,u'})
    (hrep : FacetTameRepresentativeStatement.{i,x,y,r,u}) :
    NormalizerPairedMotionStatement.{i,x,y,r,u,u'} :=
  normalizerPairedMotion_of_integral originIntegralRestriction originIntegralRestriction
    hpar hext hext' hrep

/-- Paired motion in both charts and compatibility of the two leading actions. -/
theorem normalizerPairedMotion : NormalizerPairedMotionStatement.{i,x,y,r,u,u'} :=
  normalizerPairedMotion_of_parameters directionKernelParameters facetExtensionStatement
    facetExtensionStatement facetTameRepresentative

end Langlands.Endoscopy.Weighted.Facet
