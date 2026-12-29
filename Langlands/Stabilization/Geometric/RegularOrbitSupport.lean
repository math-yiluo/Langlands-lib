import Langlands.Stabilization.Geometric.RegularCompleteOrbits
import Langlands.Stabilization.Geometric.ToralCompactBound
import Langlands.Stabilization.Geometric.TranslateFinitenessLocal
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality

/-! # Compact support on regular orbits and measured arguments at infinity -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.TraceFormula
open Langlands.TraceFormula.Ordinary Langlands.AlgebraicGeometry.PointTopology
open MeasureTheory Topology
open scoped CategoryTheory.MonObj Classical Pointwise

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact orbitMeasurableSpace orbitBorelSpace

namespace Component.StronglyRegular
variable {k : Type u} [NontriviallyNormedField k] [ProperSpace k] [CharZero k]
    {C : Component k} {x : C.points} (hx : C.StronglyRegular x)

include hx in
theorem bounded_translates {K : Set C.points} (hK : IsCompact K) :
    ∃ B : Set C.points, IsCompact B ∧
      ∀ z : C.points, (∀ g, Commute z g) → ∀ y ∈ K, IsConj x (z * y) → z ∈ B := by
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement k C.G C.reductive.isAffineHom inferInstance
  let t := rationalPoints.map hx.inclusion
  have comm : ∀ a ∈ t.range, ∀ b ∈ t.range, Commute a b := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (Commute.all a b).map t
  have semi : ∀ a ∈ t.range, Lie.IsGeometricallySemisimpleMatrix (ρ.rationalMatrix a).val := by
    rintro _ ⟨a,rfl⟩
    have h := TranslateFiniteness.isGeometricallySemisimple_rationalMatrix
      hx.2.isMultiplicativeType (ρ.restrict hx.inclusion) a
    rw [MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  obtain ⟨B,hB,hb⟩ := ToralCompactBound.compact_classes ρ.rationalMatrix
    (ρ.isClosedEmbedding_rationalMatrix hρ) t.range comm semi hK
  refine ⟨_,hB.image (show Continuous (fun b : C.points => x * b⁻¹) from
    continuous_const.mul continuous_inv),?_⟩
  intro z hz y hy he
  have hm : z⁻¹ * x ∈ t.range := by
    have h : z⁻¹ * x ∈ (C.G.pointCentralizer x).carrier (𝟙_ _) := by
      rw [mem_pointCentralizer,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp]
      exact ((hz x).inv_left.mul_left (Commute.refl x)).eq
    rw [← hx.represents.2] at h
    exact SubgroupFunctor.mem_range.mp h
  refine ⟨z⁻¹ * x,hb _ hm ⟨y,hy,?_⟩,by simp⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  refine isConj_iff.mpr ⟨g,?_⟩
  rw [← mul_assoc,← (hz g).inv_left.eq,mul_assoc,mul_assoc,← mul_assoc g x,hg,inv_mul_cancel_left]

include hx in
theorem compact_on_orbit [IsTopologicalGroup C.points]
    {Z : Subgroup C.points} (hc : ∀ z ∈ Z, ∀ g, Commute z g)
    {f : C.points → ℂ} (hf : HasCompactSupportModulo Z f)
    (he : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) x id)) :
    HasCompactSupport (twistedOrbitFunction (MonoidHom.id _) x f) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨B,hB,hb⟩ := hx.bounded_translates hK
  refine (he.isCompact_preimage (hB.mul hK)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ ((hB.mul hK).isClosed.preimage he.continuous))
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    change f (g⁻¹ * x * g) ≠ 0 → g⁻¹ * x * g ∈ B * K
    intro hn
    obtain ⟨z,hz,y,hy,e⟩ := hf (subset_tsupport f hn)
    refine ⟨z,hb z (hc z hz) y hy (isConj_iff.mpr ⟨g⁻¹,?_⟩),y,hy,e⟩
    rw [inv_inv]
    exact e.symm

end Component.StronglyRegular

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}

theorem smooth_arch_continuous (w : InfinitePlace F)
    {f : (M.localGroup (.inl w)).toMultipleGroup.points → ℂ}
    (hf : SmoothFactor M (.inl w) f) (j : (M.localGroup (.inl w)).Index) :
    Continuous (fun x => f ⟨j,x⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨I,_,c,φ,hc,hφ,h⟩ := hf j x
  have hcont (i : I) : Continuous (c i) := by
    obtain ⟨a,n,ρ,r,s,hc⟩ := hc i
    rw [funext hc]
    exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      ((ρ.continuous_rationalMatrix_entry r s).comp (continuous_const.mul continuous_id))
  exact (hφ.continuous.comp (continuous_pi hcont)).continuousAt.congr (h.mono fun _ e => e.symm)

def measuredArch (ζ : W.Character) (K : ArchCompact W V)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ V) {j : (M.localGroup (.inl w)).Index}
    {x : ((M.localGroup (.inl w)).component j).points}
    (hx : ((M.localGroup (.inl w)).component j).StronglyRegular x)
    (m : QuotientMeasure x) : FactorOrbit ζ K ⟨.inl w,hw⟩ where
  j := j
  x := x
  m := m
  integrable a := by
    let : NontriviallyNormedField (AtPlace F (.inl w)) := infiniteCompletionNontriviallyNormedField w
    obtain ⟨_,_⟩ := exists_normedSpace_real_infiniteCompletion w
    have : ProperSpace (AtPlace F (.inl w)) := FiniteDimensional.proper_real w.Completion
    have he := regular_closedEmbedding M hx
    have hZ : ∀ z ∈ LocalLeviTests.centralImage W (.inl w) j, ∀ g, Commute z g := by
      rintro _ ⟨z,rfl⟩ g
      exact commute_of_mem_center ((W.localTorus (.inl w)).central j _ z) g
    have hs := hx.compact_on_orbit hZ (a.property.2 j) he
    have ha := smooth_arch_continuous w a.property.1.smooth j
    have hcont : Continuous (twistedOrbitFunction (MonoidHom.id _) x (fun y => a.val ⟨j,y⟩)) := by
      have e : twistedOrbitFunction (MonoidHom.id _) x (fun y => a.val ⟨j,y⟩) =
          (fun y => a.val ⟨j,y⟩) ∘ twistedOrbitFunction (MonoidHom.id _) x id := by
        funext q
        exact Quotient.inductionOn q fun _ => rfl
      rw [e]
      exact ha.comp he.continuous
    have : IsFiniteMeasureOnCompacts m.ν := m.regular.toIsFiniteMeasureOnCompacts
    exact hcont.integrable_of_hasCompactSupport hs

open Langlands.Endoscopy.SimultaneousTransfer

variable (hζ : ζ.IsUnitary) (K : ArchCompact W V) (frame : V → HaarFrame.{u})

/-- Every strongly regular point as a measured argument on its own component. -/
def regularPlaces (hζ : ζ.IsUnitary) : LeviMeasuredPlaces.{u,u} ζ K where
  unitary := hζ
  frame := frame
  arch w _ := Σ j, {x // ((M.localGroup (.inl w)).component j).StronglyRegular x}
  orbit w hw a := measuredArch ζ K w hw a.2.property (regular_measure M a.2.property).some
  indices v _ j := {x // ((M.localGroup (.inr v)).component j).StronglyRegular x}
  finite _ _ _ a := measuredFinite M a.property (regular_measure M a.property).some

theorem regularPlaces_cover : (regularPlaces K frame hζ).CoversRegular := by
  rintro ⟨w|v,hv⟩ j x hx
  · exact ⟨⟨j,x,hx⟩,rfl⟩
  · exact ⟨⟨j,x,hx⟩,rfl⟩

def regularIndexEquiv (i : V) : ((regularPlaces K frame hζ).places.tests i).Index ≃
    (Σ j, {x // ((M.localGroup i.val).component j).StronglyRegular x}) := by
  rcases i with ⟨w|v,hv⟩ <;> exact Equiv.refl _

theorem regularIndexEquiv_point (i : V) (q : ((regularPlaces K frame hζ).places.tests i).Index) :
    let a := (regularPlaces K frame hζ).argument i q
    let b := regularIndexEquiv hζ K frame i q
    (⟨a.j,a.y⟩ : (M.localGroup i.val).toMultipleGroup.points) = ⟨b.1,b.2.val⟩ := by
  rcases i with ⟨w|v,hv⟩ <;> rfl

end Langlands.Stabilization.Geometric
