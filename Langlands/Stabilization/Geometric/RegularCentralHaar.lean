import Langlands.Stabilization.Geometric.CentralizerUnitMass
import Langlands.Stabilization.Geometric.RegularTranslatedLifts
import Langlands.Stabilization.Geometric.RegularOrbitSupport

/-! Full central invariance of local regular centralizer volumes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.TraceFormula
open Langlands.TraceFormula.Ordinary Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global.AdelicGroupPoints
open MeasureTheory Topology
open scoped CategoryTheory.MonObj Classical

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact orbitMeasurableSpace orbitBorelSpace
  pointSigma pointSigma_borel

namespace Component.StronglyRegular
variable {k : Type u} [NontriviallyNormedField k] [ProperSpace k] [CharZero k]
    {C : Component k} {x : C.points} (hx : C.StronglyRegular x)

include hx in
theorem bounded_centralizer {K : Set C.points} (hK : IsCompact K) :
    ∃ B : Set C.points, IsCompact B ∧ ∀ y ∈ twistedCentralizer (MonoidHom.id _) x,
      y ∈ conjugateInterior K → y ∈ B := by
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
  refine ⟨B,hB,?_⟩
  rintro y hy ⟨z,hz,e⟩
  have h : y ∈ (C.G.pointCentralizer x).carrier (𝟙_ _) := by
    rw [mem_pointCentralizer,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp]
    have eq : y⁻¹ * x * y = x := hy
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at eq
    exact eq.symm
  rw [← hx.represents.2] at h
  exact hb _ (SubgroupFunctor.mem_range.mp h) ⟨z,interior_subset hz,e⟩

include hx in
theorem unit_mass [IsTopologicalGroup C.points] [T2Space C.points]
    [LocallyCompactSpace C.points] [SecondCountableTopology C.points]
    [MeasurableSpace C.points] [BorelSpace C.points]
    {K : Set C.points} (hK : IsCompact K) (hn : K ∈ 𝓝 (1 : C.points)) :
    UnitMass (conjugateInterior K) x (unitImage (conjugateInterior K) x) := by
  obtain ⟨σ,hσ⟩ := exists_unitMass hx.commutative (conjugateInterior_open K).measurableSet
    (conjugateInterior_nhds hn) (hx.bounded_centralizer hK)
  rw [hσ.unitImage_eq]
  exact hσ

end Component.StronglyRegular

namespace HaarFamily
variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} (P : HaarFamily W V)
    (K : ∀ (i : V) (j : (M.localGroup i.val).Index), Set ((M.localGroup i.val).component j).points)

/-- Keep the ambient volumes and fix the centralizer scales by the
conjugates of the interiors of the given neighborhoods. -/
def withUnitVolumes : HaarFamily W V where
  ambient := P.ambient
  haar := P.haar
  right := P.right
  image i j := unitImage (conjugateInterior (K i j))
  finite _ _ _ := unitImage_finite _ _
  transport := by
    intro i j x g z
    have hz (b : ((M.localGroup i.val).component j).points) :
        Commute (rationalPoints.map ((W.localTorus i.val).embed j) z) b :=
      commute_of_mem_center ((W.localTorus i.val).central j _ z) b
    rw [unitImage_central _ _ _ hz]
    exact unitImage_move (conjugateInterior_open _).measurableSet (conjugateInterior_preimage _) x g

theorem withUnitVolumes_central : (P.withUnitVolumes K).CentralImages :=
  fun _ _ a ha x => unitImage_central _ x a ha

theorem unit_mass_at (M : GlobalKGroup F) {v : Place F} {j : (M.localGroup v).Index}
    {x : ((M.localGroup v).component j).points}
    (hx : ((M.localGroup v).component j).StronglyRegular x)
    {S : Set ((M.localGroup v).component j).points} (hc : IsCompact S) (hn : S ∈ 𝓝 1) :
    UnitMass (conjugateInterior S) x (unitImage (conjugateInterior S) x) := by
  cases v with
  | inl w =>
    let : NontriviallyNormedField (AtPlace F (.inl w)) := infiniteCompletionNontriviallyNormedField w
    obtain ⟨_,_⟩ := exists_normedSpace_real_infiniteCompletion w
    have : ProperSpace (AtPlace F (.inl w)) := FiniteDimensional.proper_real w.Completion
    exact hx.unit_mass hc hn
  | inr w =>
    let : NontriviallyNormedField (AtPlace F (.inr w)) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
    have : ProperSpace (AtPlace F (.inr w)) :=
      ProperSpace.of_locallyCompactSpace (AtPlace F (.inr w))
    exact hx.unit_mass hc hn

theorem withUnitVolumes_complete (hc : ∀ i j, IsCompact (K i j))
    (hn : ∀ i j, K i j ∈ 𝓝 1) : (P.withUnitVolumes K).Complete :=
  fun i j _ hx _ => (unit_mass_at M hx (hc i j) (hn i j)).1

theorem exists_central : ∃ Q : HaarFamily W V,
    Q.ambient = P.ambient ∧ Q.Complete ∧ Q.CentralImages := by
  choose K' hc hn using fun (i : V) (j : (M.localGroup i.val).Index) =>
    exists_compact_mem_nhds (1 : ((M.localGroup i.val).component j).points)
  exact ⟨P.withUnitVolumes K',rfl,P.withUnitVolumes_complete K' hc hn,P.withUnitVolumes_central K'⟩

theorem nonempty_central (W : GlobalCentralTorus M) (V : Finset (Place F)) :
    ∃ P : HaarFamily W V, P.Complete ∧ P.CentralImages := by
  obtain ⟨P,_⟩ := nonempty_complete W V
  obtain ⟨Q,_,hQ⟩ := P.exists_central
  exact ⟨Q,hQ⟩

variable {ζ : W.Character} {T : GeometricTests ζ V}

/-- Exact residual basis conditions for these centrally invariant volumes,
including normalization at prescribed simultaneous central offsets. -/
theorem normalization_iff (hp : P.Complete) (hc : P.CentralImages)
    (B : DistributionBasis ζ V T) (z : ζ.RegularStableClass V → W.Points V) :
    (∃ N : B.RegularNormalization, P.OnLifts N ∧ ∀ δ, (N.lifts δ).centralOffset = z δ) ↔
    (∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), B.HasOrbitalIntegral c.val) ∧
      B.stablyNull = B.regularStableKernel ∧ P.MatchesBasis B := by
  constructor
  · rintro ⟨N,hn,_⟩
    exact ⟨N.hasIntegral,N.kernel,hn.matches⟩
  · rintro ⟨ho,hb,hm⟩
    exact DistributionBasis.normalization_of_translates ho (hp.regularImages ζ) hb (.inr ⟨hc,hm⟩) z

end HaarFamily
end Langlands.Stabilization.Geometric
