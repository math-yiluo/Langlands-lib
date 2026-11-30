import Langlands.Geometry.Building.MoyPrasadRootBlockLieCoordinates
import Langlands.GroupScheme.Rational.RootSubgroupWeightCoordinates
import Langlands.GroupScheme.Rational.VectorPointLieEquiv
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.Rational.RelativeRootMultiples
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # The point-to-Lie map of a root group without higher roots -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- Rational points of a group over a field `k` are its points with coefficients in the
`k`-algebra `k`. -/
def rationalAffinePointsEquiv {k : Type u} [Field k]
    (U : GroupScheme (Spec (CommRingCat.of k))) :
    rationalPoints U ≃* Lie.AffinePoints U k :=
  CocharacterSplitting.precompEquiv (ringTestSelfIso k)

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

theorem relativeRoot_ne_zero (α : relativeRoots P.i) : α.1 ≠ 0 :=
  α.2.1

/-- Chosen weight coordinates on the root group of a relative root without higher roots. -/
def rootGroupWeightCoordinates (α : relativeRoots P.i)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1) :=
  letI : Smooth G.X.hom := P.isConnectedReductive.smooth
  RelativeRoot.weightVectorCoordinatesOfNoHigherRoots P.isMaximalSplitTorus.isSplitSubtorus.1
    P.i (P.relativeRoot_ne_zero α) hhigh (P.rootGroupInclusion_isRepresentedBy α)

/-- The point-to-Lie identification `U_a(F) ≅ Lie(U_a)` of the chosen root group, in the
canonical linear structure of its weight coordinates. -/
def rootGroupPointLie (α : relativeRoots P.i) (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1) :
    Additive (rationalPoints (P.rootGroupScheme α)) ≃+ GenericLie 𝒪[F] (P.rootGroupScheme α) :=
  (((rationalAffinePointsEquiv (P.rootGroupScheme α)).toAdditive).trans
    (RelativeRoot.vectorPointLieEquiv (P.rootGroupWeightCoordinates α hhigh).2.1
      (P.rootGroupWeightCoordinates α hhigh).2.2.1 (CommAlgCat.of F F))).trans
    (AddEquiv.refl _)

theorem mem_rootGroupPoints_iff_exists (α : relativeRoots P.i) (g : rationalPoints G) :
    g ∈ rootGroupPoints P.i α.1 ↔
      ∃ u : rationalPoints (P.rootGroupScheme α), rationalPoints.map (P.rootGroupInclusion α) u = g := by
  change g ∈ (RelativeRoot.subgroup P.i α.1).carrier (Over.mk (𝟙 _)) ↔ _
  rw [← (P.rootGroupInclusion_isRepresentedBy α).2]
  rfl

theorem rationalPoints_map_rootGroupInclusion_injective (α : relativeRoots P.i) :
    Function.Injective (rationalPoints.map (P.rootGroupInclusion α)) := by
  have : Mono (P.rootGroupInclusion α).hom.hom := (P.rootGroupInclusion_isRepresentedBy α).1
  intro x y h
  exact (cancel_mono (P.rootGroupInclusion α).hom.hom).mp h

theorem genericLie_map_rootGroupInclusion_injective (α : relativeRoots P.i) :
    Function.Injective (GenericLie.map 𝒪[F] (P.rootGroupInclusion α)) := by
  have : Mono (P.rootGroupInclusion α).hom.hom := (P.rootGroupInclusion_isRepresentedBy α).1
  intro Y Y' h
  rw [GenericLie.map_apply, GenericLie.map_apply] at h
  exact (GenericLie.equiv 𝒪[F] _).injective
    (Lie.targetMapLinear_injective (P.rootGroupInclusion α) F
      ((GenericLie.equiv 𝒪[F] G).symm.injective h))

open Classical in
/-- The point-to-Lie map `θ : G(F) → Lie(G)` of the root `a`: on `U_a(F)` it is the
point-to-Lie identification of the chosen root group followed by the differential of
`U_a → G`; it is `0` off `U_a(F)`. -/
def rootPointLie (α : relativeRoots P.i) (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1)
    (g : rationalPoints G) : GenericLie 𝒪[F] G :=
  if h : ∃ u : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u = g then
    GenericLie.map 𝒪[F] (P.rootGroupInclusion α)
      (P.rootGroupPointLie α hhigh (Additive.ofMul h.choose))
  else 0

theorem rootPointLie_map (α : relativeRoots P.i) (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1)
    (u : rationalPoints (P.rootGroupScheme α)) :
    P.rootPointLie α hhigh (rationalPoints.map (P.rootGroupInclusion α) u) =
      GenericLie.map 𝒪[F] (P.rootGroupInclusion α)
        (P.rootGroupPointLie α hhigh (Additive.ofMul u)) := by
  have h : ∃ u' : rationalPoints (P.rootGroupScheme α),
      rationalPoints.map (P.rootGroupInclusion α) u' =
        rationalPoints.map (P.rootGroupInclusion α) u := ⟨u, rfl⟩
  rw [rootPointLie, dite_eq_left h, P.rationalPoints_map_rootGroupInclusion_injective α h.choose_spec]

theorem rootPointLie_mul (α : relativeRoots P.i) (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1)
    {g h : rationalPoints G} (hg : g ∈ rootGroupPoints P.i α.1)
    (hh : h ∈ rootGroupPoints P.i α.1) :
    P.rootPointLie α hhigh (g * h) = P.rootPointLie α hhigh g + P.rootPointLie α hhigh h := by
  obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
  obtain ⟨v, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α h).1 hh
  rw [← map_mul, P.rootPointLie_map, P.rootPointLie_map, P.rootPointLie_map, ofMul_mul, map_add,
    map_add]

theorem rootPointLie_injOn (α : relativeRoots P.i) (hhigh : RelativeRoot.HasNoHigherRoots P.i α.1) :
    Set.InjOn (P.rootPointLie α hhigh) (rootGroupPoints P.i α.1) := by
  intro g hg h hh hgh
  obtain ⟨u, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α g).1 hg
  obtain ⟨v, rfl⟩ := (P.mem_rootGroupPoints_iff_exists α h).1 hh
  rw [P.rootPointLie_map, P.rootPointLie_map] at hgh
  have := (P.rootGroupPointLie α hhigh).injective
    (P.genericLie_map_rootGroupInclusion_injective α hgh)
  rw [Additive.ofMul.injective this]

/-- The model-level identity `Lie(𝒰_ψ) = θ(𝒰_ψ(𝒪))` for the root models of a root without higher
roots: the Lie lattice of the chosen model `𝒰_ψ` is the image of its integral points under the
point-to-Lie identification of the root group (KP §C.2.2 and §C.5.4). -/
def RootModelLieImage (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (ψ : P.affineRoots) (hhigh : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1) :
    Prop :=
  ((P.affineRootModel hU hP ψ).lieLattice : Set (GenericLie 𝒪[F] _)) =
    (fun g => P.rootGroupPointLie (P.affineRootDerivative ψ) hhigh (Additive.ofMul g)) ''
      ((P.affineRootModel hU hP ψ).integralPoints : Set _)

/-- From the model-level identity, the lattice `u_ψ ⊆ Lie(G)` is the image of `U_ψ` under the
point-to-Lie map of the root. -/
theorem affineRootModelLie_eq_image (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (ψ : P.affineRoots)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1)
    (hψ : P.RootModelLieImage hU hP ψ hhigh) :
    (P.affineRootModelLie hU hP ψ : Set (GenericLie 𝒪[F] G)) =
      P.rootPointLie (P.affineRootDerivative ψ) hhigh ''
        (P.affineRootGroup (P.affineRootDerivative ψ) ψ.1) := by
  rw [← P.affineRootModel_integralPoints hU hP ψ, affineRootModelLie, Submodule.map_coe, hψ,
    Subgroup.coe_map, Set.image_image, Set.image_image]
  refine Set.image_congr fun g _ => ?_
  rw [P.rootPointLie_map]

/-- A relative root whose double is not a root has no higher multiples. -/
theorem hasNoHigherRoots_of_double_not_mem (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i) : RelativeRoot.HasNoHigherRoots P.i α.1 := by
  intro n hn hna
  have hR := relativeRootSystem F G P.isConnectedReductive P.S P.i P.isMaximalSplitTorus
  have := hR.eq_one_of_nsmul_mem_of_two_not_mem α.2 h2a hna
  omega

/-- **The root-block isomorphism for a root whose double is not a root**, from the model-level
identity `Lie(𝒰_ψ) = θ(𝒰_ψ(𝒪))` for the root models of that root. -/
theorem rootBlock_hasMoyPrasadQuotientIso_of_rootModelLieImage
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (α : relativeRoots P.i) (h2a : 2 • α.1 ∉ relativeRoots P.i)
    (hKL : ∀ (ψ : P.affineRoots) (hhigh : RelativeRoot.HasNoHigherRoots P.i
      (P.affineRootDerivative ψ).1), ψ.1.linear = rootForm P.i α →
        P.RootModelLieImage hU hP ψ hhigh)
    (r s : NNReal) :
    HasMoyPrasadQuotientIso
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) α.1))
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (s : ℝ)) α.1))
      ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α r).toAddSubgroup
      ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α s).toAddSubgroup := by
  have hhigh := P.hasNoHigherRoots_of_double_not_mem α h2a
  refine P.rootBlock_hasMoyPrasadQuotientIso_of_additiveCoordinate _ x α h2a
    (P.rootPointLie α hhigh) (fun g hg h hh => P.rootPointLie_mul α hhigh hg hh)
    (P.rootPointLie_injOn α hhigh) (fun ψ hψ => ?_) r s
  obtain rfl : α = P.affineRootDerivative ψ := P.eq_affineRootDerivative ψ hψ
  exact P.affineRootModelLie_eq_image hU hP ψ hhigh (hKL ψ hhigh hψ)

end ParahoricBuildingData

end Langlands.Geometry.Building
