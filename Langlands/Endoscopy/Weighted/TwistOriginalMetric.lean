import Langlands.Endoscopy.Weighted.SimplyConnectedPassage
import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.Endoscopy.Weighted.TwistOriginalHeight

/-! # The ambient weight in two realizations of the same torus data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace ValuativeRel
namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Plancherel Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] twistedHeightTopology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {R : Finset E} {R' : Finset E'} (D : RootRealization i R) (D' : RootRealization i R')

namespace RootRealization
variable {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ A₀)
  (h : ∀ ν ν' : cocharacterLattice A,
    ⟪D.vector (ν ≫ f), D.vector (ν' ≫ f)⟫ = ⟪D'.vector (ν ≫ f), D'.vector (ν' ≫ f)⟫)

/-- The canonical isometry of the two images of a subtorus with the same metric. -/
def subtorusIsometry : D.subtorusSpace f →ₗᵢ[ℝ] D'.subtorusSpace f :=
  gramIsometry (fun ν => D.vector (ν ≫ f)) (fun ν => D'.vector (ν ≫ f)) h rfl
    (D'.vector_mem_subtorusSpace f)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem subtorusIsometry_vector (ν : cocharacterLattice A) :
    D.subtorusIsometry D' f h ⟨D.vector (ν ≫ f), D.vector_mem_subtorusSpace f ν⟩ =
      ⟨D'.vector (ν ≫ f), D'.vector_mem_subtorusSpace f ν⟩ :=
  Subtype.ext (gramIsometry_apply_single _ _ _ _ _ _ ν rfl)

private theorem restrict_eq {α : E'} {β : E} {χ : characterLattice A₀}
    (hα : ∀ ν, ⟪α, D'.vector ν⟫ = (latticePairing A₀ χ ν : ℝ))
    (hβ : ∀ ν, ⟪β, D.vector ν⟫ = (latticePairing A₀ χ ν : ℝ)) :
    restrictedRoot (D'.subtorusSpace f) α = D.subtorusIsometry D' f h (restrictedRoot (D.subtorusSpace f) β) := by
  obtain ⟨y, hy⟩ := exists_gramIsometry_eq (fun ν => D.vector (ν ≫ f)) (fun ν => D'.vector (ν ≫ f))
    h (as := D.subtorusSpace f) rfl (D'.vector_mem_subtorusSpace f)
    (restrictedRoot (D'.subtorusSpace f) α).property
  apply restrictedRoot_eq_of_inner _ (y₀ := y) (Subtype.ext hy)
  exact inner_gramIsometry _ _ _ _ _ fun ν => (hα (ν ≫ f)).trans (hβ (ν ≫ f)).symm

/-- Padding roots in either realization vanish on the subtorus. Each
nonzero restricted root comes from the same relative root on both sides. -/
theorem subtorusIsometry_roots : IsRestrictedRootComparison (D.subtorusIsometry D' f h) R R' where
  forward α hα hne := by
    obtain ⟨χ, hχ, he⟩ := D'.exists_relativeRoot_of_restrictedRoot_ne_zero f hα hne
    obtain ⟨β, hβ, he'⟩ := D.exists_mem_of_relativeRoot hχ
    exact ⟨β, hβ, D.restrict_eq D' f h he he'⟩
  backward β hβ hne := by
    obtain ⟨χ, hχ, he⟩ := D.exists_relativeRoot_of_restrictedRoot_ne_zero f hβ hne
    obtain ⟨α, hα, he'⟩ := D'.exists_mem_of_relativeRoot hχ
    exact ⟨α, hα, D.restrict_eq D' f h he' he⟩

end RootRealization

namespace TwistedLeviModel
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {X : Type*} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  (T : TwistedLeviModel B U m) (L : LeviTorusData i m T.δ.hom T.leviAction)
  (h : ∀ ν ν' : cocharacterLattice L.torus,
    ⟪D.vector (ν ≫ L.f), D.vector (ν' ≫ L.f)⟫ = ⟪D'.vector (ν ≫ L.f), D'.vector (ν' ≫ L.f)⟫)

local notation "ι₀" => D.subtorusIsometry D' L.f h

omit [IsAffineHom M.X.hom] in
/-- The two projections of the logarithms of the rational characters
correspond under the isometry determined by the lattice. -/
theorem originalLeviHeight_isometry (x : rationalPoints M) :
    (T.originalHeight (L.toLeviTorus D')).leviHeight x =
      ι₀ ((T.originalHeight (L.toLeviTorus D)).leviHeight x) := by
  apply (T.originalHeight (L.toLeviTorus D')).separates
  intro χ
  have he (y : D.subtorusSpace L.f) : (L.toLeviTorus D').pair χ (ι₀ y) = (L.toLeviTorus D).pair χ y := by
    refine linearMap_ext_of_span (fun ν => D.vector (ν ≫ L.f)) (as := D.subtorusSpace L.f) rfl
      (f := ((L.toLeviTorus D').pair χ).toLinearMap ∘ₗ (ι₀).toLinearMap)
      (g := ((L.toLeviTorus D).pair χ).toLinearMap) ?_ y
    intro ν hν
    change (L.toLeviTorus D').pair χ (ι₀ ⟨D.vector (ν ≫ L.f), hν⟩) =
      (L.toLeviTorus D).pair χ ⟨D.vector (ν ≫ L.f), hν⟩
    rw [D.subtorusIsometry_vector D' L.f h ν]
    exact ((L.toLeviTorus D').realizesPairing χ ν).trans ((L.toLeviTorus D).realizesPairing χ ν).symm
  exact ((L.toLeviTorus D').pair_project χ (localHeight M x).toAdd).trans
    (((L.toLeviTorus D).pair_project χ (localHeight M x).toAdd).symm.trans (he _).symm)

include h in
/-- Changing the realization and its padding leaves the ambient weight
unchanged when the metric on the Levi subtorus is fixed. -/
theorem originalWeight_isometry (g : rationalPoints G) :
    T.originalWeight (L.toLeviTorus D') g = T.originalWeight (L.toLeviTorus D) g := by
  have : Smooth G.X.hom := smooth_of_isReductive_model T.ambient T.redG
  have : ConnectedSpace G.X.left := connectedSpace_of_isReductive_model T.ambient T.redG
  have hc := D.subtorusIsometry_roots D' L.f h
  unfold originalWeight
  apply hc.twistedWeight_eq
  intro y hy
  have hP : posSet R (y : E) ∈ parabolics R (D.subtorusSpace L.f) := mem_parabolics_iff.2 ⟨_, hy, rfl⟩
  have hP' : posSet R' (ι₀ y : E') ∈ parabolics R' (D'.subtorusSpace L.f) :=
    mem_parabolics_iff.2 ⟨_, hc.isRegular_map hy, rfl⟩
  obtain ⟨ν, hν, hv, hN⟩ := D.exists_chamberUnipotent_eq L.f hP
  let z : D.subtorusSpace L.f := ⟨_, D.vector_mem_subtorusSpace L.f ν⟩
  have hz : (ι₀ z : E') = D'.vector (ν ≫ L.f) := congrArg Subtype.val (D.subtorusIsometry_vector D' L.f h ν)
  have hν' := hc.isRegular_map (y := z) hν
  rw [hz] at hν'
  have he : posSet R' (ι₀ y : E') = posSet R' (D'.vector (ν ≫ L.f)) := by
    rw [hc.posSet_map y, ← hv, ← hz]
    exact (hc.posSet_map z).symm
  have hu : D.chamberUnipotent L.f (posSet R (y : E)) = D'.chamberUnipotent L.f (posSet R' (ι₀ y : E')) := by
    rw [he, D'.chamberUnipotent_eq L.f hν', hN]
  obtain ⟨x, u, hx, k, hk, rfl⟩ := (T.originalHeight (L.toLeviTorus D)).factor _ hP g
  have hx' : u ∈ (T.originalHeight (L.toLeviTorus D')).N (posSet R' (ι₀ y : E')) := by
    change u ∈ D'.chamberUnipotent L.f _
    rw [← hu]
    exact hx
  rw [(T.originalHeight (L.toLeviTorus D)).height_eq hP hx x hk]
  exact ((T.originalHeight (L.toLeviTorus D')).height_eq hP' hx' x hk).trans
    (originalLeviHeight_isometry D D' T L h x)

end TwistedLeviModel
end Langlands.Endoscopy.Weighted
