import Langlands.Stabilization.Ordinary.Spectral.DiscreteRestriction
import Langlands.TraceFormula.Ordinary.HeightDomainTests
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! Geometric coordinates of the finite-place projected tests. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain

universe w
variable {F : Type} [Field F] [NumberField F]

section Factors

variable (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left]
  (V : Finset (Place F)) (x : PlacesPoints F H V)

private def keep (s : Finset V) : PlacesPoints F H V := fun v => if v ∈ s then x v else 1

private theorem keep_insert (s : Finset V) (v : V) (hv : v ∉ s) :
    ofPlaces F H V (keep H V x (insert v s)) =
      ofPlace F H v.val (x v) * ofPlaces F H V (keep H V x s) := by
  apply ext_atPlace F H
  intro w
  rw [map_mul]
  by_cases hw : w ∈ V
  · let u : V := ⟨w, hw⟩
    change atPlace F H u.val _ = atPlace F H u.val _ * atPlace F H u.val _
    rw [atPlace_ofPlaces, atPlace_ofPlaces]
    by_cases h : u = v
    · rw [h, atPlace_ofPlace_same]
      simp [keep, hv]
    · rw [atPlace_ofPlace_of_ne F H v.val u.val (fun he => h (Subtype.ext he)), one_mul]
      simp [keep, h]
  · rw [atPlace_ofPlaces_of_notMem F H V hw, atPlace_ofPlaces_of_notMem F H V hw,
      atPlace_ofPlace_of_ne F H v.val w (fun he => hw (he.symm ▸ v.property)), one_mul]

/-- The height of the outside-identity extension is the product of the
single-place heights, even when the component group is noncommutative. -/
theorem placesHeight_eq_prod :
    placesHeight F H V x = ∏ v : V, characterLogHom F H (ofPlace F H v.val (x v)) := by
  have h : ∀ s : Finset V, characterLogHom F H (ofPlaces F H V (keep H V x s)) =
      ∏ v ∈ s, characterLogHom F H (ofPlace F H v.val (x v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show keep H V x ∅ = 1 from funext fun v => by simp [keep], map_one, map_one,
        Finset.prod_empty]
    | @insert v s hv ih =>
      rw [keep_insert H V x s v hv, map_mul, ih, Finset.prod_insert hv]
  have hall : keep H V x Finset.univ = x := funext fun v => by simp [keep]
  have hu := h Finset.univ
  rw [hall] at hu
  exact hu

end Factors

variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G)

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

/-- Express the geometric component tuple in the completion model. -/
def points (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index)
    (x : G.ComponentPoints V (G.indices V i)) : PlacesPoints F (G.component i).G V :=
  fun v => ((G.localization v.val).component i).toPlacePoints (x v)

theorem height_points (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index)
    (x : G.ComponentPoints V (G.indices V i)) :
    placesHeight F (G.component i).G V (points G V i x) = G.height V i x :=
  placesHeight_eq_prod (G.component i).G V _

/-- Comparison of the two height conditions with the actual central image. -/
theorem mem_localDomain (V : Finset (Place F))
    (ha : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ V) (i : G.Index)
    (x : G.ComponentPoints V (G.indices V i)) :
    points G V i x ∈ localDomain V (D.component i).A.Z ↔ x ∈ D.Z.domain V (G.indices V i) := by
  rw [domain_indices D.Z ha, D.image i]
  have hZ := D.Z.induced.isTorus.isConnectedReductive_of_fieldSplitting
  have h := CentralFibre.mem_domain_map hZ (D.Z.embed i)
    (ofPlaces F (G.component i).G V (points G V i x))
  change _ ↔ (G.height V i x).toAdd ∈ LinearMap.range
      (realCharacterDualMap F D.Z.Z.toGrp (G.component i).G (D.Z.embed i))
  rw [← height_points]
  exact h

variable {D} (L : D.Level)

/-- Coordinates on the projected test domain for the geometric point. -/
def localPoint (i : G.Index) (x : D.Z.domain L.V (G.indices L.V i)) :
    localDomain (L.test i).V (D.component i).A.Z :=
  (L.places i).symm ▸ (⟨points G L.V i x.val, (mem_localDomain D L.V L.arch i x.val).mpr x.property⟩ :
    localDomain L.V (D.component i).A.Z)

def reindex : (Σ i, D.Z.domain L.V (G.indices L.V i)) ≃ D.Z.Domain L.V :=
  Equiv.sigmaCongrLeft (β := fun j => ↥(D.Z.domain L.V j)) L.indices

/-- The function on the geometric height domain given by a projected tuple. -/
def geometric : L.Tests →ₗ[ℂ] (D.Z.Domain L.V → ℂ) where
  toFun f x := (f ((reindex L).symm x).1).val (localPoint L _ ((reindex L).symm x).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem geometric_apply (f : L.Tests) (i : G.Index) (x : D.Z.domain L.V (G.indices L.V i)) :
    geometric L f ⟨G.indices L.V i, x⟩ = (f i).val (localPoint L i x) := by
  change geometric L f (reindex L ⟨i, x⟩) = _
  exact congrArg (fun y : (Σ i, D.Z.domain L.V (G.indices L.V i)) =>
    (f y.1).val (localPoint L y.1 y.2)) ((reindex L).symm_apply_apply ⟨i, x⟩)

end Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain
