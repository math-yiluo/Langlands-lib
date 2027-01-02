import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # Closed rational twisted orbits in orbit closures -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

namespace RationalOrbit
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (θ : G ≅ G) (p : rationalPoints G)

/-- The orbit under rational twisted conjugation. -/
def orbit : Set (rationalPoints G) := Set.range fun g => (rationalTwist θ).conj g p

theorem mem : p ∈ orbit θ p := ⟨1, twistedSpace_conj_one _ _⟩

variable [TopologicalSpace F] [IsAffine G.X.left]

/-- Coordinate functions vanishing on all rational translates of the point. -/
def ideal : Ideal (AffineCoordinateRing F G.X) :=
  ⨅ g, RingHom.ker (affineRationalPointHomeomorph F G.X
    ((rationalTwist θ).conj g p)).toAlgHom.toRingHom

theorem mem_ideal (f : AffineCoordinateRing F G.X) :
    f ∈ ideal θ p ↔ ∀ g, affineRationalPointHomeomorph F G.X ((rationalTwist θ).conj g p) f = 0 := by
  rw [ideal, Submodule.mem_iInf]
  rfl

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] {p} {q : rationalPoints G}

theorem stable_closure (h : q ∈ closure (orbit θ p)) (g : rationalPoints G) :
    (rationalTwist θ).conj g q ∈ closure (orbit θ p) := by
  have hc : Continuous ((rationalTwist θ).conj g) := by
    change Continuous (fun y : rationalPoints G => g⁻¹ * y * rationalPoints.mapEquiv θ g)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hm : Set.MapsTo ((rationalTwist θ).conj g) (orbit θ p) (orbit θ p) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x * g, (rationalTwist θ).conj_mul _ _ _⟩
  exact hm.closure hc h

theorem specialize (h : q ∈ closure (orbit θ p)) : ideal θ p ≤ ideal θ q := by
  intro f hf
  apply (mem_ideal θ q f).mpr
  intro g
  let e := affineRationalPointHomeomorph F G.X
  have hc : IsClosed {z : rationalPoints G | e z f = 0} :=
    isClosed_eq ((AlgPoint.continuous_eval f).comp e.continuous) continuous_const
  refine closure_minimal ?_ hc (stable_closure θ h g)
  rintro _ ⟨k, rfl⟩
  exact (mem_ideal θ p f).mp hf k

variable [CharZero F] (hG : IsConnectedReductive G)

include hG in
/-- Specialization with no increase in the vanishing ideal stays in the same
rational orbit. The open image is taken over the kernel of the orbit map at `q`. -/
theorem mem_of_specialize (h : q ∈ closure (orbit θ p)) (le : ideal θ q ≤ ideal θ p) :
    q ∈ orbit θ p := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  let φ := affineCoordinatePullback F (twistedOrbitMap θ q)
  let e := affineRationalPointHomeomorph F G.X
  obtain ⟨f, hf, V, hV, he⟩ := exists_isOpen_inter_eq_image F φ
  obtain ⟨k, hk⟩ := exists_eval_ne_zero hG f hf
  have hv : (rationalTwist θ).conj k q ∈ e ⁻¹' V := by
    change e ((rationalTwist θ).conj k q) ∈ V
    rw [affineRationalPointHomeomorph_conj]
    exact ((Set.ext_iff.mp he _).mpr ⟨e k, hk, rfl⟩).1
  obtain ⟨_, hy, g, rfl⟩ := mem_closure_iff.mp (stable_closure θ h k) _
    (hV.preimage e.continuous) hv
  have hv' : e ((rationalTwist θ).conj g p) ∈ V ∩ {z | ∀ u, φ u = 0 → z u = 0} := by
    refine ⟨hy, fun u hu => (mem_ideal θ p u).mp (le ((mem_ideal θ q u).mpr ?_)) g⟩
    intro x
    rw [affineRationalPointHomeomorph_conj]
    change e x (φ u) = 0
    rw [hu]
    exact map_zero (e x).toAlgHom
  rw [he] at hv'
  obtain ⟨w, _, hw⟩ := hv'
  have eq : (rationalTwist θ).conj (e.symm w) q = (rationalTwist θ).conj g p := by
    apply e.injective
    rw [affineRationalPointHomeomorph_conj, Homeomorph.apply_symm_apply, hw]
  refine ⟨g * (e.symm w)⁻¹, ?_⟩
  change (rationalTwist θ).conj (g * (e.symm w)⁻¹) p = q
  rw [(rationalTwist θ).conj_mul, ← eq, TwistedSpace.conj_inv_conj]

include hG in
/-- Every rational orbit closure contains a rational point with closed orbit. -/
theorem exists_closed (p : rationalPoints G) :
    ∃ q ∈ closure (orbit θ p), IsClosed (orbit θ q) := by
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  have : IsNoetherianRing (AffineCoordinateRing F G.X) :=
    Algebra.FiniteType.isNoetherianRing F _
  let J : Set (Ideal (AffineCoordinateRing F G.X)) :=
    (fun q => ideal θ q) '' closure (orbit θ p)
  have hn : J.Nonempty := ⟨_, p, subset_closure (mem θ p), rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hmax⟩ := WellFoundedGT.exists_maximal inferInstance J hn
  refine ⟨q, hq, isClosed_of_closure_subset fun r hr =>
    mem_of_specialize θ hG hr (hmax ?_ (specialize θ hr))⟩
  refine ⟨r, closure_minimal ?_ isClosed_closure hr, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact stable_closure θ hq x

end RationalOrbit
end Langlands.Endoscopy.SimultaneousTransfer
