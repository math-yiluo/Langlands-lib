import Langlands.Endoscopy.MW.RootCentre
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Rational.CentralPointRoots

/-! # Central restriction by evaluation on the root lattice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

namespace RootCentre
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (P : SplitPinning G) (Q : SplitPinning H) (f : P.torus.toGrp ⟶ Q.torus.toGrp)

/-- Centrality survives the torus map on all test schemes. -/
theorem map_center (hf : PullsRoots P Q f)
    (U : Over (Spec (CommRingCat.of k))) (t : U ⟶ P.torus.X)
    (ht : t ≫ P.inclusion.hom.hom ∈ (center G).carrier U) :
    (t ≫ f.hom.hom) ≫ Q.inclusion.hom.hom ∈ (center H).carrier U := by
  obtain ⟨s, hs, hroots⟩ := (splitRootKernelCenter k G P.torus P.inclusion
    P.isConnectedReductive P.isSplitTorus P.isMaximalTorus U _).mp ht
  have : Mono P.inclusion.hom.hom.left := P.isMaximalTorus.2.1.mono
  have : Mono P.inclusion.hom.hom := Over.mono_of_mono_left _
  have he : s = t := (cancel_mono P.inclusion.hom.hom).mp hs
  subst s
  let E := characterLattice.pointCharacters P.torus U t
  let L := E.toAdditiveRight.toIntLinearMap
  have hker : Submodule.span ℤ (roots P.inclusion) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    exact fun α hα => congrArg Additive.ofMul (hroots α hα)
  apply (splitRootKernelCenter k H Q.torus Q.inclusion
    Q.isConnectedReductive Q.isSplitTorus Q.isMaximalTorus U _).mpr
  refine ⟨t ≫ f.hom.hom, rfl, fun χ hχ => ?_⟩
  rw [characterLattice.pointCharacters_comp_hom]
  exact congrArg Additive.toMul (LinearMap.mem_ker.mp (hker (hf χ hχ)))

variable [IsAlgClosed k]

include P in
private theorem central (z : Subgroup.center (rationalPoints G)) :
    z.val ∈ (center G).carrier (Over.mk (𝟙 _)) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  exact mem_center_of_commute_rationalPoints z.val fun g =>
    (Subgroup.mem_center_iff.mp z.property g).symm

/-- A central geometric point has just one torus coordinate. -/
theorem lift_unique (z : Subgroup.center (rationalPoints G)) :
    ∃! t, rationalPoints.map P.inclusion t = z.val := by
  obtain ⟨t, ht, _⟩ := (splitRootKernelCenter k G P.torus P.inclusion
    P.isConnectedReductive P.isSplitTorus P.isMaximalTorus _ _).mp (central P z)
  have : Mono P.inclusion.hom.hom.left := P.isMaximalTorus.2.1.mono
  have : Mono P.inclusion.hom.hom := Over.mono_of_mono_left _
  exact ⟨t, ht, fun s hs => (cancel_mono P.inclusion.hom.hom).mp (hs.trans ht.symm)⟩

/-- Form the central homomorphism using the unique lifts. -/
theorem restriction_unique (hf : PullsRoots P Q f) : ∃! ξ, Restriction P Q f ξ := by
  have h := lift_unique P
  unfold ExistsUnique at h
  choose t ht hu using h
  change ∀ z, rationalPoints.map P.inclusion (t z) = z.val at ht
  let l : Subgroup.center (rationalPoints G) →* rationalPoints P.torus.toGrp :=
    { toFun := t
      map_one' := (hu 1 1 (map_one _)).symm
      map_mul' := fun z w => (hu (z * w) (t z * t w) (by
        change rationalPoints.map P.inclusion (t z * t w) = z.val * w.val
        rw [map_mul, ht, ht])).symm }
  let r := (rationalPoints.map Q.inclusion).comp ((rationalPoints.map f).comp l)
  have hr (z) : r z ∈ Subgroup.center (rationalPoints H) := by
    apply center_carrier_le_center H
    apply map_center P Q f hf _ (t z)
    change rationalPoints.map P.inclusion (t z) ∈ _
    rw [ht]
    exact central P z
  refine ⟨r.codRestrict _ hr, ?_, ?_⟩
  · intro z s hs
    rw [hu z s hs]
    rfl
  · intro ξ hξ
    apply MonoidHom.ext
    intro z
    exact Subtype.ext (hξ z (t z) (ht z))

end RootCentre

theorem rootCentre : RootCentreStatement.{u} := by
  intro k _ G H _ _ P Q f hf
  refine ⟨RootCentre.map_center P Q f hf, ?_⟩
  intro _ _
  exact ⟨RootCentre.lift_unique P, RootCentre.restriction_unique P Q f hf⟩

end Langlands.Endoscopy.MW
