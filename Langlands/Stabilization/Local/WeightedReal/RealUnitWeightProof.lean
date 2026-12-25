import Langlands.Stabilization.Local.WeightedReal.RealUnitWeight
import Langlands.Stabilization.Local.WeightedReal.RealMovingDet
import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # The full Levi and the real source orbital form -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Weight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E)

private theorem parabolic_full : Nonempty ↥(parabolics R (centralSpace R)) := by
  classical
  refine ⟨posSet R 0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    0, ⟨(centralSpace R).zero_mem, ?_⟩, rfl⟩⟩
  intro α hα hn
  apply False.elim
  apply hn
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  intro x hx
  have h : x ∈ (ℝ ∙ α)ᗮ := (show centralSpace R ≤ (ℝ ∙ α)ᗮ from iInf₂_le α hα) hx
  exact h α (Submodule.mem_span_singleton_self α)

private theorem volume_full [MeasurableSpace E] [BorelSpace E]
    (dV : Measure (relativeSpace R (centralSpace R))) [dV.IsAddHaarMeasure]
    (y : ↥(parabolics R (centralSpace R)) → relativeSpace R (centralSpace R)) :
    arthurWeight dV y = dV.real Set.univ := by
  have he (x : relativeSpace R (centralSpace R)) : x = 0 := by
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (x.property.2 x.val x.property.1)
  have ht : Set.range y = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨P⟩ := parabolic_full R
    exact ⟨P, (he _).trans (he x).symm⟩
  rw [arthurWeight, ht, convex_univ.convexHull_eq]

end Weight

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (D : SourceData θ)
  (N : ArchIntegrals.Neutral D) (p : Regular θ)

private theorem point_full (x : rationalPoints G) : (fullLeviChart D).point x = x := by
  change rationalPoints.map (𝟙 G) x * 1 = x
  simp only [mul_one, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

private theorem equisingular_full (x : rationalPoints G) (C : RealCentralizer θ x) :
    Equisingular (fullLeviChart D) C := by
  let B : RealCentralizer θ ((fullLeviChart D).point x) :=
    { Z := C.Z
      i := C.i
      represents := by rw [point_full]; exact C.represents }
  refine ⟨B, Iso.refl _, ?_⟩
  simp [B, fullLeviChart]

private theorem orbital_transport {H K : Subgroup (rationalPoints G)} (hk : H = K)
    (x y : rationalPoints G) (he : x = y) (h : H ≤ (rationalTwist θ).centralizer x)
    (k : K ≤ (rationalTwist θ).centralizer y) (m : OrbitMeasure D.dg K)
    (f : rationalPoints G → ℂ) :
    orbital (rationalTwist θ) x h (hk.symm ▸ m : OrbitMeasure D.dg H) D.ω f =
      orbital (rationalTwist θ) y k m D.ω f := by
  subst K
  subst y
  rfl

variable [IsAffineHom G.X.hom]

include D N in
theorem realDiscriminantRoot_eq : realDiscriminantRoot θ p.val = targetRoot p := by
  have hs := (N.model p).semisimple
  have hm := movingDet_jordan (adjointDifferential θ p.val)
    (hs.ker_displacement D.reductive D.finiteOrder)
    (hs.movingDet_ne_zero D.reductive D.finiteOrder)
  simp only [realDiscriminantRoot, targetRoot, hm, absF, Module.finrank_self, pow_one,
    Real.norm_eq_abs]

theorem realUnitWeight : RealUnitWeightStatement := by
  intro G _ _ _ θ D N p
  let C := regularCentralizer D N p
  let L := fullLeviChart D
  have he := equisingular_full D p.val C
  refine ⟨realDiscriminantRoot_eq D N p, he, ?_⟩
  intro V _ _ _ k E _ _ _ _ _ R A dV _ f
  have hv (q : LeftQuotient (L.stabilizer C)) : A.orbitWeight dV C q = dV.real Set.univ := by
    induction q using Quotient.inductionOn with
    | _ g => exact volume_full R dV (fun S => -A.height S g)
  have ho : orbital (rationalTwist θ) (L.point p.val) (L.stabilizer_le C)
      (fullLeviMeasure D N p) D.ω f.val =
      orbital (rationalTwist θ) p.val (N.le p) (N.measure p) D.ω f.val :=
    orbital_transport D (fullLeviStabilizer D N p) _ _ (point_full D _) _ _ _ _
  have hi : (∫ q, equisingularDensity A dV C D.ω f.val q ∂(fullLeviMeasure D N p).ν) =
      orbital (rationalTwist θ) p.val (N.le p) (N.measure p) D.ω f.val *
        (dV.real Set.univ : ℂ) := by
    rw [← ho, orbital, ← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by rw [equisingularDensity, hv]
  rw [equisingularJ, hi, point_full, realDiscriminantRoot_eq D N p, ArchIntegrals.source_neutral,
    ← mul_assoc, mul_comm _ (dV.real Set.univ : ℂ)]

end Langlands.Stabilization.Local.WeightedReal
