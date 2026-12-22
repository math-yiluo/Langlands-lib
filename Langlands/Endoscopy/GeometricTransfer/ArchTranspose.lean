import Langlands.Endoscopy.GeometricTransfer.ArchMatching
import Langlands.Endoscopy.GeometricTransfer.MeasuredTransfer

/-! # Archimedean transfer on geometric distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme HaarLine
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u

/-- The inclusion into the algebraic dual used to pair a continuous distribution
with a test, including their measure factors. -/
def ArchOrbital.pairMap (A : ArchOrbital.{u,u,u}) (D : Submodule ℂ (A.Q →L[ℂ] ℂ)) :
    D →ₗ[ℂ] Module.Dual ℂ A.Q where
  toFun d := d.val.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace ArchIntegrals

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {N : NormData α θ}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : SourceData α} {M : Neutral D} {S : StableData E}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {h : SourceConverges D V} {k : StableConverges S W}
  {R : ∀ δ : N.rows E, N.Representatives E δ.val}
  {T : ∀ p : Regular φ, StableRepresentatives φ p} {b : N.Pairs E → ℂˣ}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- A chart for the two semisimple class parameters and their norm.
The finiteness condition is on source fibers, including their singular points. -/
structure Parameters (N : NormData α θ) (E : Auxiliary θ φ)
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
    (P Q : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  src : rationalPoints G → P
  tgt : rationalPoints H → Q
  norm : Q → P
  smooth_src : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, P) ∞ src
  continuous_tgt : Continuous tgt
  smooth_tgt : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Q) ∞ (tgt ∘ E.project)
  continuous_norm : Continuous norm
  invariant_src : ∀ (p : Regular α) x, src ((rationalTwist α).conj x p.val) = src p.val
  invariant_tgt : ∀ (p : Regular φ) x,
    tgt ((rationalTwist θ).conj x (E.project p.val)) = tgt (E.project p.val)
  stable_tgt : ∀ p q : Regular φ, geometricConjugate φ p.val q.val →
    tgt (E.project q.val) = tgt (E.project p.val)
  norm_locus : ∀ (δ : Regular φ) (p : Regular α), p.val ∈ N.locus E δ →
    src p.val = norm (tgt (E.project δ.val))
  finite_src : ∀ c, FiniteOrbits (rationalTwist α) (src ⁻¹' {c})

namespace Parameters

variable (C : Parameters N E V W P Q)

/-- Rational source orbits. -/
def orbit (α : G ≅ G) (x : rationalPoints G) : Set (rationalPoints G) :=
  {y | (rationalTwist α).IsConjugate ⊤ x y}

/-- The entire inverse image of a stable parameter downstairs. -/
def fiber (c : Q) : Set (rationalPoints J) := (C.tgt ∘ E.project) ⁻¹' {c}

def sourceAt (M : Neutral D) (h : SourceConverges D V) (X : Set P) :=
  (invariant D M V h).geomAt (orbit α) (C.src ⁻¹' X)

def stableAt (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)
    (Y : Set Q) :=
  (stableSpace S W k T).geomAt C.fiber ((C.tgt ∘ E.project) ⁻¹' Y)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem cover {X : Set P} (hX : X.Finite) :
    ∃ s : Set (rationalPoints G), s.Finite ∧ C.src ⁻¹' X ⊆ ⋃ i ∈ s, orbit α i := by
  obtain ⟨s, hs, hcov⟩ := finiteOrbits_preimage (rationalTwist α) hX (fun c _ => C.finite_src c)
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨i, hi, he⟩ := hcov x hx
  exact mem_iUnion₂.mpr ⟨i, hi, he⟩

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem sourceAt_eq {X : Set P} (hX : X.Finite) :
    C.sourceAt M h X = (invariant D M V h).supported (C.src ⁻¹' X) :=
  (invariant D M V h).geomAt_eq _ _ (C.cover hX)

omit [LocallyOfFiniteType G.X.hom] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem stableAt_eq {Y : Set Q} (hY : Y.Finite) :
    C.stableAt k T Y = (stableSpace S W k T).supported ((C.tgt ∘ E.project) ⁻¹' Y) := by
  apply ArchOrbital.geomAt_eq
  exact ⟨Y, hY, fun x hx => mem_iUnion₂.mpr ⟨_, hx, rfl⟩⟩

omit [LocallyOfFiniteType G.X.hom] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
@[simp] theorem stableAt_empty : C.stableAt k T ∅ = ⊥ := by
  rw [C.stableAt_eq finite_empty, preimage_empty, ArchOrbital.supported_empty]

variable (L : I D M V h →L[ℂ] SI S W k T)
  (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
  {X : Set P} {Y : Set Q} (hX : X.Finite) (hY : Y.Finite) (hn : MapsTo C.norm Y X)

include ht hc hd hX hY hn in
/-- The normalized row equations imply descent to the closed local kernels. -/
theorem transfer_kernel :
    (invariant D M V h).germKernel (C.src ⁻¹' X) ≤
      ((stableSpace S W k T).germKernel ((C.tgt ∘ E.project) ⁻¹' Y)).comap L.toLinearMap := by
  have hs := invariant_cutoffs D M V h C.src C.smooth_src C.invariant_src X hX.isClosed
  have htgt := stable_cutoffs S W k T C.tgt C.continuous_tgt C.smooth_tgt
    C.invariant_tgt C.stable_tgt Y hY.isClosed
  have hr := rows_near N D M S V W h k R T b (fun p => C.src p.val)
    (fun p => C.tgt (E.project p.val)) X Y C.norm C.continuous_norm hn C.norm_locus
  have hdet := stable_detects S W k T (fun p => C.tgt (E.project p.val))
    (C.continuous_tgt.comp (E.continuous_project.comp continuous_subtype_val)) Y hc _ hd
  exact hs.maps_kernel htgt L (fun _ => hr.transfer_vanishing ht hdet)

/-- Transpose with prescribed finite unions of semisimple fibers in fixed measures. -/
def transferOn : C.stableAt k T Y →ₗ[ℂ] C.sourceAt M h X :=
  ArchOrbital.transposeGeom (A := invariant D M V h) (B := stableSpace S W k T)
    (S := C.src ⁻¹' X) (R := (C.tgt ∘ E.project) ⁻¹' Y) (orbit α) C.fiber (C.cover hX) L
    (C.transfer_kernel L ht hc hd hX hY hn)

include ht hc hd in
theorem comp_geometric {d : SI S W k T →L[ℂ] ℂ}
    (hgeom : d ∈ (stableSpace S W k T).geometric C.fiber) :
    d.comp L ∈ (invariant D M V h).geometric (orbit α) := by
  obtain ⟨Y, hY, hy⟩ := hgeom
  have hmem : d ∈ C.stableAt k T Y := by
    rw [C.stableAt_eq hY]
    refine (stableSpace S W k T).supported_mono ?_ hy
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx
    change C.tgt (E.project x) = i at hi'
    change C.tgt (E.project x) ∈ Y
    rwa [hi']
  exact (C.transferOn L ht hc hd (hY.image C.norm) hY (mapsTo_image _ _) ⟨d, hmem⟩).property.1

/-- The global transpose on distributions with finite support in the class parameters. -/
def transferAll : (stableSpace S W k T).geometric C.fiber →ₗ[ℂ]
    (invariant D M V h).geometric (orbit α) where
  toFun d := ⟨d.val.comp L, C.comp_geometric L ht hc hd d.property⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

variable (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Test transfer in the chosen Haar coordinates, using the target group downstairs. -/
def measuredTests :
    I D M V h ⊗[ℂ] Mes (rationalPoints G) →ₗ[ℂ] SI S W k T ⊗[ℂ] Mes (rationalPoints H) :=
  withMes D.dg dh L.toLinearMap

/-- Geometric transfer, including the duals of the measure lines. -/
def transferGeom :
    C.stableAt k T Y ⊗[ℂ] DualMes (rationalPoints H) →ₗ[ℂ]
      C.sourceAt M h X ⊗[ℂ] DualMes (rationalPoints G) :=
  withDualMes (V := ↥(C.sourceAt M h X)) (W := ↥(C.stableAt k T Y)) D.dg dh (C.transferOn L ht hc hd hX hY hn)

theorem transferGeom_pairing (d : C.stableAt k T Y ⊗[ℂ] DualMes (rationalPoints H))
    (x : I D M V h ⊗[ℂ] Mes (rationalPoints G)) :
    pairing (D := ↥(C.sourceAt M h X)) (V := I D M V h) D.dg ((invariant D M V h).pairMap (C.sourceAt M h X))
      (C.transferGeom L ht hc hd hX hY hn dh d) x =
    pairing (D := ↥(C.stableAt k T Y)) (V := SI S W k T) dh ((stableSpace S W k T).pairMap (C.stableAt k T Y)) d (measuredTests L dh x) := by
  change (distCoord D.dg (C.sourceAt M h X) (withDualMes (V := ↥(C.sourceAt M h X)) (W := ↥(C.stableAt k T Y)) D.dg dh
    (C.transferOn L ht hc hd hX hY hn) d)).val (testCoord D.dg (I D M V h) x) =
    (distCoord dh (C.stableAt k T Y) d).val (testCoord dh (SI S W k T) (withMes D.dg dh L.toLinearMap x))
  rw [withDualMes_coord, withMes_coord]
  rfl

end Parameters
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
