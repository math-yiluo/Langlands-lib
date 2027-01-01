import Langlands.Endoscopy.GeometricTransfer.ArchNormParameters
import Langlands.Endoscopy.GeometricTransfer.ArchContinuousTransfer

/-! # Transposition over a finite family of geometric source classes -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer ArchIntegrals HaarLine
open Transfer.Archimedean Langlands.Analysis
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {N : NormData α θ} {E : Auxiliary θ φ}
  {D : SourceData α} {M : Neutral D} {S : StableData E}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {h : SourceConverges D V} {k : StableConverges S W}
  {R : ∀ δ : N.rows E, N.Representatives E δ.val}
  {T : ∀ p : Regular φ, StableRepresentatives φ p} {b : N.Pairs E → ℂˣ}
  {Idx : Type*} [Finite Idx]

namespace ArchIntegrals.Parameters

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (C : Parameters N E V W P Q)
  {O : Idx → Set (rationalPoints G)} {U : Idx → Set (rationalPoints H)}
  {rel : rationalPoints H → rationalPoints H → Prop}

/-- The supports may overlap, and the index type can be empty. -/
theorem comp_mem_iUnion (A : ∀ i, C.ClassFiber (O i) (U i) rel)
    (L : I D M V h →L[ℂ] SI S W k T)
    (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
    (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
    (d : stableOver S W k T (⋃ i, U i)) :
    d.val.comp L ∈ sourceOver D M V h (⋃ i, O i) := by
  cases isEmpty_or_nonempty Idx with
  | inl hIdx =>
    have hz : d.val = 0 := by
      simpa only [iUnion_of_empty, stableOver_empty, Submodule.mem_bot] using d.property
    rw [hz]
    exact Submodule.zero_mem _
  | inr hIdx =>
    obtain ⟨j⟩ := hIdx
    let X := range (fun i => (A i).value)
    let Y := ⋃ i, C.tgt '' U i
    have hX : X.Finite := finite_range _
    have hY : Y.Finite := finite_iUnion fun i => (A i).finite_image
    have hn : MapsTo C.norm Y X := by
      intro q hq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact ⟨i, (show C.norm q = (A i).value from (A i).maps hi).symm⟩
    have ho (s) (hs : TwistedSemisimple α s) : s ∈ ⋃ i, O i ↔ C.src s ∈ X := by
      rw [mem_iUnion]
      exact exists_congr fun i => ((A i).source_mem s hs).trans eq_comm
    have hu (s) (hs : TwistedSemisimple θ s) : s ∈ ⋃ i, U i ↔ C.tgt s ∈ Y := by
      rw [mem_iUnion, mem_iUnion]
      exact exists_congr fun i => (A i).target_mem s hs
    exact (C.transferOver L ht hc hd hX hY hn (A j).source (A j).target ho hu d).property

end ArchIntegrals.Parameters

namespace GeometricNorm

variable (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
  (hH : IsConnectedReductive H) (hθ : FiniteGeometricOuterOrder θ)
  (r : ∀ x, TwistedSemisimple α x → OrbitRepresentatives α (geometricClass α x))
  (p : Idx → rationalPoints (geometricGroup G))
  (hp : ∀ i, TwistedTrace.ClosedOrbit (geometricTwist α) (p i))

include hG ha hH hθ r hp in
theorem comp_mem (L : I D M V h →L[ℂ] SI S W k T)
    (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
    (hc : ∀ g, Continuous (fun q => stable S W k T q g)) (hd : Dense (N.rows E))
    (d : ArchIntegrals.stableOver S W k T (⋃ i, target N (p i))) :
    d.val.comp L ∈ ArchIntegrals.sourceOver D M V h (⋃ i, source α (p i)) := by
  obtain ⟨_, C, f⟩ := exists_parameters N E V W hG ha hθ r hH
  exact C.comp_mem_iUnion (fun i => (f (p i) (hp i)).some) L ht hc hd d

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsAffineHom J.X.hom]
  (hd : SameRoots (E := E) N T)
  (hex : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
    ∃ g : auxiliaryTests S W, Matches N D S b f g)
  (hc : ∀ g, Continuous (fun q => stable S W k T q g)) (hr : Dense (N.rows E))

local notation "L₀" => continuousTransferOfRaw N D M S V W h k R T b hd hex hc hr
local notation "Src" => ArchIntegrals.sourceOver D M V h (⋃ i, source α (p i))
local notation "Tgt" => ArchIntegrals.stableOver S W k T (⋃ i, target N (p i))

/-- The transpose of raw matching in fixed Haar coordinates. -/
def transpose : Tgt →ₗ[ℂ] Src where
  toFun d := ⟨d.val.comp L₀, comp_mem hG ha hH hθ r p hp L₀
    (continuousTransferOfRaw_isTransfer N D M S V W h k R T b hd hex hc hr) hc hr d⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

variable (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Transfer on the prescribed geometric supports, including the dual measure lines. -/
def transferGeom : Tgt ⊗[ℂ] DualMes (rationalPoints H) →ₗ[ℂ] Src ⊗[ℂ] DualMes (rationalPoints G) :=
  withDualMes (V := ↥Src) (W := ↥Tgt) D.dg dh
    (transpose (M := M) (h := h) (k := k) (R := R) hG ha hH hθ r p hp hd hex hc hr)

local notation "Tr" => transferGeom (M := M) (h := h) (k := k) (R := R)
  hG ha hH hθ r p hp hd hex hc hr dh

theorem transferGeom_pairing (d : Tgt ⊗[ℂ] DualMes (rationalPoints H))
    (f : I D M V h ⊗[ℂ] Mes (rationalPoints G)) :
    HaarLine.pairing (D := ↥Src) (V := I D M V h) D.dg
      ((ArchIntegrals.invariant D M V h).pairMap Src)
      (Tr d) f =
    HaarLine.pairing (D := ↥Tgt) (V := SI S W k T) dh ((stableSpace S W k T).pairMap Tgt)
      d (Parameters.measuredTests L₀ dh f) := by
  change (distCoord D.dg Src (Tr d)).val (testCoord D.dg (I D M V h) f) =
    (distCoord dh Tgt d).val (testCoord dh (SI S W k T) (withMes D.dg dh (L₀).toLinearMap f))
  rw [transferGeom, withDualMes_coord, withMes_coord]
  rfl

end GeometricNorm
end Langlands.Endoscopy.GeometricTransfer
