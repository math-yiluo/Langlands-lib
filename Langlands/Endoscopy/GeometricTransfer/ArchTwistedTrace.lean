import Langlands.Endoscopy.GeometricTransfer.TwistedTraceSupport
import Langlands.Endoscopy.GeometricTransfer.ArchCharacteristic
import Langlands.GroupScheme.Rational.ScalarExtensionTopology

/-! # Smooth complex coordinates for geometric semisimple support -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G}
local notation "K" => AlgebraicClosure F
local notation "extG" => rationalExtend F (AlgebraicClosure F) G

/-- A complex embedding of the algebraic closure, continuous on the base. -/
structure Embedding (F : Type u) [RCLike F] where
  map : AlgebraicClosure F →+* ℂ
  continuous : Continuous (map ∘ algebraMap F (AlgebraicClosure F))

def embedding (F : Type u) [RCLike F] : Embedding F := by
  let f : F →ₐ[ℝ] ℂ := IsAlgClosed.lift
  letI : Algebra F ℂ := f.toRingHom.toAlgebra
  let g : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨g.toRingHom, ?_⟩
  have he : g.toRingHom ∘ algebraMap F (AlgebraicClosure F) = f := funext g.commutes
  rw [he]
  exact f.toLinearMap.continuous_of_finiteDimensional

namespace Embedding
variable (e : Embedding F) (P : Geometric α)

/-- The representation on rational points, expressed in complex matrices. -/
def complexRep : rationalPoints G →* Matrix.GeneralLinearGroup (Fin P.dim) ℂ :=
  (Matrix.GeneralLinearGroup.map e.map).comp (P.rep.rationalMatrix.comp (extG))

theorem complexRep_trace (x : rationalPoints G) :
    e.map (read P x) = ((e.complexRep P x).val * P.op.map e.map).trace := by
  rw [read, value, matrix, AddMonoidHom.map_trace, Matrix.map_mul]
  rfl

variable [IsAffine G.X.left]

theorem continuous_matrix : Continuous fun x => (e.complexRep P x).val := by
  let : NormedField K := NormedField.induced K ℂ e.map e.map.injective
  have hi : Isometry e.map := fun _ _ => rfl
  have he : Continuous (algebraMap F K) :=
    hi.isEmbedding.isInducing.continuous_iff.mpr e.continuous
  have : IsAffine (baseChanged F K G).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F K G)) :=
    rationalPointTopology K (baseChanged F K G).X
  exact continuous_pi fun i => continuous_pi fun j => hi.continuous.comp
    ((P.rep.continuous_rationalMatrix_entry i j).comp (continuous_rationalExtend F K G he))

private def tr (n : ℕ) := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

theorem continuous_read : Continuous fun x => e.map (read P x) := by
  simp_rw [e.complexRep_trace P]
  exact (tr P.dim).continuous.comp ((e.continuous_matrix P).mul continuous_const)

theorem smooth_read [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (π : rationalPoints J →* rationalPoints G) (hπ : Continuous π) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun x => e.map (read P (π x))) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  let A := Matrix (Fin P.dim) (Fin P.dim) ℂ
  let τ := (e.complexRep P).comp π
  let _ : MeasurableSpace (rationalPoints J) := borel _
  let _ : BorelSpace (rationalPoints J) := ⟨rfl⟩
  have ht : Continuous τ := Units.isOpenEmbedding_val.continuous_iff.mpr
    ((e.continuous_matrix P).comp hπ)
  have hτ := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth W (rationalPoints J) A
    Measure.haar τ ht
  have hp : ContDiff ℝ ∞ (fun M : A => (M * P.op.map e.map).trace) :=
    (tr P.dim).contDiff.comp (contDiff_id.mul contDiff_const)
  simp_rw [e.complexRep_trace P]
  exact hp.contMDiff.comp (Units.contMDiff_val.comp hτ)

end Embedding

namespace Coordinates
variable (D : Coordinates α) (e : Embedding F)

/-- A finite tuple of complex numbers on rational points. -/
def complexValue (x : rationalPoints G) : Fin D.size → ℂ := e.map ∘ D.value x

theorem complexValue_eq {x y : rationalPoints G} :
    D.complexValue e x = D.complexValue e y ↔ D.value x = D.value y :=
  ⟨fun h => funext fun i => e.map.injective (congrFun h i), fun h => congrArg (e.map ∘ ·) h⟩

theorem complexValue_geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    D.complexValue e y = D.complexValue e x :=
  (D.complexValue_eq e).mpr (D.geometric h)

theorem complexValue_jordan (hG : IsConnectedReductive G) :
    JordanParameter α (D.complexValue e) :=
  (jordanParameter_iff hG α _).mpr fun x => (D.complexValue_eq e).mpr
    ((jordanParameter_iff hG α _).mp (D.jordan hG) x)

theorem complexValue_mem (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    {O : Set (rationalPoints G)} (hO : ∀ p ∈ O, TwistedSemisimple α p)
    (x : rationalPoints G) (hx : TwistedSemisimple α x) :
    x ∈ ⋃ p ∈ O, geometricClass α p ↔ D.complexValue e x ∈ D.complexValue e '' O := by
  simp only [mem_iUnion, mem_image, complexValue_eq]
  refine exists_congr fun p => ?_
  rw [← exists_prop]
  exact exists_congr fun hp => (D.mem_class hG ha (hO p hp) hx).trans eq_comm

variable [IsAffine G.X.left]

theorem continuous : Continuous (D.complexValue e) :=
  continuous_pi fun i => e.continuous_read (D.traces.test i)

theorem smooth [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (π : rationalPoints J →* rationalPoints G) (hπ : Continuous π) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin D.size → ℂ) ∞ (D.complexValue e ∘ π) :=
  contMDiff_pi_module_iff.mpr fun i => e.smooth_read (D.traces.test i) W π hπ

theorem support (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    {O : Set (rationalPoints G)} (hO : ∀ p ∈ O, TwistedSemisimple α p) :
    SupportParameter α (⋃ p ∈ O, geometricClass α p) (D.complexValue e)
      (D.complexValue e '' O) :=
  SupportParameter.of_jordan (D.continuous e) (fun h => D.complexValue_geometric e h)
    (D.complexValue_jordan e hG) (D.complexValue_mem e hG ha hO)

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
