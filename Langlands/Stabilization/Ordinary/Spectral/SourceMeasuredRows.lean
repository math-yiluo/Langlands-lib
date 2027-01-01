import Langlands.Stabilization.Ordinary.Spectral.SourceJointFibres
import Langlands.Stabilization.Ordinary.Spectral.SourceFactor

/-! # Detecting stable source rows by local measured fibres -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v u

attribute [local instance] sourceSupportedGroup
open Langlands.Global ProjectionLifts Geometric.RegularOrbit
set_option backward.isDefEq.respectTransparency false

namespace SourceFactor.Stable
variable {A : SourceFactor.{v,u}} (B : A.Stable)

/-- Evaluation of the source stable class on a supported compact test. -/
def evaluation (p : Regular A.X.α) : A.Test →ₗ[ℂ] ℂ :=
  ((A.H.stable B.R).eval p).comp ((A.C.values.comp A.C.includeCompact).comp A.space.subtype)

theorem evaluation_sum (a : A.Height) (q : SourceFibreIndex A.C a) :
    B.evaluation q.val = ∑ r, B.rows a q r := by
  ext f
  have h := sourceFibreRow_sum A.C A.H B.R a q f.val
  rw [LinearMap.sum_apply] at h ⊢
  exact h.symm

theorem evaluation_off (a : A.Height) (p : Regular A.X.α) (hp : sourceFreeClass A.C p.val ≠ a)
    {f : A.Test} (hf : f ∈ A.window a) : B.evaluation p f = 0 := by
  have h := sourceEval_freeCut A.C A.hα A.H a (A.H.stable B.R) p f.val
  rw [sourceFreeCut_eq_self A.C A.hα a f.val hf.1, ite_eq_right hp] at h
  exact h

/-- A subset of regular source points detecting all stable evaluations. -/
def Detects (S : Set (Regular A.X.α)) : Prop :=
  ∀ f : A.Test, (∀ p ∈ S, B.evaluation p f = 0) → ∀ p, B.evaluation p f = 0

variable {B} {S : Set (Regular A.X.α)}

theorem detects_of_dense (hs : Dense S)
    (hc : ∀ f : A.Test, Continuous (fun p => B.evaluation p f)) : B.Detects S := by
  intro f hf p
  exact closure_minimal (t := {q | B.evaluation q f = 0}) (fun q hq => hf q hq)
    (isClosed_eq (hc f) continuous_const) (hs p)

variable (B S)

def sampled (a : A.Height) : Set (A.Test →ₗ[ℂ] ℂ) :=
  B.evaluation '' {p ∈ S | sourceFreeClass A.C p.val = a}

theorem sampled_fixed (a : A.Height) : ∀ φ ∈ B.sampled S a, ∀ f, φ (A.cut a f) = φ f := by
  rintro _ ⟨p,⟨_,hp⟩,rfl⟩ f
  rw [B.evaluation_sum a ⟨p,hp⟩, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun r _ => B.fixed a ⟨p,hp⟩ r f)

variable {B S}

theorem Detects.nullPiece (h : B.Detects S) (a : A.Height) :
    MinimalProducts.nullPiece (A.window a) (B.sampled S a) =
      MinimalProducts.nullPiece (A.window a) (Set.range fun p => ∑ r, B.rows a p r) := by
  ext f
  simp only [MinimalProducts.nullPiece, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    sampled, Set.forall_mem_image, Set.mem_ofPred_eq, Set.forall_mem_range]
  refine and_congr_right fun hf => ⟨?_, ?_⟩
  · intro hz q
    rw [← B.evaluation_sum]
    refine h f (fun p hp => ?_) q.val
    by_cases he : sourceFreeClass A.C p.val = a
    · exact hz ⟨hp,he⟩
    · exact B.evaluation_off a p he hf
  · rintro hz p ⟨_,hp⟩
    exact (congrArg (fun l : A.Test →ₗ[ℂ] ℂ => l f) (B.evaluation_sum a ⟨p,hp⟩)).trans
      (hz ⟨p,hp⟩)

theorem Detects.cover (h : B.Detects S) {U : Submodule ℂ ↥A.C.compactTests}
    (hu : A.Remainder U) (a : A.Height) :
    ComponentCover (E := A.Test) (U.comap A.space.subtype)
      (MinimalProducts.nullPiece (A.window a) (B.sampled S a)) A.par := by
  rw [h.nullPiece]
  exact B.cover hu a

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {W : GlobalCentralTorus G}
  {V : Finset (Place F)} {i : V} {P : HaarFamily W V}
  {u : A.Test → (G.localGroup i.val).toMultipleGroup.points → ℂ}

/-- Comparison with source points before cutting at any height. It is
enough to realize a detecting subset of the regular source points. -/
structure Measured (B : A.Stable) (S : Set (Regular A.X.α)) (P : HaarFamily W V) (i : V)
    (u : A.Test → (G.localGroup i.val).toMultipleGroup.points → ℂ) where
  point : ∀ k : G.Index, G.factorPoints k i.val → rationalPoints A.X.G
  height : ∀ k x y, sourceFreeClass A.C (point k x) = sourceFreeClass A.C (point k y) →
    W.quotientHeight k (G.localHeight k i.val x).toAdd =
      W.quotientHeight k (G.localHeight k i.val y).toAdd
  compare : ∀ k x (r : P.Fibre i), r.point = ⟨G.indices V k i,x⟩ →
    ∃ p ∈ S, p.val = point k x ∧ ∃ b : ℂˣ, ∀ f, reading r (u f) = (b : ℂ) * B.evaluation p f
  realize : ∀ k, ∀ p ∈ S, ∃ (x : G.factorPoints k i.val) (r : P.Fibre i),
    r.point = ⟨G.indices V k i,x⟩ ∧ p.val = point k x

theorem Measured.fibreRows (M : B.Measured S P i u) (a : A.Height) :
    FibreRows P i u (A.window a) (B.sampled S a) := by
  intro k x r hr
  obtain ⟨p,hp,ep,b,hb⟩ := M.compare k x r hr
  by_cases ha : sourceFreeClass A.C p.val = a
  · right
    refine ⟨B.evaluation p, ⟨p,⟨hp,ha⟩,rfl⟩, b, fun f _ => hb f, ?_⟩
    rintro _ ⟨q,⟨hq,hqa⟩,rfl⟩
    obtain ⟨y,s,hs,eq⟩ := M.realize k q hq
    obtain ⟨t,_,et,c,hc⟩ := M.compare k y s hs
    have he : t = q := Subtype.ext (et.trans eq.symm)
    subst t
    refine ⟨s,⟨y,?_,M.height k y x ?_⟩,c,hc⟩
    · rw [hs]
      exact ⟨1,StableShift.Rel.refl _ _⟩
    · rw [← eq, ← ep, ha, hqa]
  · left
    intro f hf
    rw [hb, B.evaluation_off a p ha hf, mul_zero]

end SourceFactor.Stable
end Langlands.Stabilization.Ordinary.Spectral
