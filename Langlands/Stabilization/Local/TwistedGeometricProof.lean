import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Stabilization.Local.TwistedRecursionProof
import Langlands.Stabilization.Local.TwistedPerturbationProof

/-! # Extension from the measured point distributions -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local MeasureTheory HarmonicAnalysis QuotientIntegration
open Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} {G : N → SourceSpace F} {L : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{w} L}

namespace PointMeasures
variable (P : PointMeasures D)

private theorem ordinary (p : rationalPoints M.G) (g : N) :
    ∃ J : M.tests.Test →ₗ[ℂ] ℂ, ∀ f, J f = (D.A p g).orbital (P.m p g) f := by
  let A := D.A p g
  let R := weightedRestriction (rationalTwist M.α) p
    (schemeCentralizer M.G M.α p A.C.Z A.C.i A.C.represents).2.1 M.D.ω
  refine ⟨{ toFun := A.orbital (P.m p g), map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro f h
    have eq : A.density (f + h) = fun q => A.density f q + A.density h q := map_add R f h
    unfold PointPerturbation.orbital
    rw [eq, integral_add (P.integrable p g f) (P.integrable p g h), mul_add]
  · intro c f
    have eq : A.density (c • f) = fun q => c * A.density f q := map_smul R c f
    unfold PointPerturbation.orbital
    rw [eq, integral_const_mul, mul_left_comm]
    rfl

private theorem orbit_zero (p : rationalPoints M.G) (g : N) (f : M.tests.Test)
    (hf : ∀ x ∈ pointOrbit M p, (schwartzBruhatSubmodule (rationalPoints M.G)).subtype f x = 0) :
    (D.A p g).orbital (P.m p g) f = 0 := by
  unfold PointPerturbation.orbital
  refine mul_eq_zero_of_right _ ?_
  apply integral_eq_zero_of_ae
  filter_upwards with q
  unfold PointPerturbation.density weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | _ x =>
      rw [descend_mk]
      exact mul_eq_zero_of_right _ (hf _ ⟨x, rfl⟩)
  · rfl

private theorem generates (p : rationalPoints M.G) :
    Carried (M := M) (P.generator p) (pointOrbit M p) ∧
      ∀ g f, (P.generator p).val (M.tests.classOf f) = (D.A p g).orbital (P.m p g) f := by
  have hf : FiniteOrbits (rationalTwist M.α) (pointOrbit M p) := by
    refine ⟨{p}, Set.finite_singleton _, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨p, rfl, x, Subgroup.mem_top _, rfl⟩
  have ex : ∃ d : sourceGeom M, ∀ f, d.val (M.tests.classOf f) =
      (D.A p P.reference).orbital (P.m p P.reference) f := by
    obtain ⟨J, hJ⟩ := P.ordinary p P.reference
    have hk : M.tests.kernel ≤ LinearMap.ker J :=
      fun f h => LinearMap.mem_ker.mpr ((hJ f).trans (P.kernel p _ f h))
    refine ⟨⟨M.tests.kernel.liftQ J hk, pointOrbit M p, hf, ?_⟩, hJ⟩
    intro f h
    exact (hJ f).trans (P.orbit_zero p _ f h)
  have he : ∀ f, (P.generator p).val (M.tests.classOf f) =
      (D.A p P.reference).orbital (P.m p P.reference) f := by
    unfold generator
    rw [dite_eq_left ex]
    exact ex.choose_spec
  exact ⟨⟨hf, fun f h => (he f).trans (P.orbit_zero p _ f h)⟩,
    fun g f => (he f).trans (P.coherent p g f).symm⟩

variable {P}

private theorem span_all (h : P.Presentation) :
    Submodule.span ℂ (Set.range P.generator) = ⊤ := by
  refine top_unique fun d _ => ?_
  obtain ⟨O, hO⟩ := d.property
  exact Submodule.span_mono (Set.image_subset_range P.generator (closure O)) (h.1 d O hO)

private theorem combinations (h : P.Presentation) (g : N) (u : rationalPoints M.G →₀ ℂ) :
    P.weighted g (P.combine u) = Finsupp.linearCombination ℂ (fun p => D.form p g) u := by
  have ht : LinearMap.range P.combine = ⊤ := by
    rw [combine, Finsupp.range_linearCombination, span_all h]
  have hs : P.combine.comp P.coefficients = LinearMap.id := by
    rw [coefficients, dite_eq_left ht]
    exact (P.combine.exists_rightInverse_of_surjective ht).choose_spec
  have hz : P.coefficients (P.combine u) - u ∈ LinearMap.ker P.combine := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hs (P.combine u))
  have eq := LinearMap.mem_ker.mp (h.2 g hz)
  rw [map_sub] at eq
  exact sub_eq_zero.mp eq

private theorem on_generator (h : P.Presentation) (p : rationalPoints M.G) (g : N) :
    P.weighted g (P.generator p) = D.form p g := by
  simpa only [combine, Finsupp.linearCombination_single, one_smul] using
    combinations h g (Finsupp.single p 1)

private theorem equal_on_generators (h : P.Presentation)
    {V : Type} [AddCommGroup V] [Module ℂ V] {A B : sourceGeom M →ₗ[ℂ] V}
    (he : ∀ p, A (P.generator p) = B (P.generator p)) : A = B := by
  have hk : Submodule.span ℂ (Set.range P.generator) ≤ LinearMap.ker (A - B) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he p))
  rw [span_all h] at hk
  exact LinearMap.ext fun d => sub_eq_zero.mp
    (LinearMap.mem_ker.mp (hk (show d ∈ (⊤ : Submodule ℂ (sourceGeom M)) from trivial)))

end PointMeasures

open PointMeasures

set_option maxHeartbeats 1400000 in
theorem twistedGeometric : TwistedGeometricStatement.{w} := by
  intro F _ _ _ _ _ M N _ _ G L D P
  refine ⟨P.generates, ?_⟩
  intro h S H
  obtain ⟨he, hr, hs, _⟩ := twistedRecursion D S H
  have hc : S.Conjugation (fun g => (P.weighted g).flip) H.δ H.q := by
    intro g y f
    refine ⟨?_, (H.conjugation g y f).2⟩
    apply equal_on_generators h
    intro p
    simp only [LinearMap.sum_apply, LinearMap.flip_apply, on_generator h, he]
    exact (H.conjugation g y f).1 p
  have hrec (d : sourceGeom M) :
      S.Recursion (fun g => P.weighted g d) (fun g => P.compact S g d) := by
    have heq := ((compactThetaStatement S (fun g => (P.weighted g).flip)).2.2
      H.δ H.q H.density hc).1
    intro g f
    have hh := LinearMap.congr_fun (heq g f) d
    rw [LinearMap.sub_apply, LinearMap.sum_apply] at hh
    exact hh
  have hp (p : rationalPoints M.G) (g : N) : P.compact S g (P.generator p) = D.row S p g := by
    have hpt := hrec (P.generator p)
    simp only [on_generator h] at hpt
    exact congrFun ((hr p).2.1 _ hpt) g
  refine ⟨combinations h, hp, ?_, hrec, ?_, ?_⟩
  · intro T hT
    funext g
    exact equal_on_generators h fun p => (hT p g).trans (hp p g).symm
  · intro g x
    obtain ⟨K, hK, hz⟩ := hs g x
    obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset hK
    refine ⟨Ω, hΩ, ?_⟩
    intro d O hd ho
    change d ∈ LinearMap.ker ((P.compact S g).flip x)
    refine (Submodule.span_le.mpr ?_) (h.1 d O hd)
    rintro _ ⟨p, hcl, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply, hp]
    apply hz p
    apply Set.disjoint_singleton_left.mpr
    rintro ⟨z, y, hy, hzy⟩
    exact closure_avoids_conjugate hsub ho hcl (MulOpposite.unop z) y hy hzy
  · intro g b c d O hd hb f
    let x := (G g).tests.classOf ((twistedHeight (G g).α).compactCut b f)
    let y := (G g).tests.classOf f
    let A := (P.compact S g).flip x - c • (P.compact S g).flip y
    have ha : d ∈ LinearMap.ker A := by
      refine (Submodule.span_le.mpr ?_) (h.1 d O hd)
      rintro _ ⟨p, hcl, rfl⟩
      apply LinearMap.mem_ker.mpr
      unfold A
      rw [LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.flip_apply, LinearMap.flip_apply, hp, smul_eq_mul]
      exact sub_eq_zero.mpr (((hr p).2.2.2 g b f).trans (congrArg (· * _) (hb p hcl)))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp ha)

end Langlands.Stabilization.Local.Twisted
