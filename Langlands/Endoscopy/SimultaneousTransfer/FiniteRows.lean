import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRelations
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.Weighted.MatchingFibresCount
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceSpace

open Langlands.GroupScheme HarmonicAnalysis Weighted.MatchingFibresCount
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F) (coh : X.D.Coherent)

include coh in
/-- Interpolation with arbitrary repetition of rational orbits. The full
stabilizer condition and all zero rows follow from the character law. -/
theorem interpolate {I : Type v} [Finite I] (p : I → Regular X.α) (b : I → ℂ)
    (cov : ∀ i j g, (rationalTwist X.α).conj g (p i).val = (p j).val →
      b j = ((X.D.ω g)⁻¹ : ℂˣ).val * b i) :
    ∃ x : X.tests.Q, ∀ i, X.tests.eval (p i) x = b i := by
  classical
  let B := rationalTwist X.α
  let J := {i : I // B.centralizer (p i).val ≤ X.D.ω.ker}
  let R : Setoid J := {
    r := fun i j => B.IsConjugate ⊤ (p i.val).val (p j.val).val
    iseqv := ⟨fun i => ⟨1, Subgroup.mem_top _, conj_one B _⟩,
      fun h => isConjugate_symm B h, fun h k => isConjugate_trans B h k⟩ }
  let rep (a : Quotient R) := p a.out.val
  let S := (Set.finite_range rep).toFinset
  have mem (q : Regular X.α) : q ∈ S ↔ ∃ a, rep a = q := Set.Finite.mem_toFinset _
  have ex (q : ↥S) : ∃ i : J, p i.val = q.val := by
    obtain ⟨a, ha⟩ := (mem _).mp q.property
    exact ⟨a.out, ha⟩
  choose idx hidx using ex
  have sep : ∀ i j : ↥S, B.IsConjugate ⊤ i.val.val j.val.val → i = j := by
    rintro ⟨q, hq⟩ ⟨r, hr⟩ h
    obtain ⟨a, rfl⟩ := (mem _).mp hq
    obtain ⟨d, rfl⟩ := (mem _).mp hr
    have e : a = d := (Quotient.out_eq a).symm.trans
      ((Quotient.sound (s := R) (a := a.out) (b := d.out) h).trans (Quotient.out_eq d))
    exact Subtype.ext (congrArg rep e)
  obtain ⟨f, _, hf⟩ := orbitalInterpolation X.D X.d S sep
    (fun i => semisimpleOrbitProper _ X.D.reductive _ X.D.finiteOrder _
      (X.D.model i.val).toSemisimpleModel (X.D.le i.val))
    (fun i => by rw [← hidx i]; exact (idx i).property)
    (fun i => X.D.discriminant_ne_zero i.val) Set.univ isOpen_univ (fun _ => Set.mem_univ _)
    (fun i => b (idx i).val)
  let x := X.tests.classOf f
  have disc : DiscriminantConjugacyStatement.{u} := by
    intro K _ _ _ _ _ H _ _ θ g q
    exact sqrtDiscriminant_conj θ g q
  have rule (i j : I) (g) (h : B.conj g (p i).val = (p j).val) :
      X.tests.eval (p j) x = ((X.D.ω g)⁻¹ : ℂˣ).val * X.tests.eval (p i) x :=
    Source.eval_conj coh X.d disc orbitalCharacter _ _ g h x
  refine ⟨x, fun i => ?_⟩
  by_cases h : B.centralizer (p i).val ≤ X.D.ω.ker
  · let a := Quotient.mk R (⟨i, h⟩ : J)
    let q : ↥S := ⟨rep a, (mem _).mpr ⟨a, rfl⟩⟩
    have hc : B.IsConjugate ⊤ (p (idx q).val).val (p i).val := by
      rw [hidx]
      exact Quotient.exact (Quotient.out_eq a)
    obtain ⟨g, _, hg⟩ := hc
    have he : X.tests.eval (p (idx q).val) x = b (idx q).val := by
      rw [hidx]
      exact hf q
    exact (rule _ _ g hg).trans ((congrArg (_ * ·) he).trans (cov _ _ g hg).symm)
  · have van (z : ℂ) (hz : ∀ g ∈ B.centralizer (p i).val, z = ((X.D.ω g)⁻¹ : ℂˣ).val * z) :
        z = 0 := by
      by_contra ne
      apply h
      intro g hg
      exact inv_eq_one.mp (Units.ext (mul_right_cancel₀ ne ((hz g hg).symm.trans (one_mul _).symm)))
    exact (van _ (fun g hg => rule i i g hg)).trans (van _ (fun g hg => cov i i g hg)).symm

/-- Realization of the quotient by the rational character relations as
finite linear combinations of normalized orbital integrals. -/
def orbitalForms : ((Regular X.α →₀ ℂ) ⧸ X.D.orbitRelations) →ₗ[ℂ]
    Module.Dual ℂ (SchwartzBruhat (rationalPoints X.G)) :=
  X.D.orbitRelations.liftQ (Finsupp.linearCombination ℂ (X.D.normalized X.d)) (by
    intro r hr
    have h : X.D.orbitClass r = X.D.orbitClass 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hr |>.trans (map_zero _).symm
    exact LinearMap.mem_ker.mpr ((Source.orbital_of_orbitClass_eq coh X.d h).trans (map_zero _)))

theorem orbitalForms_injective : Function.Injective (X.orbitalForms coh) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro r hr
  rw [LinearMap.mem_ker] at hr
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change X.D.orbitClass r = 0
  by_contra h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ h
  let b (i : ↥r.support) := φ (X.D.orbitClass (Finsupp.single i.val 1))
  obtain ⟨x, hx⟩ := X.interpolate coh (fun i : ↥r.support => i.val) b (by
    intro i j g he
    unfold b
    rw [X.D.orbitClass_conj _ _ g he, map_smul, smul_eq_mul])
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  change SchwartzBruhat (rationalPoints X.G) at f
  apply hφ
  calc
    φ (X.D.orbitClass r) = (Finsupp.linearCombination ℂ (X.D.normalized X.d) r) f := by
      conv_lhs => rw [← Finsupp.sum_single r, Finsupp.sum, map_sum, map_sum]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : X.D.normalized X.d i f = φ (X.D.orbitClass (Finsupp.single i 1)) :=
        hx ⟨i, hi⟩
      have hs : Finsupp.single i (r i) = r i • Finsupp.single i (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, LinearMap.smul_apply, hi']
    _ = 0 := by rw [hr, LinearMap.zero_apply]

include coh in
theorem orbitClass_eq_iff (r s : Regular X.α →₀ ℂ) :
    X.D.orbitClass r = X.D.orbitClass s ↔
      Finsupp.linearCombination ℂ (X.D.normalized X.d) r =
        Finsupp.linearCombination ℂ (X.D.normalized X.d) s :=
  (X.orbitalForms_injective coh).eq_iff.symm

end Langlands.Endoscopy.SimultaneousTransfer.SourceSpace
