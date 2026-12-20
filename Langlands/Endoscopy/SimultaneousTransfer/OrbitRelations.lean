import Langlands.Endoscopy.SimultaneousTransfer.OrbitWeights
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.Source
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} (D : Source α)

/-- Relations on coefficients when changing a rational representative. -/
def orbitRelations : Submodule ℂ (Regular α →₀ ℂ) :=
  Submodule.span ℂ {r | ∃ (p q : Regular α) (g : rationalPoints G),
    (rationalTwist α).conj g p.val = q.val ∧
      r = Finsupp.single q 1 - Finsupp.single p ((D.ω g)⁻¹ : ℂˣ).val}

/-- The formal orbital row with the character transformation imposed. -/
def orbitClass : (Regular α →₀ ℂ) →ₗ[ℂ] ((Regular α →₀ ℂ) ⧸ D.orbitRelations) :=
  D.orbitRelations.mkQ

theorem orbitClass_conj (p q : Regular α) (g : rationalPoints G)
    (eq : (rationalTwist α).conj g p.val = q.val) :
    D.orbitClass (Finsupp.single q 1) =
      ((D.ω g)⁻¹ : ℂˣ).val • D.orbitClass (Finsupp.single p 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨p, q, g, eq, rfl⟩)

theorem orbitClass_vanish (p : Regular α) (g : rationalPoints G)
    (eq : (rationalTwist α).conj g p.val = p.val) (h : D.ω g ≠ 1) :
    D.orbitClass (Finsupp.single p 1) = 0 := by
  have hn : ((D.ω g)⁻¹ : ℂˣ).val ≠ 1 := fun e => h (inv_eq_one.mp (Units.ext e))
  have hz := sub_eq_zero.mpr (D.orbitClass_conj p p g eq).symm
  have hz' : (((D.ω g)⁻¹ : ℂˣ).val - 1) • D.orbitClass (Finsupp.single p 1) = 0 := by
    rw [sub_smul, one_smul, hz]
  exact (smul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hn)

/-- Combining all terms on the chosen representatives. Only indices in the
support of the row require a conjugator. -/
theorem orbitClass_collect (r : Regular α →₀ ℂ) (rep : Regular α → Regular α)
    (g : Regular α → rationalPoints G)
    (h : ∀ p ∈ r.support, (rationalTwist α).conj (g p) (rep p).val = p.val) :
    D.orbitClass r = D.orbitClass (∑ p ∈ r.support,
      Finsupp.single (rep p) (r p * ((D.ω (g p))⁻¹ : ℂˣ).val)) := by
  classical
  conv_lhs => arg 2; rw [← Finsupp.sum_single r]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hm := congrArg (r p • ·) (D.orbitClass_conj (rep p) p (g p) (h p hp))
  simpa only [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using hm

variable {D}

theorem orbitRelations_le_ker {V : Type v} [AddCommGroup V] [Module ℂ V]
    (e : Regular α → V) (he : ∀ (p q : Regular α) (g : rationalPoints G),
      (rationalTwist α).conj g p.val = q.val → e q = ((D.ω g)⁻¹ : ℂˣ).val • e p) :
    D.orbitRelations ≤ LinearMap.ker (Finsupp.linearCombination ℂ e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, q, g, eq, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, he p q g eq, sub_self]

/-- Formal comparison suffices for equality on all source tests. -/
theorem orbital_of_orbitClass_eq [IsAffineHom G.X.hom] [CharZero F]
    (coh : D.Coherent) (h : D.Converges) {r s : Regular α →₀ ℂ}
    (eq : D.orbitClass r = D.orbitClass s) :
    Finsupp.linearCombination ℂ (D.normalized h) r =
      Finsupp.linearCombination ℂ (D.normalized h) s := by
  have hd : DiscriminantConjugacyStatement.{u} := by
    intro K _ _ _ _ _ H _ _ θ x p
    exact sqrtDiscriminant_conj θ x p
  rw [← LinearMap.sub_mem_ker_iff]
  refine orbitRelations_le_ker (D := D) (D.normalized h) ?_ ?_
  · intro p q g e
    apply LinearMap.ext
    intro f
    exact eval_conj coh h hd orbitalCharacter p q g e ((D.tests h).classOf f)
  · rw [← sub_eq_zero, ← map_sub] at eq
    exact (Submodule.Quotient.mk_eq_zero _).mp eq

end Langlands.Endoscopy.SimultaneousTransfer.Source
