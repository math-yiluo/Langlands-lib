import Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.Endoscopy.Weighted.SeparableSlice
import Langlands.GroupScheme.Lie.TranslationJordan

/-! # Equivariant polynomial selectors for matrix Jordan components -/

noncomputable section
open Function Module Set Polynomial Filter Topology
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open HarmonicAnalysis.UnitConjugation HarmonicAnalysis.ConjugationDomain
open Langlands.LinearAlgebra Endoscopy.Weighted

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

section
variable {F : Type} [Field F] {A : Type} [Ring A] [Algebra F A]

lemma commute_eval {a x : A} (h : Commute a x) (q : F[X]) : Commute a (aeval x q) := by
  apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ h
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨q, rfl⟩

variable [TopologicalSpace A] [IsTopologicalRing A]

private def conjHom (g : Aˣ) : A →ₐ[F] A where
  toFun := conjugationHomeomorph g
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' t := by
    change (g : A) * algebraMap F A t * (g⁻¹ : Aˣ).val = algebraMap F A t
    rw [← Algebra.commutes t (g : A), mul_assoc, g.mul_inv, mul_one]

private lemma eval_continuous [TopologicalSpace F] [ContinuousSMul F A]
    {n : ℕ} {D : Set A} {c : A → Fin n → F} (hc : ContinuousOn c D) :
    ContinuousOn (fun X => aeval X (coefficientRootPolynomial (c X))) D := by
  simp only [coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    ← Algebra.smul_def]
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hc).smul (continuousOn_id.pow _)

end

section
variable {F : Type} [Field F] [PerfectField F] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) F

private lemma jordan_eq (x s : M) (q p : F[X]) (hp : p.Separable) (hs : aeval s p = 0)
    (hq : aeval x q = s) (hn : IsNilpotent (x-s)) :
    jordanSemisimplePart (Matrix.toLin' x) = Matrix.toLin' s := by
  let e := Matrix.toLinAlgEquiv' (R := F) (n := Fin n)
  have hss : Module.End.IsSemisimple (e s) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
    exact (aeval_algHom_apply e.toAlgHom s p).trans (by rw [hs, map_zero])
  have h : Commute x s := hq ▸ commute_eval (Commute.refl x) q
  exact jordanSemisimplePart_eq_of_decomposition (e x) (e (x-s)) (e s) (hn.map e)
    hss ((h.sub_left (Commute.refl s)).map e) (by rw [← map_add, sub_add_cancel])
end

section
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [PerfectField F] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) F

/-- On a clopen conjugation domain, a polynomial varying with the input recovers
its designated Jordan component at the base point and solves a fixed separable
polynomial everywhere. The last two properties record local and infinitesimal
rigidity at that component. -/
lemma selector (x s : M) (hn : 0 < finrank F M)
    (hs : Matrix.toLin' s = jordanSemisimplePart (Matrix.toLin' x)) :
    ∃ (D : Set M) (r : M → M), IsClopen D ∧ x ∈ D ∧ r x = s ∧ ContinuousOn r D ∧
      (∀ g : Mˣ, ∀ a ∈ D, conjugationHomeomorph g a ∈ D) ∧
      (∀ (g : Mˣ) a, r (conjugationHomeomorph g a) = conjugationHomeomorph g (r a)) ∧
      (∀ a, ∃ q : F[X], aeval a q = r a) ∧
      (∀ᶠ b in 𝓝 s, Commute s b → (∃ a ∈ D, r a = b) → s = b) ∧
      ∀ b : M, Commute s (s * b - b * s) → Commute s b := by
  have : IsModuleTopology F M := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  obtain ⟨p,hp,S,-,hN,V,c,hV,hx,hc,he,hroot⟩ := semisimplePolynomialSelector F M hn x
  let char : M → Fin (finrank F M) → F := charpolyCoefficients F
  have hchar : Continuous char := continuous_charpolyCoefficients
  let D := char ⁻¹' V
  let q := fun a => coefficientRootPolynomial (c (char a))
  let r := fun a : M => aeval a (q a)
  have hr : ContinuousOn r D := eval_continuous (hc.comp hchar.continuousOn fun _ h => h)
  have hs' : aeval S p = 0 := by rw [← he]; exact hroot x hx
  have eq : s = S := Matrix.toLinAlgEquiv'.injective
    (hs.trans (jordan_eq x S (q x) p hp hs' he hN))
  rw [← eq] at he hs'
  obtain ⟨hrig,hd⟩ := SeparableSlice.rigidity s hp hs'
  refine ⟨D,r,hV.preimage hchar,hx,he,hr,?_,?_,fun a => ⟨q a,rfl⟩,?_,hd⟩
  · intro g a ha
    change charpolyCoefficients F (conjugationHomeomorph g a) ∈ V
    rwa [charpolyCoefficients_conjugation]
  · intro g a
    change aeval (conjugationHomeomorph g a) (coefficientRootPolynomial
      (c (charpolyCoefficients F (conjugationHomeomorph g a)))) = _
    rw [charpolyCoefficients_conjugation]
    exact aeval_algHom_apply (conjHom (F := F) g) a _
  · filter_upwards [hrig] with b hb
    rintro h ⟨a,ha,rfl⟩
    exact hb ⟨h,hroot a ha⟩
end

end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
