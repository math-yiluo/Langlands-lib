import Langlands.Endoscopy.Tempered.InducedWeakStatement
import Langlands.Endoscopy.Tempered.OperatorNonvanishingProof
import Langlands.Endoscopy.Tempered.LeviIsolationProof
import Langlands.Endoscopy.Tempered.RestrictedComparisonProof
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # Weak comparison before fixing the generic scalar -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction GenericIntertwining

universe g h j i a v x w c s u k b z r y d l

private theorem surjectiveEquiv {G : Type*} [Group G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {σ : Representation ℂ G W} (e : π.Equiv σ) :
    Function.Surjective e.toIntertwiningMap := e.toLinearEquiv.surjective

private theorem archIndependent {X : Type c} [Fintype X] {F : Type g}
    (D : RestrictedComparison X F) (L : LeviTests X)
    (h : LinearIndependent ℂ L.value) (hr : D.RealizesLevi L) :
    LinearIndependent ℂ D.arch := by
  refine Fintype.linearIndependent_iff.mpr fun f hf => Fintype.linearIndependent_iff.mp h f ?_
  funext t
  obtain ⟨t', ht⟩ := hr t
  simpa only [Finset.sum_apply, Pi.smul_apply, ht, Pi.zero_apply] using congrFun hf t'

/-- Weak comparison for the indexed distributions and the underlying connected sums. -/
theorem inducedWeak : InducedWeakStatement.{g,h,j,i,a,v,x,w,c,s,u,k,b,z,r,y,d,l} := by
  intro G _ _ _ _ _ _ _ _ μ _ P w U χ Uₘ χₘ J _ ρ hp hu hc hl hχ hgeom hs hmult
    hgen hfixed I π Y hY R A Δ hsurj T op H _ _ _ _ _ _ _ _ ν _ B _ σ weight
    matchTest n m hn hm st X _ D x₀ hdist hsum hfac ht haux L _ Λ _ coord hinj hcov htr hreal
  have heredity (b : I) :
      Nonempty (functionals Uₘ χₘ (π b) ≃ₗ[ℂ] functionals U χ (Y b)) :=
    Whittaker.bruhatHeredity P.P U P.split.projection P.half χ Uₘ χₘ (π b)
      hp hu hc hl hχ hgeom (hs b.val)
  obtain ⟨b, hb, huniq⟩ := hgen
  let b₀ : I := ⟨b, hfixed b hb⟩
  have hdim : Module.finrank ℂ (functionals U χ (Y b₀)) = 1 :=
    (heredity b₀).some.finrank_eq.symm.trans (hmult b hb)
  have hother : ∀ b', b' ≠ b₀ → ¬ Nontrivial (functionals U χ (Y b')) := by
    intro b' hne h
    exact hne (Subtype.ext (huniq b'.val ((heredity b').some.toEquiv.nontrivial_congr.mpr h)))
  have hmap : Function.Surjective (P.map (A b₀)) := by
    unfold Parabolic.map
    apply surjectiveEquiv
  have hT : Function.Surjective (T b₀) := hmap.comp (hsurj b₀ hb)
  obtain ⟨f, hf, _⟩ := operatorNonvanishing μ U χ Y hY T Δ b₀ hdim hother hT
  have hi := archIndependent D L (leviIsolation L coord hinj hcov htr) hreal
  have hh := restrictedComparison D hsum hfac ht hi x₀ haux
  rw [hdist] at hh
  obtain ⟨e, he, heq⟩ := hh ⟨f, mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn)) hf⟩
  refine ⟨e, he, heq, ?_⟩
  intro p q hq
  have h : (m : ℂ)⁻¹ * st q = e * ((n : ℂ)⁻¹ * op p) := heq p q hq
  calc
    st q = (m : ℂ) * ((m : ℂ)⁻¹ * st q) := (mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm) _).symm
    _ = (m : ℂ) * e * (n : ℂ)⁻¹ * op p := by rw [h]; simp only [mul_assoc]

end Langlands.Endoscopy.Tempered
