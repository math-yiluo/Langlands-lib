import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.Generic.RegularTestProof
import Langlands.Endoscopy.Tempered.GenericCoefficientProof
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # Comparison of the generic coefficients for normalized induction -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction
open Langlands.Endoscopy.Generic

universe g m h j i a v x w o p k l s t

/-- Heredity and the operator expansion supply the source coefficient.
The regular test computes the same coefficient after transfer. -/
theorem removalOfInputs (hher : Whittaker.BruhatHeredityStatement.{g,m,v})
    (hg : GenericCoefficientStatement.{g,max g v,x,j,i})
    (hr : Langlands.Endoscopy.Generic.RegularTestStatement.{g,h,max j i,a,x,w,o,p,k,l,t}) :
    ConnectedRemovalStatement.{g,m,h,j,i,a,v,x,w,o,p,k,l,s,t} := by
  intro G _ _ _ _ _ _ _ _ μ _ M _ _ P q δ U χ Uₘ χₘ J _ ρ Sₘ dₘ W
    hp hu hc hl hχ hgeom hs hm hstrong hfix R hR T D haction
    H _ _ _ _ _ _ _ _ ν _ A _ σ matchTest B _ U' χ' htest S _ d weight
    hweight hstrong' e he
  have heredity (b : FixedClass ρ W) :
      Nonempty (functionals Uₘ χₘ (ρ.rep b.val) ≃ₗ[ℂ] functionals U χ (R b)) :=
    hher P U q δ χ Uₘ χₘ (ρ.rep b.val) hp hu hc hl hχ hgeom (hs b.val)
  obtain ⟨b, hb, huniq, _⟩ := hstrong
  let b₀ : FixedClass ρ W := ⟨b, hfix b hb⟩
  have hdim : Module.finrank ℂ (functionals U χ (R b₀)) = 1 :=
    (heredity b₀).some.finrank_eq.symm.trans (hm b hb)
  have hother : ∀ b', b' ≠ b₀ → ¬ Nontrivial (functionals U χ (R b')) := by
    intro b' hne hgen
    exact hne (Subtype.ext (huniq b'.val ((heredity b').some.toEquiv.nontrivial_congr.mpr hgen)))
  obtain ⟨c, _, htrace, _, hsum, f, hf, _, hval⟩ :=
    hg μ U χ R hR T D b₀ hdim hother haction
  have hcompare := hr μ ν (occurrenceFamily D) σ matchTest U χ U' χ' htest d
    (fun a => e * c a) weight hweight hstrong' (by
      intro y y' hmatch
      rw [he y y' hmatch, htrace]
      simp [CharacterFamily.weighted, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc, theta, occurrenceFamily])
  have heq : e = 1 := by
    calc
      e = e * ∑ a, if Generic D U χ a then c a else 0 := by rw [hsum, mul_one]
      _ = 1 := by
        rw [Finset.mul_sum, ← hcompare]
        apply Finset.sum_congr rfl
        intro a _
        change (e * if Generic D U χ a then c a else 0) =
          indicator (Generic D U χ a) * (e * c a)
        by_cases ha : Generic D U χ a <;> simp [ha, indicator]
  refine ⟨heq, ?_, f, hf, hval⟩
  intro y y' hmatch
  rw [he y y' hmatch, heq, one_mul]

/-- Scalar removal on matching tests under the geometric and analytic
hypotheses of the connected comparison. -/
theorem connectedRemoval : ConnectedRemovalStatement.{g,m,h,j,i,a,v,x,w,o,p,k,l,s,t} :=
  removalOfInputs Whittaker.bruhatHeredity genericCoefficient Langlands.Endoscopy.Generic.regularTest

end Langlands.Endoscopy.Tempered
