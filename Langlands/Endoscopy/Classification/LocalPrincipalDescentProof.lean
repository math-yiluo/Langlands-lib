import Langlands.Endoscopy.Classification.LocalPrincipalDescent
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- A normalized Levi integral of the constant term equals the ambient one. -/
theorem Descent.Extends.value {P : Descent G θ M τ} {x : Orbit M τ} {y : Orbit G θ}
    (h : P.Extends x y) (f : SchwartzBruhat G.X) : x.value (P.constant f) = y.value f := by
  obtain @⟨sc,p,μ,δ,hδ,hf⟩ := y
  obtain ⟨hp, ⟨e,he,hμ⟩, a,ha,hda⟩ := h
  change p = _ at hp
  subst p
  let := x.second
  let := sc
  have hker : P.chart.U ≤ (1 : G.X →* ℂˣ).ker := by intro z _; rfl
  have ho := parabolicOrbit (TwistedSpace.ofAut θ) (TwistedSpace.ofAut τ) P.chart
    G.haar M.haar P.measures x.point _ _ x.measure μ e he hμ le_rfl le_rfl a δ
    x.discriminant ha hda 1 continuous_const hker f (hf f)
  rw [← show ⇑(P.constant f) = P.chart.constant 1 f from funext (P.formula f)] at ho
  exact ho

/-- Extend the matching equation by linearity in the formal pair of coefficients. -/
theorem Row.Lifts.matches {P : Descent G θ M τ} {Q : Descent H 1 N 1}
    {rows : Set (Row G H θ)} {R : Row M N τ} (h : R.Lifts P Q rows)
    {f : SchwartzBruhat G.X} {t : SchwartzBruhat H.X}
    (hm : ∀ S ∈ rows, S.Matches f t) : R.Matches (P.constant f) (Q.constant t) := by
  obtain ⟨src,tgt,hx,hy,hs⟩ := h
  let L : ((Orbit G θ →₀ ℂ) × (Orbit H 1 →₀ ℂ)) →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ (fun y : Orbit H 1 => y.value t)).comp (LinearMap.snd ..) -
    (Finsupp.linearCombination ℂ (fun x : Orbit G θ => x.value f)).comp (LinearMap.fst ..)
  have hL : Submodule.span ℂ (Row.weights '' rows) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S,hS,rfl⟩
    change L S.weights = 0
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, Row.weights,
      LinearMap.fst_apply, LinearMap.snd_apply, map_sum, Finsupp.linearCombination_single,
      smul_eq_mul, one_mul, sub_eq_zero]
    exact hm S hS
  have e := LinearMap.mem_ker.mp (hL hs)
  simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, Row.liftWeights,
    LinearMap.fst_apply, LinearMap.snd_apply, map_sum, Finsupp.linearCombination_single,
    smul_eq_mul, one_mul, sub_eq_zero] at e
  unfold Row.Matches
  rw [← Finset.sum_attach, ← Finset.sum_attach R.source]
  exact (Finset.sum_congr rfl fun y _ => (hy y).value t).trans <| e.trans <|
    Finset.sum_congr rfl fun x _ => congrArg ((R.factor x.val : ℂ) * ·) ((hx x).value f).symm

end PrincipalCuts

namespace PacketTable.GLComparison

theorem principalDescent : PrincipalDescentStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A h s hs f t hm b hb R hR
  exact (h s hs b hb R hR).matches hm

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
