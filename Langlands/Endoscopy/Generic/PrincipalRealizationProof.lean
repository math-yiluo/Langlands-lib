import Langlands.Endoscopy.Generic.PrincipalRealization
import Langlands.BaseChange.SigmaLiftTransport

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker ECR BaseChange

universe u v w i g r o a l h b

private theorem realizesTwistedTrace {G : Type l} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : Type g} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (α : G ≃ₜ* H)
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (hm : μ.map α = ν)
    {V : Type b} [AddCommGroup V] [Module ℂ V] {Y : Type r} [AddCommGroup Y] [Module ℂ Y]
    (π : Representation ℂ G V) (ρ : Representation ℂ H Y) (ha : IsAdmissible π)
    (hb : IsAdmissible ρ) (e : π.Equiv (ρ.comp α.toMonoidHom)) (A : Module.End ℂ V)
    (T : Module.End ℂ Y) (h : ∀ v, e (A v) = T (e v)) (f : SchwartzBruhat G) :
    twistedDistribution ν ρ hb T (Hecke.TestFunction.pullback α.symm.toHomeomorph f) =
      twistedDistribution μ π ha A f := by
  subst ν
  have hc := isAdmissible_comp_continuousMulEquiv ρ α hb
  have hconj : e.toLinearEquiv.conj A = T := by
    ext y
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact h v
  rw [← twistedDistribution_comp_equiv α μ ρ hb hc T f, ← hconj,
    twistedDistribution_eq_of_equivalent μ ha hc e A]

theorem principalRealization : PrincipalRealizationStatement.{u,v,w,i,g,r,o,a,l,h,b} := by
  intro W _ _ K B D x G _ _ _ _ _ _ _ _ μ _ θ α hθ hm ht V _ _ π ha hi e N χ ℓ hℓ hn
  let T := (D.gl x).extension
  let A := (e.toLinearEquiv.trans T).trans e.toLinearEquiv.symm
  have hA (v : V) : e (A v) = T (e v) := e.apply_symm_apply _
  have he (z : G) (v : V) : e (π z v) =
      ((D.gl x).glGroup.model (D.gl x).rep).representation (α z) (e v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' z) v
  have hint (z : G) (v : V) : A (π z v) = π (θ z) (A v) := by
    apply e.toLinearEquiv.injective
    change e (A (π z v)) = e (π (θ z) (A v))
    rw [hA, he, he, hA, ht]
    exact (D.gl x).intertwines _ _
  have h₀ : ℓ ≠ 0 := fun h => hℓ (congrArg Subtype.val h)
  let U : WhittakerTwist θ π ℓ := ⟨A, h₀, hint, hn⟩
  have hinj : Function.Injective (coefficientMap π ℓ) := by
    intro y z hyz
    apply (modelEquiv π ℓ hℓ).toLinearEquiv.injective
    exact Subtype.ext hyz
  let E := TwistedExtension.ofWhittaker U hθ hinj
  refine ⟨E, hA, hn, ?_⟩
  intro H _ _ β f
  exact realizesTwistedTrace α μ (D.gl x).glGroup.haar hm π
    ((D.gl x).glGroup.model (D.gl x).rep).representation ha (D.gl x).rep.property
    e E.op.toLinearMap T.toLinearMap hA f

end Langlands.Endoscopy.Generic
