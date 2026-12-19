import Langlands.Endoscopy.Tempered.CompositeBlockStatement
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Whittaker.Transport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d

theorem compositeBlock : CompositeBlockStatement.{u,v,w,i,g,r,o,a,e,l,b,d} := by
  intro W _ _ K B yp ym Q hQ F _ E _ _ _ _ _ n _ _ _ _ σ hσ μ _ α hμ hα V _ _ Y _ _ π ha eπ I q hq
    U χ Ω T hΩ hT
  let L : V ≃ₗ[ℂ] V := eπ.toLinearEquiv.trans (Q.extension.trans eπ.toLinearEquiv.symm)
  have hL : ∀ v, L v = eπ.symm (Q.extension (eπ v)) := fun v => rfl
  have hint : ∀ h, L.toLinearMap ∘ₗ π h =
      (π.comp (glTwist σ n hσ).toMonoidHom) h ∘ₗ L.toLinearMap := by
    intro h
    apply LinearMap.ext
    intro v
    change L (π h v) = π (glTwist σ n hσ h) (L v)
    rw [hL, hL]
    have h1 : eπ (π h v) = (Q.glGroup.model Q.rep).representation (α h) (eπ v) :=
      Representation.IntertwiningMap.isIntertwining _ _ eπ.toIntertwiningMap h v
    rw [h1, Q.intertwines, ← hα h]
    exact Representation.IntertwiningMap.isIntertwining _ _ eπ.symm.toIntertwiningMap _ _
  let A : Extension (glTwist σ n hσ) π := Representation.Equiv.mk L hint
  have hA : ∀ v, A v = eπ.symm (Q.extension (eπ v)) := fun v => rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · intro y
    rw [hA, hT y, Representation.Equiv.symm_apply_apply]
  · intro ℓ
    obtain ⟨c, hc⟩ := hΩ (functionalsComap q ℓ)
    have hcy : ∀ y', ℓ.val (q y') = c * Ω.val y' := fun y' => by
      have := congrArg (fun m : functionals U χ I => m.val y') hc
      simpa [functionalsComap_apply] using this
    apply LinearMap.ext
    intro v
    obtain ⟨y, rfl⟩ := hq v
    change ℓ.val (A (q y)) = ℓ.val (q y)
    rw [hA, hT y, Representation.Equiv.symm_apply_apply, hcy, hcy, T.normalized]
  · rintro f z ⟨N, c, φ, m, hp, hm, hmatch, hf, hz⟩
    have hadm : IsAdmissible ((Q.glGroup.model Q.rep).representation.comp α.toMonoidHom) :=
      isAdmissible_of_equiv eπ ha
    have h1 := LinearMap.congr_fun
      (twistedDistribution_eq_of_equivalent μ ha hadm eπ A.toLinearMap) f
    have hconj : eπ.toLinearEquiv.conj A.toLinearMap = Q.extension.toLinearMap := by
      apply LinearMap.ext
      intro w
      rw [LinearEquiv.conj_apply]
      change eπ (A (eπ.symm w)) = Q.extension w
      rw [hA, Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply]
    have h2 := twistedDistribution_comp_equiv α μ (Q.glGroup.model Q.rep).representation
      Q.rep.property hadm Q.extension.toLinearMap f
    have hhaar : ∀ (ν : Measure Q.glGroup.X) [ν.IsHaarMeasure], ν = Q.glGroup.haar →
        twistedDistribution ν (Q.glGroup.model Q.rep).representation Q.rep.property
          Q.extension.toLinearMap (Hecke.TestFunction.pullback α.symm.toHomeomorph f) =
        Q.extendedTheta (Hecke.TestFunction.pullback α.symm.toHomeomorph f) := by
      intro ν _ hν
      subst hν
      rfl
    rw [← h1, hconj, h2, hhaar _ hμ, hf, ← hz]
    unfold CompositeData.extendedTheta
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (c k * ·) (hQ (φ k) (m k) (hp k) (hm k) (hmatch k))

end Langlands.Endoscopy.Tempered
