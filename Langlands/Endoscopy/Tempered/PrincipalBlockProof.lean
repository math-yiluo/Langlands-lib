import Langlands.Endoscopy.Tempered.PrincipalBlockStatement
import Langlands.BaseChange.SigmaLiftTransport

/-! # Descent of the principal GL extension to a quotient -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d

/-- Equal measures give equal twisted distributions; the measure-class instances
are propositions. -/
private theorem twistedDistribution_congr_measure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {μ ν : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant] (h : μ = ν)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V) :
    twistedDistribution μ ρ hρ A = twistedDistribution ν ρ hρ A := by
  subst h
  rfl

/-- The principal extension, transported back to `π` through `eπ`, descends the
operator `T.op` along `q`, fixes every Whittaker functional of `π` and has the
transferred values supplied by lower-degree ECR1. -/
theorem principalBlock : PrincipalBlockStatement.{u, v, w, i, g, r, o, a, e, l, b, d} := by
  intro W _ _ K B D G M hECR x n hn hdeg htemp F _ E _ _ _ _ _ _ _ _ _ σ hσ μ _ α hμ hα
    V _ _ Y _ _ π ha eπ I q hq U χ Ω T huniq hdiag
  -- Lower-degree ECR1 applies to the block, whose degree is strictly smaller.
  have hsmall : x.G.Smaller G := by
    unfold Index.Smaller
    rw [hdeg]
    exact ((standardDescent (Quadratic W)).2 G M).2 n hn
  have hE : D.ECR1 x := hECR x hsmall htemp
  let θ := glTwist σ n hσ
  -- Transport of the principal extension operator back to `π`.
  have hint : ∀ (h : GeneralLinear n E) (v : V),
      eπ.symm ((D.gl x).extension (eπ (π h v))) =
        π (θ h) (eπ.symm ((D.gl x).extension (eπ v))) := by
    intro h v
    have h1 : eπ (π h v) = ((D.gl x).glGroup.model (D.gl x).rep).representation (α h) (eπ v) :=
      Representation.IntertwiningMap.isIntertwining _ _ eπ.toIntertwiningMap h v
    have h2 := (D.gl x).intertwines (α h) (eπ v)
    have h3 : eπ.symm (((D.gl x).glGroup.model (D.gl x).rep).representation (α (θ h))
        ((D.gl x).extension (eπ v))) = π (θ h) (eπ.symm ((D.gl x).extension (eπ v))) :=
      Representation.IntertwiningMap.isIntertwining _ _ eπ.symm.toIntertwiningMap (θ h)
        ((D.gl x).extension (eπ v))
    rw [h1, h2, ← hα h]
    exact h3
  let A : Extension θ π :=
    Representation.Equiv.mk
      (eπ.toLinearEquiv.trans ((D.gl x).extension.trans eπ.toLinearEquiv.symm))
      (fun h => LinearMap.ext fun v => hint h v)
  have hAapp : ∀ v, A v = eπ.symm ((D.gl x).extension (eπ v)) := fun v => rfl
  have hAq : ∀ y, A (q y) = q (T.op y) := by
    intro y
    rw [hAapp, hdiag y]
    exact eπ.symm_apply_apply _
  refine ⟨A, hAq, ?_, ?_⟩
  · -- Whittaker normalization: pull each quotient functional back along `q`.
    intro ℓ
    let m : functionals U χ I := ⟨ℓ.val.comp q.toLinearMap, fun u y => by
      change ℓ.val (q (I (u : GeneralLinear n E) y)) = (χ u : ℂ) * ℓ.val (q y)
      rw [Representation.IntertwiningMap.isIntertwining _ _ q]
      exact ℓ.property u (q y)⟩
    obtain ⟨c, hc⟩ := huniq m
    have key : ∀ z, ℓ.val (q z) = c * Ω.val z := by
      intro z
      have hz := congrArg (fun m' : functionals U χ I => m'.val z) hc
      simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul] at hz
      exact hz
    apply LinearMap.ext
    intro v
    obtain ⟨y, rfl⟩ := hq v
    change ℓ.val (A (q y)) = ℓ.val (q y)
    rw [hAq, key, key, T.normalized]
  · -- The trace identity, by transport and linearity from ECR1.
    rintro f z ⟨k, c, φ, h, hmatch, hpull, hsum⟩
    let ρ := ((D.gl x).glGroup.model (D.gl x).rep).representation
    let X := (D.gl x).extension
    have hρ : IsAdmissible ρ := (D.gl x).rep.property
    have hρα : IsAdmissible (ρ.comp α.toMonoidHom) := isAdmissible_comp_continuousMulEquiv ρ α hρ
    have hconj : eπ.toLinearEquiv.conj A.toLinearMap = X.toLinearMap := by
      apply LinearMap.ext
      intro w
      rw [LinearEquiv.conj_apply_apply]
      change eπ (eπ.symm (X (eπ (eπ.symm w)))) = X w
      rw [eπ.apply_symm_apply, eπ.apply_symm_apply]
    have h1 : twistedDistribution μ π ha A.toLinearMap f =
        twistedDistribution μ (ρ.comp α.toMonoidHom) hρα X.toLinearMap f := by
      rw [← hconj]
      exact (LinearMap.congr_fun
        (twistedDistribution_eq_of_equivalent μ ha hρα eπ A.toLinearMap) f).symm
    let _ := α.isHaarMeasure_map μ
    have h2 : twistedDistribution μ (ρ.comp α.toMonoidHom) hρα X.toLinearMap f =
        twistedDistribution (μ.map α) ρ hρ X.toLinearMap
          (Hecke.TestFunction.pullback α.symm.toHomeomorph f) :=
      twistedDistribution_comp_equiv α μ ρ hρ hρα X.toLinearMap f
    have h3 := LinearMap.congr_fun
      (twistedDistribution_congr_measure hμ ρ hρ X.toLinearMap)
      (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
    rw [h1, h2, h3, hpull, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact hE (φ j) (h j) (hmatch j)

end Langlands.Endoscopy.Tempered
