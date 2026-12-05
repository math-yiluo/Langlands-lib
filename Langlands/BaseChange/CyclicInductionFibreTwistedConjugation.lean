import Langlands.BaseChange.CyclicInductionFibreTensorMatching
import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.Clifford.Classes

/-! # Change of basis in a twisted local trace -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe u v

/-- An inner change of coordinates in the lower group transports its Haar
measure, its test function, and its nonzero determinant intertwiner. -/
def CyclicInductionFibreTwistedConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] (n : ℕ)
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (V : Type v) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (κ : Fˣ →* Circle) (A : Module.End ℂ V), IsKappaIntertwiner κ π A →
    ∀ x : GeneralLinear n F,
      let e := continuousInnerEquiv x
      ∃ B : Module.End ℂ V, IsKappaIntertwiner κ π B ∧
        ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
          (f : SchwartzBruhat (GeneralLinear n F)),
          haveI := e.isHaarMeasure_map μ
          twistedDistribution (μ.map e) π hπ B f =
            twistedDistribution μ π hπ A (Hecke.TestFunction.pullback e.toHomeomorph f)

theorem cyclicInductionFibreTwistedConjugation :
    CyclicInductionFibreTwistedConjugationStatement.{u, v} := by
  intro F _ _ _ n _ _ _ _ _ V _ _ π hπ κ A hA x e
  let πe := π.comp e.toMonoidHom
  let T : π.Equiv πe :=
    (Clifford.conjCompEquiv π x e.toMonoidHom (fun _ => rfl)).symm
  let B : Module.End ℂ V := T.toLinearEquiv.conj A
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro h
    apply hA.1
    apply T.toLinearEquiv.conj.injective
    simpa only [map_zero] using h
  · intro y
    obtain ⟨g, rfl⟩ := e.surjective y
    have hπg : T.toLinearEquiv.conj (π g) = π (e g) := by
      ext z
      have h := Representation.IntertwiningMap.isIntertwining _ _
        T.toIntertwiningMap g (T.toLinearEquiv.symm z)
      change T.toLinearEquiv (π g (T.toLinearEquiv.symm z)) =
        π (e g) (T.toLinearEquiv (T.toLinearEquiv.symm z)) at h
      simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using h
    have hDet : GeneralLinear.determinant (e g) = GeneralLinear.determinant g := by
      change GeneralLinear.determinant (x * g * x⁻¹) = GeneralLinear.determinant g
      simp [mul_assoc]
    have h := congrArg T.toLinearEquiv.conj (hA.2 g)
    simpa only [LinearEquiv.conj_comp, map_smul, hπg, hDet, B] using h
  · intro μ _ f
    let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
    have hπe : IsAdmissible πe := isAdmissible_comp_continuousMulEquiv π e hπ
    let f' := Hecke.TestFunction.pullback e.toHomeomorph f
    have hf : Hecke.TestFunction.pullback e.symm.toHomeomorph f' = f := by
      ext g
      exact congrArg f (e.apply_symm_apply g)
    calc
      twistedDistribution (μ.map e) π hπ B f = twistedDistribution μ πe hπe B f' := by
        rw [twistedDistribution_comp_equiv e μ π hπ hπe B f', hf]
      _ = twistedDistribution μ π hπ A f' := by
        rw [twistedDistribution_eq_of_equivalent μ hπ hπe T A]

end Langlands.BaseChange
