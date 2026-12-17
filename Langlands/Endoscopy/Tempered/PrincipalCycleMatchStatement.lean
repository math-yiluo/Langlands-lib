import Langlands.Endoscopy.Tempered.CycleExtensionStatement
import Langlands.Endoscopy.Tempered.PrincipalBlockStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open scoped TensorProduct

universe u v w i g r o a e l b d

/-- The principal block identity supplies both single-factor hypotheses of the
cycle extension. `PrincipalMatch` is total once every test on the twisted GL
coset has a principal transfer. With the Whittaker-normalized extension `A` it
computes the twisted trace, and the cycle of `m + 1` copies of the block then
carries the extension `A'` on which `CycleMatch` is total and exact. -/
def PrincipalCycleMatchStatement : Prop :=
  PrincipalBlockStatement.{u,v,w,i,g,r,o,a,e,l,b,d} → CycleExtensionStatement.{e,b} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
    ∀ (x : Key K) (n : ℕ), n ∈ M.blocks → x.G.degree = n → x.G.Tempered x.ψ →
    (∀ φ : SchwartzBruhat (D.gl x).glGroup.X, ∃ h, (D.gl x).matching (D.gl x).principal φ h) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      [SecondCountableTopology (GeneralLinear n E)]
      [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (α : GeneralLinear n E ≃ₜ* (D.gl x).glGroup.X),
      μ.map α = (D.gl x).glGroup.haar →
      (∀ h, α (glTwist σ n hσ h) = (D.gl x).twist (α h)) →
    ∀ {V : Type b} [AddCommGroup V] [Module ℂ V] {Y : Type d} [AddCommGroup Y] [Module ℂ Y]
      (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
      (eπ : π.Equiv ((((D.gl x).glGroup.model (D.gl x).rep).representation).comp α.toMonoidHom))
      (I : Representation ℂ (GeneralLinear n E) Y) (q : I.IntertwiningMap π),
      Function.Surjective q →
    ∀ (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (Ω : functionals U χ I)
      (T : WhittakerTwist (glTwist σ n hσ) I Ω),
      (∀ ℓ : functionals U χ I, ∃ c : ℂ, ℓ = c • Ω) →
      (∀ y, (D.gl x).extension (eπ (q y)) = eπ (q (T.op y))) →
    ∀ (m : ℕ) (η : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E)),
      (∀ g j, η g j = if j = Fin.last m then glTwist σ n hσ (g (finRotate (m + 1) j))
                      else g (finRotate (m + 1) j)) →
    let τ := FiniteTensor.external (fun _ : Fin (m + 1) => π)
    let hτ := FiniteTensor.isAdmissible_external (fun _ : Fin (m + 1) => π) (fun _ => ha)
    let ν := Measure.pi fun _ : Fin (m + 1) => μ
    ∃ A : Extension (glTwist σ n hσ) π,
      (∀ y, A (q y) = q (T.op y)) ∧
      (∀ ℓ : functionals U χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
      (∀ f, ∃ z, PrincipalMatch D x α f z) ∧
      (∀ f z, PrincipalMatch D x α f z → twistedDistribution μ π ha A.toLinearMap f = z) ∧
      ∃ A' : Extension η τ,
        (∀ v : Fin (m + 1) → V, A' (⨂ₜ[ℂ] j, v j) =
          ⨂ₜ[ℂ] j, if j = Fin.last m then A (v (finRotate (m + 1) j))
                    else v (finRotate (m + 1) j)) ∧
        (∀ f, ∃ z, CycleMatch μ m (PrincipalMatch D x α) f z) ∧
        ∀ f z, CycleMatch μ m (PrincipalMatch D x α) f z →
          twistedDistribution ν τ hτ A'.toLinearMap f = z

end Langlands.Endoscopy.Tempered
