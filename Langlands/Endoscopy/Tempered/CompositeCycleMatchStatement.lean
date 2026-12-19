import Langlands.Endoscopy.Tempered.CycleExtensionStatement
import Langlands.Endoscopy.Tempered.CompositeBlockStatement
import Langlands.Endoscopy.Real.LocalFormProduct

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open scoped TensorProduct

universe u v w i g r o a e l b d t

namespace CompositeData

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}

/-- The local output of a global comparison for a composite datum. Each matching
pair at the given place, multiplied by finitely many other local factors, gives
equal products. At each other factor the twisted and stable forms already agree,
and some test has nonzero stable value. -/
def ProductIdentity (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Real.LocalFormPair.{t}),
    (∀ j, (P j).twisted = (P j).stable) ∧ (∀ j, (P j).HasNonzeroTest) ∧
    ∀ (f : SchwartzBruhat Q.glGroup.X) (n : ℕ)
      (hp : Fin n → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin n → B.S.ConnectedTest (B.P ym).group), Q.Matches f hp hm →
      ∀ x : ∀ j, (P j).Test,
        Q.extendedTheta f * ∏ j, (P j).twisted (x j) =
          Q.value hp hm * ∏ j, (P j).stable (x j)

end CompositeData

/-- The composite block supplies both single-factor hypotheses of the cycle
extension. The product identity is specialized to the given place by cancelling
the other factors. `CompositeMatch` is total once every test on the twisted GL
coset matches some finite sum of tensors. With the Whittaker-normalized extension
`A` it computes the twisted trace, and the cycle of `m + 1` copies of the block
then carries the extension `A'` on which `CycleMatch` is total and exact. -/
def CompositeCycleMatchStatement : Prop :=
  CompositeBlockStatement.{u,v,w,i,g,r,o,a,e,l,b,d} → CycleExtensionStatement.{e,b} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym), Q.ProductIdentity.{u,v,w,i,g,r,o,a,t} →
    (∀ φ : SchwartzBruhat Q.glGroup.X, ∃ (k : ℕ) (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin k → B.S.ConnectedTest (B.P ym).group), Q.Matches φ hp hm) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ)
      [SecondCountableTopology (GeneralLinear n E)]
      [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (α : GeneralLinear n E ≃ₜ* Q.glGroup.X),
      μ.map α = Q.glGroup.haar →
      (∀ h, α (glTwist σ n hσ h) = Q.twist (α h)) →
    ∀ {V : Type b} [AddCommGroup V] [Module ℂ V] {Y : Type d} [AddCommGroup Y] [Module ℂ Y]
      (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
      (eπ : π.Equiv (((Q.glGroup.model Q.rep).representation).comp α.toMonoidHom))
      (I : Representation ℂ (GeneralLinear n E) Y) (q : I.IntertwiningMap π),
      Function.Surjective q →
    ∀ (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (Ω : functionals U χ I)
      (T : WhittakerTwist (glTwist σ n hσ) I Ω),
      (∀ ℓ : functionals U χ I, ∃ c : ℂ, ℓ = c • Ω) →
      (∀ y, Q.extension (eπ (q y)) = eπ (q (T.op y))) →
    ∀ (m : ℕ) (η : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E)),
      (∀ g j, η g j = if j = Fin.last m then glTwist σ n hσ (g (finRotate (m + 1) j))
                      else g (finRotate (m + 1) j)) →
    let τ := FiniteTensor.external (fun _ : Fin (m + 1) => π)
    let hτ := FiniteTensor.isAdmissible_external (fun _ : Fin (m + 1) => π) (fun _ => ha)
    let ν := Measure.pi fun _ : Fin (m + 1) => μ
    Q.Identity ∧
    ∃ A : Extension (glTwist σ n hσ) π,
      (∀ y, A (q y) = q (T.op y)) ∧
      (∀ ℓ : functionals U χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
      (∀ f, ∃ z, CompositeMatch Q α f z) ∧
      (∀ f z, CompositeMatch Q α f z → twistedDistribution μ π ha A.toLinearMap f = z) ∧
      ∃ A' : Extension η τ,
        (∀ v : Fin (m + 1) → V, A' (⨂ₜ[ℂ] j, v j) =
          ⨂ₜ[ℂ] j, if j = Fin.last m then A (v (finRotate (m + 1) j))
                    else v (finRotate (m + 1) j)) ∧
        (∀ f, ∃ z, CycleMatch μ m (CompositeMatch Q α) f z) ∧
        ∀ f z, CycleMatch μ m (CompositeMatch Q α) f z →
          twistedDistribution ν τ hτ A'.toLinearMap f = z

end Langlands.Endoscopy.Tempered
