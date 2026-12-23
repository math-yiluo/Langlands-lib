import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker GeneralLinear
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField

universe u uP uA v w i g r o a b

set_option maxHeartbeats 2000000 in
/-- On a positive-degree ordinary standard lift below the ambient degree,
the principal transfer relation determines the twist on any realization
of the same parameter, independently of the comparison isomorphism. -/
def StandardLiftSourceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (cGL : FullMap.{u,uP,uA} F) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (G : Classification.Index (Quadratic (localWeilGroup F))) (M : G.ProperLevi),
    TemperedStandardLiftBelow F ψ.complex cGL L G.degree →
    let D := L.transfer none
    (∀ y : Key (W := localWeilGroup F) none, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
    ∀ (x : Key (W := localWeilGroup F) none) (hn : 0 < x.G.degree),
    x.G.degree ∈ M.blocks → x.G.Tempered x.ψ →
    (∀ f, ∃ h, (D.gl x).matching (D.gl x).principal f h) →
    let H := GeneralLinear x.G.degree F.Carrier
    let N := upperUnipotent x.G.degree F.Carrier
    let χ := entrywiseCharacter ψ.complex x.G.degree
    let σ := (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
    let θ := glTwist σ x.G.degree (one_mul 1)
    ∀ [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H],
    x.G.degree < G.degree ∧
    ∃ (e : H ≃ₜ* (D.gl x).glGroup.X) (μ : Measure H) (_ : μ.IsHaarMeasure),
      μ.map e = (D.gl x).glGroup.haar ∧ (∀ h, e (θ h) = (D.gl x).twist (e h)) ∧
    ∀ (φ : LRep .nonarchimedean x.G.Weil x.G.degree)
      (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) x.G.degree),
    RepresentsTemperedParameter x.G x.ψ φ →
    (∀ w y, φ.val (w, y) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), y)) →
    ∀ {V : Type b} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V),
    IsGLParameterOf F cGL ⟨x.G.degree, hn⟩ (baseWeilEquiv F).toMulEquiv.toMonoidHom φ₀ π →
    π.IsIrreducible ∧ Module.finrank ℂ (functionals N χ π) = 1 ∧
    Nonempty (π.Equiv (standardLiftRep L x e)) ∧
    ∃ ha : IsAdmissible π,
      (∀ t : ZMod 2, t ≠ 0 → IsBlockCharacterSource.{u,v,w,i,g,r,o,a,u,u,b,r}
        D x.G.degree σ (one_mul 1) t μ π ha N χ (PrincipalMatch D x e)) ∧
      ∃ A : Extension θ π,
        (∀ (b' : π.Equiv (standardLiftRep L x e)) v, b' (A v) = (D.gl x).extension (b' v)) ∧
        (∀ ℓ : functionals N χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
        (∀ v, A (A v) = v) ∧
        (∀ f, ∃ z, PrincipalMatch D x e f z) ∧
        (∀ f z, PrincipalMatch D x e f z → twistedDistribution μ π ha A.toLinearMap f = z) ∧
        ∀ A' : Extension θ π,
          (∀ f z, PrincipalMatch D x e f z → twistedDistribution μ π ha A'.toLinearMap f = z) →
          A' = A

end Langlands.Endoscopy.Tempered
