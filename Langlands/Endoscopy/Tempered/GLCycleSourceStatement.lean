import Langlands.Endoscopy.Tempered.PrincipalBlockStatement
import Langlands.Endoscopy.Tempered.CompositeBlockStatement
import Langlands.Endoscopy.Tempered.CycleNormalizationStatement
import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolic

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d x

/-- Single-block data before passing to a signed cycle. In the twisted case
the extension in the endoscopic chart must descend from the indicated
Whittaker-normalized operator on a presentation of the representation. -/
def IsBlockCharacterSource {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {F : Type l} [Field F]
    {E : Type e} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (n : ℕ) [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2) (μ : Measure (GeneralLinear n E))
    [μ.IsHaarMeasure] {V : Type b} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
    (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ)
    (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop) : Prop :=
  (t = 0 ∧ Single = fun f z => Character.distribution μ π ha f = z) ∨
  (t ≠ 0 ∧ ∃ (Y : Type d) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (I : Representation ℂ (GeneralLinear n E) Y) (q : I.IntertwiningMap π)
    (Ω : functionals U χ I) (T : WhittakerTwist (glTwist σ n hσ) I Ω),
    Function.Surjective q ∧ (∀ ℓ : functionals U χ I, ∃ c : ℂ, ℓ = c • Ω) ∧
    ((∃ (y : Key K) (α : GeneralLinear n E ≃ₜ* (D.gl y).glGroup.X)
        (b : π.Equiv (((D.gl y).glGroup.model (D.gl y).rep).representation.comp α.toMonoidHom)),
      y.G.degree = n ∧ y.G.Tempered y.ψ ∧ μ.map α = (D.gl y).glGroup.haar ∧
      (∀ h, α (glTwist σ n hσ h) = (D.gl y).twist (α h)) ∧
      (∀ v, (D.gl y).extension (b (q v)) = b (q (T.op v))) ∧
      (∀ f, ∃ h, (D.gl y).matching (D.gl y).principal f h) ∧ Single = PrincipalMatch D y α) ∨
     (∃ (yp ym : Key K) (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
        (α : GeneralLinear n E ≃ₜ* Q.glGroup.X)
        (b : π.Equiv ((Q.glGroup.model Q.rep).representation.comp α.toMonoidHom)),
      yp.G.degree + ym.G.degree = n ∧ yp.G.Tempered yp.ψ ∧ ym.G.Tempered ym.ψ ∧
      μ.map α = Q.glGroup.haar ∧ (∀ h, α (glTwist σ n hσ h) = Q.twist (α h)) ∧
      (∀ v, Q.extension (b (q v)) = b (q (T.op v))) ∧ Q.Identity ∧
      (∀ f, ∃ (k : ℕ) (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
        (hm : Fin k → B.S.ConnectedTest (B.P ym).group), Q.Matches f hp hm) ∧
      Single = CompositeMatch Q α)))

/-- Each split wing width occurs in a numerical one-block Levi. For any
proper Levi the three single-block character sources supply the GL input
for cycle normalization, with strict degree descent. -/
def GLCycleSourceStatement : Prop :=
  (∀ (Q : Type u) (m : ℕ), 0 < m → ∀ (c : EvenOrthogonal.Cuts m) (j : c.finish.ends),
    ∃ M : (Index.splitEven (m + 1) : Index Q).ProperLevi, M.blocks = [c.finish.width j]) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ), n ∈ M.blocks →
    ∀ [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [SecondCountableTopology (GeneralLinear n E)] [MeasurableSpace (GeneralLinear n E)]
      [BorelSpace (GeneralLinear n E)] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2)
      (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      {V : Type b} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
      (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (ω : functionals U χ π)
      (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop),
      ω ≠ 0 → (∀ ℓ : functionals U χ π, ∃ c : ℂ, ℓ = c • ω) →
      IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,d} D n σ hσ t μ π ha U χ Single →
    ∀ (m : ℕ) (η : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E)),
      (∀ h j, η h j = if j = Fin.last m then cycleTwist σ hσ n t (h (finRotate (m + 1) j))
        else h (finRotate (m + 1) j)) →
    ∀ {X : Type x} [AddCommGroup X] [Module ℂ X]
      (τ : Representation ℂ (Fin (m + 1) → GeneralLinear n E) X),
      Nonempty (τ.Equiv (FiniteTensor.external (fun _ : Fin (m + 1) => π))) →
      n < G.degree ∧ IsGLCycle.{l,e,e,b,x} σ hσ n m t (Measure.pi (fun _ : Fin (m + 1) => μ))
        η (cycleSubgroup U m) (cycleCharacter U m χ) τ (CycleMatch μ m Single)

end Langlands.Endoscopy.Tempered
