import Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
universe u v w i g r o a a₀ e l b c d k t

/-- Recover the normalization of a composite twisted GL chart by tempered descent.
The transfer relation is independent of the operator initially recorded in the chart. -/
def CompositeSourceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym yp₀ ym₀ : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
    (Q₀ : CompositeData.{u,v,w,i,g,r,o,a₀} B yp₀ ym₀),
    Q₀.ProductIdentity.{u,v,w,i,g,r,o,a₀,t} →
    (∀ φ : SchwartzBruhat Q.glGroup.X, ∃ (k : ℕ) (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
      (hm : Fin k → B.S.ConnectedTest (B.P ym).group), Q.Matches φ hp hm) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      {κ : Type k} [Fintype κ] [DecidableEq κ] (n : ℕ) (d : Option κ → ℕ)
      [SecondCountableTopology (GeneralLinear n E)]
      [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
      [∀ i, SecondCountableTopology (GeneralLinear (d i) E)]
      [∀ i, LocallyCompactSpace (GeneralLinear (d i) E)]
      [∀ i, TotallyDisconnectedSpace (GeneralLinear (d i) E)]
      [∀ i, MeasurableSpace (GeneralLinear (d i) E)] [∀ i, BorelSpace (GeneralLinear (d i) E)]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (ν : ∀ i, Measure (GeneralLinear (d i) E)) [∀ i, (ν i).IsHaarMeasure]
      (α : GeneralLinear n E ≃ₜ* Q.glGroup.X) (α₀ : GeneralLinear (d none) E ≃ₜ* Q₀.glGroup.X),
      (ν none).map α₀ = Q₀.glGroup.haar →
      (∀ h, α₀ (glTwist σ (d none) hσ h) = Q₀.twist (α₀ h)) →
    ∀ {U : Option κ → Type c} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
      (ρ : ∀ i, Representation ℂ (GeneralLinear (d i) E) (U i)) (hρ : ∀ i, IsAdmissible (ρ i))
      (eρ : (ρ none).Equiv (((Q₀.glGroup.model Q₀.rep).representation).comp α₀.toMonoidHom))
      {Y : Type d} [AddCommGroup Y] [Module ℂ Y]
      (I : Representation ℂ (GeneralLinear (d none) E) Y) (q : I.IntertwiningMap (ρ none)),
      Function.Surjective q →
    ∀ (N₀ : Subgroup (GeneralLinear (d none) E)) (χ₀ : N₀ →* ℂˣ) (Ω : functionals N₀ χ₀ I)
      (T : WhittakerTwist (glTwist σ (d none) hσ) I Ω),
      (∀ ℓ : functionals N₀ χ₀ I, ∃ c : ℂ, ℓ = c • Ω) →
      (∀ y, Q₀.extension (eρ (q y)) = eρ (q (T.op y))) →
    ∀ {V : Type b} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n E) V)
      (ha : IsAdmissible π) (N : Subgroup (GeneralLinear n E)) (χ : N →* ℂˣ)
      (ct : SchwartzBruhat (GeneralLinear n E) → SchwartzBruhat (∀ i, GeneralLinear (d i) E)),
      (∀ A₀ : Extension (glTwist σ (d none) hσ) (ρ none),
        (∀ y, A₀ (q y) = q (T.op y)) →
        (∀ ℓ : functionals N₀ χ₀ (ρ none), ℓ.val.comp A₀.toLinearMap = ℓ.val) →
        ∃ A : Extension (glTwist σ n hσ) π,
          (∀ ℓ : functionals N χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
          ∀ f, twistedDistribution μ π ha A.toLinearMap f =
            twistedDistribution (Measure.pi ν) (FiniteTensor.external ρ)
              (FiniteTensor.isAdmissible_external ρ hρ)
              (PiTensorProduct.map
                (Function.update (fun i => (1 : Module.End ℂ (U i))) none A₀.toLinearMap))
              (ct f)) →
      (∀ (f : SchwartzBruhat (GeneralLinear n E)) (k : ℕ)
        (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
        (hm : Fin k → B.S.ConnectedTest (B.P ym).group),
        Q.Matches (Hecke.TestFunction.pullback α.symm.toHomeomorph f) hp hm →
        ∃ (M : ℕ) (a : Fin M → ∀ i, SchwartzBruhat (GeneralLinear (d i) E)) (z : Fin M → ℂ),
          ct f = ∑ l, SchwartzBruhat.piTensor (a l) ∧
          (∀ l, CompositeMatch Q₀ α₀ (a l none) (z l)) ∧
          Q.value hp hm = ∑ l, z l *
            ∏ j, Character.distribution (ν (some j)) (ρ (some j)) (hρ (some j))
              (a l (some j))) →
    ∀ (_eπ : π.Equiv ((Q.glGroup.model Q.rep).representation.comp α.toMonoidHom)),
      μ.map α = Q.glGroup.haar → (∀ h, α (glTwist σ n hσ h) = Q.twist (α h)) →
      Continuous (glTwist σ n hσ) → π.IsIrreducible →
    ∀ (ω : functionals N χ π), ω ≠ 0 → (∀ ℓ : functionals N χ π, ∃ c : ℂ, ℓ = c • ω) →
      yp.G.degree + ym.G.degree = n → yp.G.Tempered yp.ψ → ym.G.Tempered ym.ψ →
    Q₀.Identity ∧
    ∃ A : Extension (glTwist σ n hσ) π,
      (∀ ℓ : functionals N χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
      Function.Involutive A ∧
      (∀ f, ∃ z, CompositeMatch Q α f z) ∧
      (∀ f z, CompositeMatch Q α f z → twistedDistribution μ π ha A.toLinearMap f = z) ∧
      (∀ C : Extension (glTwist σ n hσ) π,
        (∀ f z, CompositeMatch Q α f z → twistedDistribution μ π ha C.toLinearMap f = z) → C = A) ∧
      (∀ b : π.Equiv ((Q.glGroup.model Q.rep).representation.comp α.toMonoidHom),
        (Q.Identity ↔ ∀ v, Q.extension (b v) = b (A v)) ∧
        (Q.Identity ↔ ∀ v, ω.val (b.symm (Q.extension (b v))) = ω.val v)) ∧
      (∀ (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : ZMod 2), s ≠ 0 →
        IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,b} D n σ hσ s μ π ha N χ (CompositeMatch Q α))

end Langlands.Endoscopy.Tempered
