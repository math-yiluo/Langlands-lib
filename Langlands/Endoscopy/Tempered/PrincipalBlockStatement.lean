import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.Classification.StandardDescentProof
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Endoscopy.WhittakerTwist
import Langlands.BaseChange.TwistedLocalGroupTransport

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d

/-- Principal endoscopic values on the twisted GL coset, written in the source
coordinates and allowing finite combinations of matches. -/
def PrincipalMatch {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {H : Type e} [Group H] [TopologicalSpace H] (α : H ≃ₜ* (D.gl x).glGroup.X)
    (f : SchwartzBruhat H) (z : ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (φ : Fin n → SchwartzBruhat (D.gl x).glGroup.X)
    (h : Fin n → B.S.ConnectedTest (B.P x).group),
    (∀ k, (D.gl x).matching (D.gl x).principal (φ k) (h k)) ∧
    Hecke.TestFunction.pullback α.symm.toHomeomorph f = ∑ k, c k • φ k ∧
    (∑ k, c k * B.S.connectedValue (B.P x) (B.packet x) (h k)) = z

/-- For a block with principal datum of the same degree, descend the standard
module normalization to the generic quotient, and apply lower-degree ECR1. -/
def PrincipalBlockStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y) →
    ∀ (x : Key K) (n : ℕ), n ∈ M.blocks → x.G.degree = n → x.G.Tempered x.ψ →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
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
    ∃ A : Extension (glTwist σ n hσ) π,
      (∀ y, A (q y) = q (T.op y)) ∧
      (∀ ℓ : functionals U χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
      ∀ f z, PrincipalMatch D x α f z → twistedDistribution μ π ha A.toLinearMap f = z

end Langlands.Endoscopy.Tempered
