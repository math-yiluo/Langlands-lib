import Langlands.Endoscopy.Weighted.InducedPairs
import Langlands.Endoscopy.Weighted.CommonDescentProof
import Langlands.Endoscopy.Weighted.DescentCoefficientProof
import Langlands.Endoscopy.Weighted.ProjectedToralPairProof
import Langlands.Endoscopy.Weighted.PlacedDescentCoefficientProof
import Langlands.Endoscopy.Weighted.EllipticCenterGeometryProof

/-! # The paired Lie comparisons on the common set of elliptic parameters: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection

universe u v w t

/-- `InducedPairsStatement` follows from the projected toral comparison, the
placed descent coefficient calculation and the fixed centre geometry, together
with the published common descent expansion and the corrected coefficient. -/
theorem inducedPairs_of (hp : ProjectedToralPairStatement.{t})
    (hc : ∀ {D Dbar E L H A B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
      {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
      {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L}
      {iH : DualPlacement Dbar H}
      {sE : Γ →* basedAutomorphisms E.datum E.base}
      {sL : Γ →* basedAutomorphisms L.datum L.base}
      {sH : Γ →* basedAutomorphisms H.datum H.base}
      {f : Dbar.Y →+ D.Y} {M : LeviPair ρ} (c : DescentCorootData iE iL iH sE sL sH f M),
      PlacedDescentCoefficientStatement c)
    (hg : ∀ (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] (E : Type u) (Λ : Type v)
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      EllipticCenterGeometryStatement.{u, v, w} D K B Γ E Λ) :
    InducedPairsStatement.{u, v, w, t} := by
  intro D K B Γ _ _ E Λ _ _ _ _ X _ _ _ _ C hL F _ _ _ _ _ π I S sI sJ hI hJ hS
  obtain ⟨hcomp, hprod, -, P, hP⟩ := hg D K B Γ E Λ X C hL
  obtain ⟨hidx, hsum⟩ :=
    commonDescent.{0, 0, u, v, w} X hcomp hprod C.Z P (fun x => (hP x).centers)
  have hj : ∀ x, (I x).j (I x).b₁ = (I x).b₂ := fun x => (I x).corresponds hp
  have hterm : ∀ x, C.Realizes x (P x) ∧ (I x).CorrectedRatio (P x) ∧
      ((P x).cI (X.dI x.val.2) : ℂ) * sI (X.eI x).1 (X.eI x).2.val =
      ((P x).cJ (X.dI x.val.2) : ℂ) * sJ (X.eJ x).1 (X.eJ x).2.val := by
    intro x
    obtain ⟨hb, hf, -⟩ := hidx x
    have hi := (I x).inputs (hc (I x).coroots) (hP x) hb hf
    obtain ⟨hr, he⟩ :=
      (I x).compare (fun m => descentCoefficient m _) hi (S x) (hj x) (hS x)
    refine ⟨hP x, hr, ?_⟩
    rw [hI x, hJ x]
    exact he
  refine ⟨hj, ⟨P, hterm⟩, ?_⟩
  obtain ⟨h₁, h₂⟩ := hsum sI sJ
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun x _ => (hterm x).2.2

/-- The paired Lie comparisons on the common set of elliptic parameters. -/
theorem inducedPairs : InducedPairsStatement.{u, v, w, t} :=
  inducedPairs_of projectedToralPair (fun c => placedDescentCoefficient c)
    (fun D K B Γ _ E Λ _ _ _ => ellipticCenterGeometry D K B Γ E Λ)

end Langlands.Endoscopy.Weighted
