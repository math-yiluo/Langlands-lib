import Langlands.Endoscopy.DualRootDatum
import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # The standard Levi cut out by the connected fixed dual centre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {Γ : Type} [Group Γ]

/-- Cocharacters of the connected fixed centre on the dual side, expressed
in the character lattice of the original torus for the indicated roots. -/
def fixedDualCocharacters (P : BasedDatum.{0,0,0})
    (ρ : Γ →* basedAutomorphisms P.datum P.base) (S : Set P.I) : Set P.X :=
  {x | (∀ γ, (ρ γ).val.weightEquiv x = x) ∧ ∀ i ∈ S, P.datum.coroot' i x = 0}

/-- Change the torus identification by a Weyl element to make the
centralizer standard, with the same connected fixed dual centre as the
endoscopic group. The corrected Galois actions differ inside this Levi. -/
def DiagramDominantLeviStatement : Prop :=
  ∀ {Γ : Type} [Group Γ] (P H : BasedDatum.{0,0,0})
    (ρ : Γ →* basedAutomorphisms P.datum P.base)
    (σ : Γ →* basedAutomorphisms H.datum H.base)
    (pull : P.X ≃ₗ[ℤ] H.X) (ι : H.I ↪ P.I),
    (∀ i x, H.datum.coroot' i (pull x) = P.datum.coroot' (ι i) x) →
    (∀ γ, ∃ w : P.datum.weylGroup, ∀ x,
      pull ((w.val * (ρ γ).val).weightEquiv x) = (σ γ).val.weightEquiv (pull x)) →
    ∃ (w : P.datum.weylGroup) (μ : P.X) (ν : P.Y),
      let t := w.val.weightEquiv.symm.trans pull
      let U := t ⁻¹' fixedDualCocharacters H σ Set.univ
      let S := {i | ∀ x ∈ U, P.datum.coroot' i x = 0}
      μ ∈ U ∧ (∀ i ∈ P.simple, 0 ≤ P.datum.coroot' i μ) ∧
      S = {i | P.datum.coroot' i μ = 0} ∧
      (∀ i ∈ P.simple, 0 ≤ P.datum.root' i ν) ∧
      S = {i | P.datum.root' i ν = 0} ∧
      (∀ γ, (ρ γ).val.coweightEquiv ν = ν) ∧
      (∀ γ, (ρ γ).val.indexEquiv '' S = S) ∧
      (∀ i, w.val.indexEquiv (ι i) ∈ S) ∧
      (∀ γ, ∃ a : P.datum.weylGroup, a.val.weightEquiv ∈ leviWeyl P S ∧
        ∀ x, t ((a.val * (ρ γ).val).weightEquiv x) = (σ γ).val.weightEquiv (t x)) ∧
      U = fixedDualCocharacters P ρ S

end Langlands.Endoscopy.Weighted
