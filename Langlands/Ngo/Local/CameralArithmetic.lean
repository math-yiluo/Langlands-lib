import Langlands.Ngo.Local.CameralSplitting
import Langlands.Ngo.Local.CyclicCentreImage
import Langlands.Ngo.Local.TameTransport
import Mathlib.Topology.LocallyConstant.Basic

/-! # Arithmetic actions on the field cut out by cameral monodromy -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

universe u v t

/-- An action on the geometric closure and on the root datum extending inertia
induces compatible actions on the branch field and on cocharacters. -/
def CameralArithmeticStatement : Prop :=
  ∀ {K : Type u} [Field K] (D : BasedDatum.{v,u,u})
    (π : Inertia K →* D.datum.weylGroup) [IsGalois (LaurentSeries K) (monodromyField π)]
    {Γ : Type t} [Group Γ] (N : Subgroup Γ) [N.Normal] (iN : Inertia K ≃* N)
    (σ : Γ →* RingAut (GeometricClosure K)) (A : Γ →* D.datum.Aut),
    (∀ i z, σ (iN i).val z = i z) → (∀ i, A (iN i).val = (π i).val) →
    ∃! a : (Γ →* RingAut (monodromyField π)) × Representation ℤ Γ D.Y,
      (∀ γ z, (a.1 γ z).val = σ γ z.val) ∧
      (∀ γ n, a.2 γ n = ((A γ)⁻¹).coweightMap n) ∧
      (∀ i z, a.1 (iN i).val z = branchGalois π i z) ∧
      (∀ i n, a.2 (iN i).val n = cocharacterRep D π i n) ∧
      (∀ [TopologicalSpace Γ], IsLocallyConstant ⇑A →
        ∀ n, IsLocallyConstant (fun γ => a.2 γ n)) ∧
      ∀ γ, let b := ((A γ)⁻¹).weightMap
        (∀ k : K →+* K, TameBaseCompatible k (σ γ).toRingHom →
          TameBaseCompatible k (a.1 γ).toRingHom) ∧
        (∀ i', ∃ i, (iN i).val = γ⁻¹ * (iN i').val * γ ∧
          (∀ z, a.1 γ (branchGalois π i z) = branchGalois π i' (a.1 γ z)) ∧
          ∀ x, b (characterRep D π i' x) = characterRep D π i (b x)) ∧
        (∀ n x, D.datum.toLinearMap x (a.2 γ n) = D.datum.toLinearMap (b x) n) ∧
        Function.Bijective b ∧ Q D ≤ (Q D).comap b

end Langlands.Ngo.Local
