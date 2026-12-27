import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots
import Langlands.Endoscopy.TwistedTransferFactor.OrbitSign

/-! # The second twisted factor under change of a-data -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor hiding rootArgument
open SimultaneousTransfer

universe u

namespace RestrictedRoots

/-- Keep the root norms, dual norms and types, and replace the a-data.
Nonvanishing of the KS arguments is independent of this change. -/
def withAData {F : Type u} [Field F] (D : RestrictedRoots F)
    {a' : D.X → D.Kˣ} (ha' : IsADatum D.ρ D.R a') : RestrictedRoots F :=
  { D with
    a := a'
    adata := ha'
    regular := by
      intro x hx
      have h := D.regular x hx
      unfold rootArgument at h ⊢
      split_ifs at * <;> first | exact h | simpa only [ne_eq, div_eq_zero_iff,
        Units.ne_zero, or_false] using h }

end RestrictedRoots

/-- Only symmetric orbits of type R1 with dual norm -1 contribute to the
change in the product of the KS second terms on indivisible roots. -/
def SecondVariationStatement : Prop :=
  ∀ {F : Type u} [Field F] (D : RestrictedRoots F)
    {a' : D.X → D.Kˣ} (ha' : IsADatum D.ρ D.R a')
    {χ : D.X → D.Kˣ → ℂˣ} (hχ : IsChiDatum D.ρ D.R χ),
    (RestrictedRoots.product (D := D.withAData ha') hχ).deltaII =
      (RestrictedRoots.product (D := D) hχ).deltaII *
        ∏ O ∈ (orbits D.ρ D.R).filter (fun O => IsSymmetric D.ρ O.out ∧
          D.b O.out = false ∧ D.s O.out = -1), rootSign D.ρ O.out (a' O.out / D.a O.out)

end Langlands.Endoscopy.TwistedTransferFactor
