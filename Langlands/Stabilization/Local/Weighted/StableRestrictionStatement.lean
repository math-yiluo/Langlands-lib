import Langlands.Stabilization.Local.Weighted.StableRestriction

/-! # Projection of the stable logarithmic coefficient -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Weighted

open Expansions

/-- The central fibre count and the comparison at the identity parameter of
MW III.1.2(i), including the transfer of stable representability. -/
def StableRestrictionLaws : Prop :=
  (∀ {ι κ H : Type} [CommGroup H] (a : Finset ι) (b : Finset κ) (π : ι → κ)
    (Z ZJ : Subgroup H), ClassFibres a b π Z ZJ →
    ∀ j ∈ b, (a.filter (fun i => π i = j)).card = Z.relIndex ZJ) ∧
  ∀ {A : Tests.{0,0}} (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
    (W : Type) [Group W] [TopologicalSpace W]
    (R T : StableRow.{0,0,0,0,0,0} p s F N I W) (J : Submodule ℤ (I → ℤ))
    (D : StableRestriction R T J),
    (∀ i ∈ R.active J, D.project i ∈ T.active J ∧
      endoscopicFactor (R.elliptic i) 1 (R.index i) * D.factor i =
        D.factor none * endoscopicFactor (T.elliptic (D.project i)) 1 (T.index (D.project i))) ∧
    ∀ v : stableFibre p s, D.map (T.rho J v) = R.rho J v ∧
      (D.Smaller v → R.sigma J v = D.factor none • D.map (T.sigma J v) ∧
        (T.sigma J v ∈ LinearMap.range (stableCoefficient p s T.r (rationalU F N T.S T.n J)) →
          R.sigma J v ∈ LinearMap.range (stableCoefficient p s R.r (rationalU F N R.S R.n J))))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableRestrictionLaws
