import Langlands.Stabilization.Local.Weighted.Expansions.StableRow

/-! # Combining the ordinary and smaller expansions in MW II.3.7 -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z t a

set_option maxHeartbeats 1200000 in
/-- Formal regrouping and control of the error term, for a fixed stable input
and test. The ordinary and smaller expansions, fibre transfers, proper stable
values and their evaluation rule are hypotheses. The ambient stable value is
only needed to replace the ordinary top term in the second conclusion. -/
def StableExpansionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)
    (δ : stableFibre p s) (f : B.Q)
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (W : Type w) [Group W] [TopologicalSpace W] (T : Type a) [Fintype T]
      (E : T → WeightedTransfer B W) (L : Type t) [Fintype L] (G : L)
      (R : L → StableRow.{u,v,w,x,y,z} p s F N I W) (π : ∀ l, T → Option (R l).U),
      let D := StableRow.projection E R π
      (∀ l i, D.leviElliptic l i → D.leviIndex l i ≠ 0) → (∀ i, π G i ≠ none) →
      (∀ l i, ((R l).E i).datum.IsElliptic →
        (R l).indices (some i) ⊆ (R l).indices none) →
      ∀ (γ : Torus F I → Dist A) (P : Dist A →ₗ[ℂ] Dist B)
        (Q : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target)
        (w : ∀ l, Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p (R l).r))
        (v : ∀ l, Module.Dual ℂ (stableFibre p s ⧸ stableAnn p s (R l).r))
        (τ : ∀ l J, rationalU F N (R l).S (R l).n J ⊗[ℂ]
          (stableFibre p s ⧸ stableAnn p s (R l).r))
        (X : T → L → Submodule ℤ (I → ℤ) → Germ (atOne F I) ℂ),
        let image := fun l J => stableCoefficient p s (R l).r (rationalU F N (R l).S (R l).n J)
          (τ l J)
        let lift := fun l J => image l J = (R l).sigma J δ
        let ordinary := fun l J => (R l).evaluate J (w l) ((R l).rho J δ)
        let top := fun l J => (R l).evaluate J (w l) ((R l).sigma J δ)
        let stable := fun l J => (R l).evaluate J (v l) (τ l J)
        let Y := fun i l => ∑ J ∈ (R l).indices (π l i), X i l J
        (∃ g, Equivalent S d (fun a => P (γ a) f) g ∧ germ F I g =
          ∑ l, ∑ J ∈ (R l).indices none, ordinary l J) →
        (∀ i, (E i).datum.IsElliptic → ∃ g, Equivalent S d
          (fun a => Q i (γ a) ((E i).transfer f)) g ∧
          germ F I g = ∑ l, if D.leviElliptic l (π l i) then Y i l else 0) →
        (∀ l i, ((R l).E i).datum.IsElliptic → ∀ J ∈ (R l).indices (some i),
          D.fiber (fun j k => X j k J) l (some i) =
            (R l).evaluate J (w l) ((R l).projected i J δ)) →
        (∀ l, l ≠ G → ∀ J ∈ (R l).indices none, lift l J ∧
          stable l J = (R l).evaluate J (w l) (image l J) - D.fiber (fun j k => X j k J) l none) →
        ∃ g, Equivalent S d (fun a => stableWeighted E P Q (γ a) f) g ∧
          germ F I g = (∑ J ∈ (R G).indices none, top G J) +
            ∑ l ∈ Finset.univ.erase G, ∑ J ∈ (R l).indices none, stable l J ∧
          ((∀ J ∈ (R G).indices none, lift G J) →
            v G = (w G).comp (stableInclusion p s (R G).r) →
            germ F I g = ∑ l, ∑ J ∈ (R l).indices none, stable l J)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableExpansionStatement
