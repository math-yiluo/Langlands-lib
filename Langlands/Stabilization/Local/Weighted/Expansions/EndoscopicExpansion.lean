import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLevi

/-! # Endoscopic expansion from smaller stable expansions -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

set_option maxHeartbeats 1200000 in
/-- The two reductions of II.3.9. In the identity case use the ordinary
expansion. Otherwise use the smaller stable expansions on the endoscopic
split component, the vanishing condition of II.1.15 at each intermediate
Levi and control of the root domains along the isogeny. -/
def EndoscopicExpansionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (f : B.Q)
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (W : Type w) [Group W] [TopologicalSpace W] (H : Type b) [Fintype H],
    (∀ (s : A.Index → A.Index →₀ ℂ) (δ : stableFibre p s)
      (R : H → StableRow.{u,v,w,x,y,z} p s F N I W)
      (γ : Torus F I → Dist A) (P : Dist A →ₗ[ℂ] Dist B)
      (w : ∀ l, Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p (R l).r)),
      (∃ g, Equivalent S d (fun a => P (γ a) f) g ∧ germ F I g =
        ∑ l, ∑ J ∈ classes (R l).S (R l).n, pairGerm (w l) ((R l).rho J δ)) →
      ∃ g, Equivalent S d (fun a => P (γ a) f) g ∧ germ F I g =
        ∑ l, ∑ J ∈ classes (R l).S (R l).n, pairGerm (w l) (rhoIdentityJ (R l) J δ)) ∧
    (∀ (K : Type) [Fintype K] (L : WeightedTransfer A W) (X : CoefficientTransfer p L F I K)
      (δ : stableFibre X.p' X.s) (γ : Torus F K → Dist L.target)
      (T : Type a) [Fintype T] (E : T → WeightedTransfer B W)
      (Q : ∀ t, Dist L.target →ₗ[ℂ] Dist (E t).target)
      (D : H → EndoscopicLevi.{u,v,w,x,y,a} X N E)
      (S' : T → Finset (K → ℤ)) (d' : Torus F K → ℝ),
      (∀ l, (D l).Factors) → IsRadius d' →
      (∀ t, (E t).datum.IsElliptic → Controls S (S' t) (torusMap X.M) d d') →
      (∀ t, (E t).datum.IsElliptic → ∃ g, Equivalent (S' t) d'
        (fun a' => Q t (γ a') ((E t).transfer f)) g ∧
        germ F K g = ∑ l, (D l).stableSum t δ f) →
      ∃ g, Equivalent S d
        (fun a => endoscopicWeighted E (matrixCenterIndex L.datum) Q (γ (torusMap X.M a)) f) g ∧
        germ F I g = ∑ l, ∑ J ∈ classes (D l).R.S (D l).R.n,
          pairGerm ((D l).w f) (rhoEndoscopicJ (D l).R J δ))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicExpansionStatement
