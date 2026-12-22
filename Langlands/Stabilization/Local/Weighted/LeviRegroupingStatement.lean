import Langlands.Stabilization.Local.Weighted.LeviRegrouping

/-! # Regrouping the proper terms of weighted germ expansions -/

open Filter Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.2.5(3)–(6) and II.2.6(3)–(4), given the identifications of the sums
on individual fibers. `e` in the last clause is the identity parameter. -/
def LeviRegroupingLaws : Prop :=
  ∀ (L : Type w) [Fintype L] (T : Type x) [Fintype T] (U : L → Type y)
    [∀ l, Fintype (U l)] (D : LeviProjection L T U) (m : ℕ),
    (∀ l u, D.leviElliptic l u → D.leviIndex l u ≠ 0) →
    ∀ (A B : Tests.{u,v}) (C : L → Tests.{u,v}) (F : Filter (Dist A))
      (J : ∀ l, Dist (C l) →ₗ[ℂ] Dist B)
      (h : ∀ l, U l → Dist A →ₗ[ℂ] Dist (C l)) (X : T → L → Dist A →ₗ[ℂ] Dist B),
      let Y := fun δ t l => X t l δ
      let P := properLeviTerms A B C J (fun l => D.lower m l (h l))
      (∀ᶠ δ in F, ∀ l u, D.leviElliptic l u → D.fiber (Y δ) l u = J l (h l u δ)) →
      (∀ᶠ δ in F, ∑ t, D.column m (Y δ) t = P δ) ∧
      ∀ (Z : Type z) [TopologicalSpace Z] (p : B.Index → Z) (O : Set Z)
        (I R g : Dist A →ₗ[ℂ] Dist B), WeightedExpansion A B F p O I R g →
        ((∀ᶠ δ in F, R δ = ∑ t, D.column m (Y δ) t) →
          WeightedExpansion A B F p O I P g) ∧
        ∀ e : T, D.ambientElliptic e → m = 1 → D.ambientIndex e = 1 →
          (∀ l, D.leviElliptic l (D.project l e)) → (R =ᶠ[F] P) →
          ∀ (S Q k : Dist A →ₗ[ℂ] Dist B), WeightedExpansion A B F p O S Q k →
            (∀ᶠ δ in F, Q δ = ∑ t ∈ Finset.univ.erase e, D.column m (Y δ) t) →
            WeightedExpansion A B F p O (I - S) (∑ l, X e l) (g - k)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LeviRegroupingLaws
