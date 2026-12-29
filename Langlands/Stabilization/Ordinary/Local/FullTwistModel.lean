import Langlands.Stabilization.Ordinary.Local.FullTwistProduct
import Langlands.Stabilization.Ordinary.Local.MaximalTorusModel

/-! # Compatible splitting places for the torus and the inner twist obstruction -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup Langlands.Endoscopy.LocalDuality
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The first `n` places are distinct from the last. On them the characters
prescribed by `a` in the common coordinates have product one. -/
def CancelsOnCopies {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {A : GroupScheme (Spec (CommRingCat.of k))} {h : IsConnectedReductive A}
    (a : ReductiveClasses k Ω A h)
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {n : ℕ} (Q : Fin (n + 1) → FullCompletion K L)
    (ρ : Representation ℤ (L ≃ₐ[K] L) (fundamentalGroup k A Ω h)) : Prop :=
  let τ := fundamentalGroupGalois k A Ω h
  let R (i : Fin n) := (Q i.castSucc).localRep ρ
  Set.ncard (Set.range (fun i : Fin n => (Q i.castSucc).v)) = n ∧
  (Q (Fin.last n)).v ∉ Set.range (fun i : Fin n => (Q i.castSucc).v) ∧
  ∃ (e : Components ρ ≃* Components τ)
    (r : ∀ i : Fin n, Components ρ ≃* Components (R i)),
    IsComponentComparison ρ τ e ∧ (∀ i, IsComponentComparison ρ (R i) (r i)) ∧
    ∃! ψ : ∀ i : Fin n, Components (R i) →* ℂˣ,
      (∀ (i : Fin n) (κ : fixedDual τ),
        ψ i (r i (e.symm (component τ κ))) = torsionRestriction τ κ a) ∧
      ∀ c : Components ρ, ∏ i : Fin n, ψ i (r i c) = 1

/-- The same enlargement realizes the prescribed maximal torus of the
global group and cancels the obstruction of the local class. The latter
group can be the adjoint group of the ambient quasisplit form. -/
def FullTwistModelStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    let k := P.v.adicCompletion F
    let W := P.w.1.adicCompletion E
    letI : IsGalois k W := isGalois_adicCompletion P.v P.w.1
    letI : ValuativeRel k := (topologicalData P.v).valuativeRel
    letI : IsNonarchimedeanLocalField k := (topologicalData P.v).localField
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of k)))
      (j : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F k)).obj G),
      IsMaximalTorus (T := T) j →
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k W)).obj T.toGrp) →
      ∀ (A : GroupScheme (Spec (CommRingCat.of k))) (hA : IsQuasiSplit A)
        (D : CommGroupScheme (Spec (CommRingCat.of k))) (iD : D.toGrp ⟶ A),
        IsMaximalTorus (T := D) iD →
        IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k W)).obj D).toGrp →
        ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [Algebra W Ω] [IsScalarTower k W Ω]
          [IsSepClosure k Ω] (x : SchemeH1 k Ω A),
          let h := hA.isConnectedReductive
          ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
            (a : ReductiveClasses k Ω A h) (n : ℕ),
            IsMaximalTorus (T := S) i ∧ HasReductiveInvariant k Ω A h x a ∧
            3 ≤ n ∧ orderOf a ∣ n ∧
            ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
              (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
              (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L)
              (_ : IsGalois K L) (b : (L ≃ₐ[K] L) ≃* (E ≃ₐ[F] E))
              (Q : Fin (n + 1) → FullCompletion K L),
              IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
              Module.finrank K L = Module.finrank F E ∧
              (∀ g y, algebraMap E L (b g y) = g (algebraMap E L y)) ∧
              IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)
                ((GroupScheme.baseChange (algebraBaseMap F K)).map i) ∧
              IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp ∧
              Function.Injective (fun i => (Q i).v) ∧ (∀ i, P.IsCopy (Q i)) ∧
              (∀ t, TorusConjugateAt P.v (Q t).v i j) ∧
              (∀ i j, ∃ f : (Q i).w.1.adicCompletion L ≃+* (Q j).w.1.adicCompletion L,
                (Q i).Compatible (Q j) f ∧
                ∀ y : E, f (algebraMap L ((Q i).w.1.adicCompletion L) (algebraMap E L y)) =
                  algebraMap L ((Q j).w.1.adicCompletion L) (algebraMap E L y)) ∧
              let q := b.trans (uniquePlaceCompletionAutEquiv P.w P.unique)
              ∃ ρ : Representation ℤ (L ≃ₐ[K] L) (fundamentalGroup k A Ω h),
                fundamentalGroupGalois k A Ω h =
                  ρ.comp (q.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom W)) ∧
                CancelsOnCopies a Q ρ

end Langlands.Stabilization.Ordinary.Local
