import Langlands.Endoscopy.Cover.PinnedTitsProduct
import Langlands.Endoscopy.TransferFactor.DualTitsTwist
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots

/-! # Weyl twists and the product of aligned Tits representatives -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open GroupScheme TransferFactor Parameter Generic TransferFactor.DualTits

universe u v r w s

/-- The Weyl inclusion for compatible bases on a common torus, and the
relative twist and Tits product for two splittings aligned on that torus
and on the simple root maps of the smaller datum. -/
def LeviPinnedProductStatement : Prop :=
  ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {I : Type v} {J : Type r} [Fintype I] [Fintype J]
    (P : RootPairing I ℤ X Y) (R : RootPairing J ℤ X Y) [P.IsReduced] [R.IsReduced]
    (e : SameTorusRootDatumEmbedding R P) (a : P.Base) (b : R.Base),
    P.toLinearMap = R.toLinearMap → (∀ i ∈ a.support, e.index i ∈ b.support) →
    ∃ E : P.weylGroup →* R.weylGroup, Function.Injective E ∧
      (∀ u (x : X), E u • x = u • x) ∧
      (∀ u, (E u).val.toHom.coweightMap = u.val.toHom.coweightMap) ∧
      (∀ u i, R.weylGroupToPerm (E u) (e.index i) = e.index (P.weylGroupToPerm u i)) ∧
      (∀ i, b.IsPos (e.index i) ↔ a.IsPos i) ∧
      ∀ {W : Type w} [Group W] {Γ : Type s} [Group Γ] (q : W →* Γ)
        (ρ : Representation ℤ Γ Y) (δ : Γ →* RootPairing.Aut P) (ε : Γ →* RootPairing.Aut R),
        (∀ σ, (δ σ).toHom.weightMap = (ε σ).toHom.weightMap) →
        ∀ (L H : MatrixLGroup W) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
          (k : (Multiplicative Y →* ℂˣ) →* ComplexGL H.n)
          (x : I → Multiplicative ℂ →* ComplexGL L.n)
          (y : J → Multiplicative ℂ →* ComplexGL H.n) (sL : W → ComplexGL L.n)
          (sH : W → ComplexGL H.n) (U : TwistData L.group P a ρ δ q j x sL)
          (V : TwistData H.group R b ρ ε q k y sH) (h : L.dual →* H.dual),
          (∀ t, (h ⟨j t, U.splitting.torus_mem t⟩).val = k t) →
          (∀ i (hi : i ∈ a.support) z,
            (h ⟨x i z, (U.splitting.root_hom i hi).1 z⟩).val = y (e.index i) z) →
          (∀ u, (h ⟨tits U.lifts u, tits_mem U.splitting.root_hom U.lifts u⟩).val =
            tits V.lifts (E u)) ∧
          ∀ w, let v := (E (U.omega w))⁻¹ * V.omega w
               V.omega w = E (U.omega w) * v ∧
               (∀ i, R.weylGroupToPerm v ((V.aut w).indexEquiv (e.index i)) =
                 e.index ((U.aut w).indexEquiv i)) ∧
               (∀ i, b.IsPos (R.weylGroupToPerm v⁻¹ (e.index i)) ↔ a.IsPos i) ∧
               (∀ u, titsSign b (E u) v = 1) ∧
               (h ⟨U.lift w, U.lift_mem w⟩).val * tits V.lifts v = V.lift w

end Langlands.Endoscopy.Cover
