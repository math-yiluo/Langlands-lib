import Langlands.Endoscopy.Cover.Levi.PinnedProduct
import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # Twisting the ambient Weil action by the relative Tits representative -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open GroupScheme LocalDuality TransferFactor Parameter Generic TransferFactor.DualTits

universe u v r w

/-- Compatible pinned splittings give a relative Weyl twist. Its Tits representative
    times the ambient section acts as the pinned section of the smaller dual. -/
def LeviTwistedActionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} {J : Type r}
    [Fintype I] [Fintype J] (P : SplitPairing F K S I) (R : SplitPairing F K S J)
    [P.IsReduced] [R.IsReduced] (e : SameTorusRootDatumEmbedding R P) (a : P.Base) (b : R.Base),
    P.toLinearMap = R.toLinearMap → (∀ i ∈ a.support, e.index i ∈ b.support) →
    ∀ {W : Type w} [Group W] (q : W →* (K ≃ₐ[F] K))
      (δ : (K ≃ₐ[F] K) →* RootPairing.Aut P) (ε : (K ≃ₐ[F] K) →* RootPairing.Aut R),
    (∀ σ, (δ σ).toHom.weightMap = (ε σ).toHom.weightMap) →
    ∀ (L H : MatrixLGroup W) (M : PinnedDualGroup P a L) (G : PinnedDualGroup R b H)
      (s : W → ComplexGL L.n) (t : W → ComplexGL H.n)
      (U : TwistData L.group P a (torusAction F K S) δ q M.torusEmbedding M.rootEmbedding s)
      (V : TwistData H.group R b (torusAction F K S) ε q G.torusEmbedding G.rootEmbedding t)
      (h : L.dual →* H.dual),
      (∀ z, ∃ hz : M.torusEmbedding z ∈ L.dual, (h ⟨_, hz⟩).val = G.torusEmbedding z) →
      (∀ i ∈ a.support, ∀ z, ∃ hz : M.rootEmbedding i z ∈ L.dual,
        (h ⟨_, hz⟩).val = G.rootEmbedding (e.index i) z) →
      ∃ E : P.weylGroup →* R.weylGroup, Function.Injective E ∧
        (∀ u (x : splitCharacters F K S), E u • x = u • x) ∧
        (∀ u, (E u).val.toHom.coweightMap = u.val.toHom.coweightMap) ∧
        ∀ w, let v := (E (U.omega w))⁻¹ * V.omega w
             let n := tits V.lifts v
             V.omega w = E (U.omega w) * v ∧
             (h ⟨U.lift w, U.lift_mem w⟩).val * n = V.lift w ∧
             (n * t w, w) ∈ H.group ∧
             ∀ d d' : L.dual, s w * d.val = d'.val * s w →
               (n * t w) * (h d).val = (h d').val * (n * t w)

end Langlands.Endoscopy.Cover
