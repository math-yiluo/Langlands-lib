import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.Ngo.KostantSection

/-! # Galois stability of the Kostant slice of a Galois-compatible pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The base change of an affine group scheme along a field extension is affine. -/
local instance instIsAffineHomBaseChange_galoisKostantSlice (k K : Type u) [Field k] [Field K]
    [Algebra k K] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- For a Galois-compatible pinning `D` of `G_K` in good characteristic, every
`σ ∈ Aut(K/k)`, acting on `Lie(G_K)(K)` through the `k`-structure of `G`, maps the Kostant
slice `f + z(e)` of the pinning into itself. -/
def GaloisKostantSliceStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (D : GaloisCompatiblePinningData k K G),
    Ngo.GoodCharacteristic K D.pinning.base →
    ∀ (σ : K ≃ₐ[k] K)
      (Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)),
      Ngo.InKostantSlice D.pinning Y →
        Ngo.InKostantSlice D.pinning (Lie.baseChangeGaloisEquiv k K G σ Y)

end Langlands.GroupScheme
