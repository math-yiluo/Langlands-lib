import Langlands.Ngo.Hitchin.Delta

/-!
# `δ` vanishes where the cameral curve is smooth

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollaire 4.9.4 (printed p. 70), as used in
the proof of Lemme 5.6.4 (printed p. 101): at a point where the cameral curve is smooth, the
cameral curve is its own normalization and `δ` vanishes.
-/

noncomputable section

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Over an arbitrary base scheme `B`, let `X` be smooth over `B` and let `P` be étale over `X`
with deck sections `F`. At a geometric point `b` of the generically regular open over which the
fibre of the cameral curve is smooth, `cameralDelta` vanishes. -/
def CameralDeltaVanishesAtSmoothFibreStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) [Smooth X.hom]
    (A : Over B) (T C : Over X.left) (π : T ⟶ C)
    (rs : C.left.Opens) (Wₛ : GroupScheme X.left) (ρ : SchemeAction Wₛ T)
    (hπ : ρ.IsInvariant π) (a : Parameter X C A)
    (W : Type v) [Group W] (D : Type w) [Group D] (φ : D →* MulAut W)
    (P : Over X.left) [Etale P.hom] (F : DeckSections P Wₛ φ)
    (L : Type z) [AddCommGroup L] (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L))
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (b : Spec (CommRingCat.of Ω) ⟶ (regularBase X rs a).left),
    Smooth (pullback.snd
      ((cameralCover X π (regularParameter X rs a)).hom ≫ projection X (regularBase X rs a)) b) →
    cameralDelta X rs a ρ π hπ P F κ Ω b = 0

end Langlands.Ngo.Hitchin
