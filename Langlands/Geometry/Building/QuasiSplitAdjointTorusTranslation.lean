import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.FieldTheory.HenselianSeparableIntegerAddValuation

/-! # Translations of a quasi-split apartment by the adjoint torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (hH : HenselianLocalRing v.valuationSubring)

namespace IntegerValuationBuildingData

variable (B : IntegerValuationBuildingData v G)
  {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)

/-- The adjoint-torus translation condition of KP Proposition 6.1.22 on a real cocharacter `w`
of `B.S`: the class of `w` in `V(S_ad)`, the quotient of `V B.S` by the common kernel of the
relative roots, lies in the image `ω(T_ad(k))` of the rational points of the adjoint torus.
The character lattice of `T_ad` is the root lattice, with basis the simple roots `Δ` of `P`,
so a point of `T_ad(K)` is a family `c : Δ → Kˣ` and a rational point is a family with
`c (σ a) = σ (c a)` for the Galois action of `P` on `Δ`. By the corrected definition of the
torus valuation map, `a(ω(t)) = ω(a(t))`. The condition asks for such a family with
`a(w) = ω(c a)` for every simple root `a`, where `a(w)` is the value on `w` of the relative
root that `a` restricts to and `ω` is the prolongation of the valuation of `k` to `K`. -/
def IsAdjointTorusTranslation (w : V B.S) : Prop :=
  ∃ c : P.pinning.base.support → Kˣ,
    (∀ (σ : K ≃ₐ[k] K) (a : P.pinning.base.support),
      ((c (P.action σ a) : Kˣ) : K) = σ (c a : K)) ∧
    ∀ (a : P.pinning.base.support) (χ : characterLattice B.S),
      (CommGroupScheme.baseChange b).map s ≫
          characterLattice.congr P.torusIso (P.pinning.rootDatum.root a) =
        characterLattice.baseChange b B.S χ →
      (((eval B.S χ w : ℝ)) : WithTop ℝ) = henselianSeparableAddValuation v hH K (c a : K)

end IntegerValuationBuildingData

end Langlands.Geometry.Building
