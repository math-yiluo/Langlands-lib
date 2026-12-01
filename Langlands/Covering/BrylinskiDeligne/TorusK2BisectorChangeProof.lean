import Langlands.Covering.BrylinskiDeligne.TorusK2CoverStatement
import Langlands.GroupTheory.CocycleMap
import Langlands.KTheory.MilnorK2Laws

/-! # Change of bisector for the K₂ cover of a split torus

This file proves `TorusK2Cover.TorusK2BisectorChangeStatement`: for two bisectors `D`, `D'`
of the same quadratic form and an ordered basis of the cocharacter lattice, the coboundary
`b(x) b(y) b(xy)⁻¹` of the one-cochain `b = TorusK2Cover.bisectorCochain` on `T(F)` is the
ratio `c_D(x, y) c_{D'}(x, y)⁻¹` of the two cocycles (`TorusK2Cover.bisectorCochain_compatible`),
and `b` gives the isomorphism `TorusK2Cover.bisectorChangeEquiv`, `(k, x) ↦ (k · b(x), x)`,
from the cover for `D` to the cover for `D'`; it lies over the identity of `T(F)` and
restricts to the identity of `K₂(F)`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u v

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open KTheory Langlands.NormalizedTwoCocycle

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {Q : QuadraticForm ℤ (cocharacterLattice T)}

local notation "Points" => rationalPoints T.toGrp
local notation "Y" => cocharacterLattice T

/-- The tensor symbol of a bilinear form and the Milnor symbol, as a pairing of
homomorphisms `T(F) →* T(F) →* K₂(F)`. -/
private def symbolPairing (hT : IsSplitTorus T.toGrp) (B : LinearMap.BilinForm ℤ Y) :
    Points →* Points →* MilnorK2 F :=
  let h := (MilnorK2.symbol F).toPairing
  MonoidHom.mk'
    (fun x => MonoidHom.mk' (TorusSymbol.symbol hT B h x) (TorusSymbol.symbol_mul_right hT B h x))
    fun x y => MonoidHom.ext (TorusSymbol.symbol_mul_left hT B h x y)

@[simp] private theorem symbolPairing_apply (hT : IsSplitTorus T.toGrp)
    (B : LinearMap.BilinForm ℤ Y) (x y : Points) :
    symbolPairing hT B x y = TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing x y :=
  rfl

/-- A homomorphism on `T(F)` is determined by its values on evaluated cocharacters, because
cocharacter evaluation `Fˣ ⊗ Y ≃ T(F)` is an isomorphism. -/
private theorem pointHom_ext (hT : IsSplitTorus T.toGrp) {f g : Points →* MilnorK2 F}
    (h : ∀ y a, f (TorusSymbol.cocharacterPoint y a) = g (TorusSymbol.cocharacterPoint y a)) :
    f = g := by
  apply MonoidHom.ext
  intro x
  let φ := TorusSymbol.unitsTensorPointEquiv hT
  have ht : ∀ t, f (φ t).toMul = g (φ t).toMul := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
        change f ((TorusSymbol.unitsTensorPointEquiv hT) (Additive.ofMul a.toMul ⊗ₜ y)).toMul =
          g ((TorusSymbol.unitsTensorPointEquiv hT) (Additive.ofMul a.toMul ⊗ₜ y)).toMul
        simpa only [TorusSymbol.unitsTensorPointEquiv_tmul, toMul_ofMul] using h y a.toMul
    | add t s ht hs => simp only [map_add, toMul_add, map_mul, ht, hs]
  simpa only [LinearEquiv.apply_symm_apply, toMul_ofMul] using
    ht (φ.symm (Additive.ofMul x))

/-- A pairing on `T(F)` is determined by its values on pairs of evaluated cocharacters. -/
private theorem pairing_ext (hT : IsSplitTorus T.toGrp) {f g : Points →* Points →* MilnorK2 F}
    (h : ∀ y z a b, f (TorusSymbol.cocharacterPoint y a) (TorusSymbol.cocharacterPoint z b) =
      g (TorusSymbol.cocharacterPoint y a) (TorusSymbol.cocharacterPoint z b)) :
    f = g := by
  apply MonoidHom.ext
  intro x
  apply pointHom_ext hT
  intro z b
  have hh : f.flip (TorusSymbol.cocharacterPoint z b) =
      g.flip (TorusSymbol.cocharacterPoint z b) := by
    apply pointHom_ext hT
    intro y a
    exact h y z a b
  exact DFunLike.congr_fun hh x

variable {I : Type v} [Fintype I] [LinearOrder I]

/-- With `U = bisectorDifferenceUpper e D D'` and `s` its tensor symbol,
`c_{D'}(x, y) = c_D(x, y) s(x, y) s(y, x)`: on evaluated cocharacters this is
`D' - D = U - Uᵗ` together with the skew-symmetry of the Milnor symbol. -/
private theorem changePairing (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) :
    let s := symbolPairing hT (bisectorDifferenceUpper e D D')
    symbolPairing hT D'.form = symbolPairing hT D.form * s * s.flip := by
  dsimp only
  apply pairing_ext hT
  intro y z a b
  simp only [MonoidHom.mul_apply, MonoidHom.flip_apply, symbolPairing_apply,
    TorusSymbol.symbol_cocharacterPoint, SteinbergSymbol.toPairing_apply]
  rw [(MilnorK2.symbol F).swap a b, inv_zpow, ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  have h := congrArg (fun B : LinearMap.BilinForm ℤ Y => B y z)
    (bisectorDifferenceUpper_sub_flip e D D')
  change bisectorDifferenceUpper e D D' y z - bisectorDifferenceUpper e D D' z y =
    D'.form y z - D.form y z at h
  omega

/-- The cochain `b = bisectorCochain hT e D D'` relates the two cocycles:
`c_D(x, y) b(xy) = b(x) b(y) c_{D'}(x, y)`. -/
theorem bisectorCochain_compatible (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) (x y : Points) :
    cocycle hT D (x, y) * bisectorCochain hT e D D' (x * y) =
      bisectorCochain hT e D D' x * bisectorCochain hT e D D' y * cocycle hT D' (x, y) := by
  let s := symbolPairing hT (bisectorDifferenceUpper e D D')
  have h := DFunLike.congr_fun (DFunLike.congr_fun (changePairing hT e D D') x) y
  change cocycle hT D' (x, y) = cocycle hT D (x, y) * s x y * s y x at h
  change cocycle hT D (x, y) * s (x * y) (x * y) = s x x * s y y * cocycle hT D' (x, y)
  simp only [h, map_mul, MonoidHom.mul_apply]
  ac_rfl

private def bisectorChangeMapData (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) :
    MapData (cocycle hT D) (cocycle hT D')
      (MulEquiv.refl (MilnorK2 F)).toMonoidHom (MulEquiv.refl Points).toMonoidHom where
  cochain := bisectorCochain hT e D D'
  equivariant _ _ := rfl
  compatible := bisectorCochain_compatible hT e D D'

/-- The isomorphism of covers attached to the cochain `bisectorCochain hT e D D'`: it sends
`(k, x)` to `(k · b(x), x)`. -/
def bisectorChangeEquiv (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ Y)
    (D D' : Bisector Q) : Extension hT D ≃* Extension hT D' :=
  MapData.equivOfEquivs (MulEquiv.refl _) (MulEquiv.refl _) (bisectorChangeMapData hT e D D')

/-- The change of bisector: the cochain identity and an isomorphism of the two covers over the
identities of `K₂(F)` and `T(F)`. -/
theorem torusK2BisectorChange : TorusK2BisectorChangeStatement.{u, v} := by
  intro F _ T I _ _ Q hT e D D'
  refine ⟨bisectorCochain_compatible hT e D D', bisectorChangeEquiv hT e D D',
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro a
  exact (bisectorChangeMapData hT e D D').toMonoidHom_inl a

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
