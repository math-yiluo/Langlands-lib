import Langlands.Covering.BrylinskiDeligne.TorusK2CoverStatement
import Langlands.KTheory.MilnorK2Laws

/-! # The commutator of the K₂ cover of a split torus

This file proves `TorusK2Cover.TorusK2CoverCommutatorStatement`: in the cover of the points
`T(F)` of a split torus by symbolic Milnor `K₂(F)` attached to a bisector `D` of `Q`, the
commutator of two elements is the tensor symbol of their images for the polarization `B_Q`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj commutatorElement TensorProduct

universe u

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

/-- The quotient of the tensor symbol of `D` by its transpose is the tensor symbol of the
polarization `B_Q`: on evaluated cocharacters, `{a, b}^{D(y,z)} / {b, a}^{D(z,y)}` equals
`{a, b}^{D(y,z) + D(z,y)}` because the Milnor symbol is skew. -/
private theorem commutatorPairing (hT : IsSplitTorus T.toGrp) (D : Bisector Q) :
    symbolPairing hT D.form / (symbolPairing hT D.form).flip =
      symbolPairing hT (polarization Q) := by
  apply pairing_ext hT
  intro y z a b
  simp only [MonoidHom.div_apply, MonoidHom.flip_apply, symbolPairing_apply,
    TorusSymbol.symbol_cocharacterPoint, SteinbergSymbol.toPairing_apply]
  rw [(MilnorK2.symbol F).swap a b, inv_zpow, div_inv_eq_mul, ← zpow_add, D.polarization_eq]
  rfl

/-- The commutator of two elements of the cover is the tensor symbol of their images for the
polarization `B_Q` (Brylinski–Deligne, Proposition 3.13 and Corollary 3.14, printed p. 33). -/
theorem torusK2CoverCommutator : TorusK2CoverCommutatorStatement.{u} := by
  intro F _ T Q hT D x y
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun (commutatorPairing hT D) x.right) y.right
  exact (Extension.commutator_eq_inl_div (cocycle hT D) (fun _ _ => rfl) x y).trans
    (congrArg (groupExtension hT D).inl h)

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
