import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Group.GL.UnramifiedCharacter
import Langlands.LocalField.Canonical

/-! # Block valuations of the standard Levi subgroups of the p-adic classical groups

For a block shape `B` of `GL_n` and a homomorphism `v : Rˣ → ℤ`, the block valuation of an
element `m = (m_i)_i` of the block Levi `∏_i GL_{n_i}(R)` is the vector `(v(det m_i))_i`.
On the standard Levi subgroups of the matrix models of `Sp_{2n}`, `SO_{2n+1}`, quasi-split
`SO_{2m+2}` and quasi-split unitary groups over a p-adic field, with `v` the normalized order,
it is the map `H_M` of Harish-Chandra written in block coordinates: an unramified character
`|det m_1|^{s_1} ⋯ |det m_k|^{s_k}` of `M` is `m ↦ q^{-∑ s_i H(m)_i}`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w

namespace BlockValuation

variable {n : ℕ} (B : GeneralLinear.BlockShape n) {R : Type w} [CommRing R]

/-- The block valuation `m ↦ (v(det m_i))_i` on the block Levi `∏_i GL_{n_i}(R)`. -/
def levi (v : Rˣ →* Multiplicative ℤ) : B.Levi R →* Multiplicative (Fin B.length → ℤ) where
  toFun m := Multiplicative.ofAdd fun i => Multiplicative.toAdd (v (Matrix.GeneralLinearGroup.det (m i)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    simp

/-- The block valuation on the preimage of the embedded block Levi subgroup under a
homomorphism `f : G → GL_n(R)`: read `f(m)` as an element of `∏_i GL_{n_i}(R)` and apply
`levi B v`. -/
def ofComap {G : Type*} [Group G] (v : Rˣ →* Multiplicative ℤ)
    (f : G →* Langlands.GeneralLinear n R) :
    (B.leviSubgroup R).comap f →* Multiplicative (Fin B.length → ℤ) :=
  (levi B v).comp ((B.leviEquiv R).symm.toMonoidHom.comp (f.subgroupComap (B.leviSubgroup R)))

end BlockValuation

/-- The block valuation of the standard Levi subgroup of the cut `c` in `SplitBC.points b n F`
(`Sp_{2n}` or `SO_{2n+1}`): the normalized orders of the determinants of the diagonal blocks of
the label shape of `c`. -/
def splitBCBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    {n : ℕ} (c : EvenOrthogonal.Cuts n) :
    (SplitBC.standardParabolic (b := b) F c).M →*
      Multiplicative (Fin (shape (SplitBC.cutLabel b c)).length → ℤ) :=
  BlockValuation.ofComap (shape (SplitBC.cutLabel b c))
    (PadicField.canonicalTopologicalData F).ordUnits (SplitBC.points b n F.Carrier).subtype

/-- The block valuation of the standard Levi subgroup of the flag `s` in
`EvenOrthogonal.MatrixModel.points m d` (quasi-split `SO_{2m+2}`): the normalized orders of the
determinants of the diagonal blocks of `basis s⁻¹ g basis s` for the label shape of `s`. -/
def evenOrthogonalBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : EvenOrthogonal.StandardFlag m d) :
    (EvenOrthogonal.MatrixModel.standardParabolic F s).M →*
      Multiplicative (Fin (shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells s))).length → ℤ) :=
  BlockValuation.ofComap (shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells s)))
    (PadicField.canonicalTopologicalData F).ordUnits
    ((MulAut.conj (EvenOrthogonal.MatrixModel.basis s)⁻¹).toMonoidHom.comp
      (EvenOrthogonal.MatrixModel.points m d).subtype)

/-- The block valuation of the standard Levi subgroup of the cut `c` in
`QuasiSplitUnitary.points F E b n`: the normalized orders, for the quadratic extension `E`, of
the determinants of the diagonal blocks of the label shape of `c`. -/
def unitaryBlockValuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) :
    (QuasiSplitUnitary.standardParabolic F E b c).M →*
      Multiplicative (Fin (shape (SplitBC.cutLabel b c)).length → ℤ) :=
  BlockValuation.ofComap (shape (SplitBC.cutLabel b c))
    (PadicField.canonicalTopologicalData E).ordUnits (QuasiSplitUnitary.points F E b n).subtype

end Langlands.Endoscopy.GenericIntertwining
