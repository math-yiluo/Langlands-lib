import Langlands.RingTheory.HopfAlgebra.LocallyConstant
import Langlands.Covering.BrylinskiDeligne.WeissmanLGroupScheme

/-! # The absolute Galois group of a `p`-adic field as a group scheme

For a field `K`, the absolute Galois group `Γ_K = Field.absoluteGaloisGroup K` with its Krull
topology is totally disconnected (`absoluteGaloisGroup_totallyDisconnectedSpace`); for a `p`-adic
field `F` it is moreover compact (`absoluteGaloisGroup_compactSpace`). For `F : PadicField p` and
a field `k`, the locally constant functions `Γ_F → k` form the commutative Hopf `k`-algebra
`O(Γ_F)_k` of
`Langlands.RingTheory.HopfAlgebra.LocallyConstant` (comultiplication `f ↦ ((γ₁, γ₂) ↦ f(γ₁ γ₂))`,
counit `f ↦ f(1)`, antipode `f ↦ f ∘ inv`). Its relative spectrum `galoisGroupScheme F k` is
the absolute Galois group as an affine group scheme over `k` (Weissman, §3.1.2, where the base is
`ℤ`).
-/

noncomputable section

universe u v

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Covering.BrylinskiDeligne

/-- The absolute Galois group is totally disconnected. -/
instance absoluteGaloisGroup_totallyDisconnectedSpace (K : Type v) [Field K] :
    TotallyDisconnectedSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure K/K))

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (k : Type u) [Field k]

/-- The absolute Galois group of a `p`-adic field is compact: the field has characteristic zero,
hence is perfect, so its algebraic closure is a Galois extension. -/
instance absoluteGaloisGroup_compactSpace :
    CompactSpace (Field.absoluteGaloisGroup F.Carrier) := by
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  exact inferInstanceAs (CompactSpace Gal(AlgebraicClosure F.Carrier/F.Carrier))

/-- The coordinate Hopf algebra `O(Γ_F)_k` of locally constant functions `Γ_F → k`, as an
object of `CommHopfAlgCat`. -/
abbrev galoisCoordinateHopf : CommHopfAlgCat.{u} (CommRingCat.of k) :=
  CommHopfAlgCat.of (CommRingCat.of k) (LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)

/-- The absolute Galois group `Γ_F` as an affine group scheme over `k`: the relative spectrum of
`O(Γ_F)_k`. -/
def galoisGroupScheme : GroupScheme (Spec (CommRingCat.of k)) :=
  (hopfSpec (CommRingCat.of k)).obj (op (galoisCoordinateHopf F k))

end Langlands.Covering.BrylinskiDeligne
