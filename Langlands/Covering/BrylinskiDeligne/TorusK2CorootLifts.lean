import Langlands.Covering.BrylinskiDeligne.LatticeDatum
import Langlands.Covering.BrylinskiDeligne.TorusK2CoverCommutatorProof
import Langlands.Covering.BrylinskiDeligne.TorusCoverCentre
import Langlands.Covering.Dual.CorootScale
import Langlands.GroupScheme.Rational.PieceTorusCharacter

/-! # Coroot lifts in the bisector cover of split torus points

Let `p` be a split pinning of a group over a field `k`, with maximal torus `T`, and let `Q` be a
Weyl-invariant quadratic form on the cocharacter lattice `Y` of `T`. For a bisector `D` of `Q`,
`TorusK2Cover.groupExtension p.isSplitTorus D` is the central extension
`K₂(k) → E_D → T(k)` by symbolic Milnor `K₂` whose cocycle on evaluated cocharacters is
`(y(a), z(b)) ↦ {a, b} ^ D(y, z)`.

* `TorusK2Cover.symbol_polarization_coroot`: for a root `α` with coroot `α^∨`, the tensor symbol
  of the polarization `B_Q` at `(t, α^∨(a))` is `{α(t), a} ^ Q(α^∨)`. It follows from the identity
  `B_Q(y, α^∨) = Q(α^∨) ⟨α, y⟩`, a consequence of the invariance of `Q` under the reflection in
  `α`, and from `α(y(b)) = b ^ ⟨α, y⟩`.
* `TorusK2Cover.commutator_coroot_lift`: for lifts `x` of `t` and `z` of `α^∨(a)`,
  `x z x⁻¹ z⁻¹ = i({α(t), a} ^ Q(α^∨))` (Brylinski–Deligne, Corollary 3.14).
* `BisectorDatum.torusCorootLift`: for a bisector datum `(D, η)`, a simple coroot `α^∨` and a
  unit `a`, the element `({η(α^∨), a}, α^∨(a))` of `E_D` lying over `α^∨(a)`, with the product law
  `s(a) s(b) = s(ab) i({a, b} ^ Q(α^∨))` (Brylinski–Deligne (11.1.4)–(11.1.5)). It is a function
  of `a`, not of the point `α^∨(a)`. In Gan–Gao, Proposition 2.5, the same pair is the image in
  the cover of `T` of the section `s_α` at the point `α^∨_sc(a)` of the torus of the simply
  connected cover; this module does not construct `s_α`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.KTheory
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] TorusSymbol.coefficientAction

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p}

namespace TorusK2Cover

/-- For a root `α` with coroot `α^∨`, the tensor symbol of the polarization `B_Q` and the Milnor
symbol at the pair `(t, α^∨(a))` is `{α(t), a} ^ Q(α^∨)`, where `α(t)` is the root character
evaluated at the rational point `t`. -/
theorem symbol_polarization_coroot (i : p.rootIndex) (a : kˣ)
    (t : rationalPoints p.torus.toGrp) :
    TorusSymbol.symbol p.isSplitTorus (polarization Q.form) (MilnorK2.symbol k).toPairing t
        (TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a) =
      MilnorK2.symbol k (p.charEval (p.rootDatum.root i) t) a ^
        Q.form (p.rootDatum.coroot i) := by
  let symbol := (MilnorK2.symbol k).toPairing
  let z := TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a
  let left : rationalPoints p.torus.toGrp →* MilnorK2 k := MonoidHom.mk'
    (fun x => TorusSymbol.symbol p.isSplitTorus (polarization Q.form) symbol x z)
    (fun x y => TorusSymbol.symbol_mul_left p.isSplitTorus (polarization Q.form) symbol x y z)
  let right := (zpowGroupHom (α := MilnorK2 k) (Q.form (p.rootDatum.coroot i))).comp
    ((symbol.flip a).comp (p.charEval (p.rootDatum.root i)))
  have h : left = right := by
    apply MonoidHom.eq_of_eqOn_dense (TorusSymbol.closure_cocharacterPoint_eq_top p.isSplitTorus)
    rintro _ ⟨y, b, rfl⟩
    have hchar :
        p.charEval (p.rootDatum.root i) (TorusSymbol.cocharacterPoint y b) =
          b ^ p.rootDatum.root' i y := by
      change p.charEval (p.rootDatum.root i) (p.torusCocharacterPoint y b) =
        b ^ p.rootDatum.toLinearMap (p.rootDatum.root i) y
      rw [p.charEval_torusCocharacterPoint, p.isRootDatum.1]
    have hpolar : polarization Q.form y (p.rootDatum.coroot i) =
        Q.form (p.rootDatum.coroot i) * p.rootDatum.root' i y := by
      rw [polarization_comm]
      exact Dual.polarBilin_coroot p.rootDatum Q.form i
        ((isWeylInvariant_iff_coreflection p Q.form).mp Q.weyl_invariant i) y
    change TorusSymbol.symbol p.isSplitTorus (polarization Q.form) symbol
      (TorusSymbol.cocharacterPoint y b) z =
        symbol.flip a (p.charEval (p.rootDatum.root i) (TorusSymbol.cocharacterPoint y b)) ^
          Q.form (p.rootDatum.coroot i)
    rw [TorusSymbol.symbol_cocharacterPoint, hchar, map_zpow, ← zpow_mul, hpolar,
      mul_comm (Q.form (p.rootDatum.coroot i)) (p.rootDatum.root' i y)]
    rfl
  exact DFunLike.congr_fun h t

/-- For a bisector `D` of `Q`, a root `α`, a unit `a`, a lift `x` of a point `t` of the torus and a
lift `z` of `α^∨(a)` to the bisector cover, the commutator `x z x⁻¹ z⁻¹` is the image of
`{α(t), a} ^ Q(α^∨)` under the inclusion of `K₂(k)` (Brylinski–Deligne, Corollary 3.14). -/
theorem commutator_coroot_lift (D : Bisector Q.form) (i : p.rootIndex) (a : kˣ)
    (t : rationalPoints p.torus.toGrp) (x z : Extension p.isSplitTorus D)
    (hx : (groupExtension p.isSplitTorus D).rightHom x = t)
    (hz : (groupExtension p.isSplitTorus D).rightHom z =
      TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a) :
    x * z * x⁻¹ * z⁻¹ = (groupExtension p.isSplitTorus D).inl
      (MilnorK2.symbol k (p.charEval (p.rootDatum.root i) t) a ^
        Q.form (p.rootDatum.coroot i)) := by
  rw [← commutatorElement_def, torusK2CoverCommutator p.isSplitTorus D x z, hx, hz,
    symbol_polarization_coroot (Q := Q) i a]

end TorusK2Cover

namespace BisectorDatum

variable (δ : BisectorDatum p Q)

/-- For a unit `a`, the lift of the value `α^∨(a)` of a simple coroot to the bisector cover of the
bisector datum `(D, η)`: the element with coefficient `{η(α^∨), a}` and point `α^∨(a)`, that is
`i({η(α^∨), a}) s(α^∨(a))` for the distinguished section `s`. It depends on the parameter `a`,
which the point `α^∨(a)` need not determine. Gan–Gao, Proposition 2.5, gives this pair as the
image of the section `s_α` at the point `α^∨_sc(a)` of the torus of the simply connected cover. -/
def torusCorootLift (i : p.base.support) (a : kˣ) :
    TorusK2Cover.Extension p.isSplitTorus δ.bisector :=
  ⟨MilnorK2.symbol k (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))) a,
    TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a⟩

@[simp] theorem torusCorootLift_left (i : p.base.support) (a : kˣ) :
    (δ.torusCorootLift i a).left =
      MilnorK2.symbol k (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))) a :=
  rfl

@[simp] theorem torusCorootLift_right (i : p.base.support) (a : kˣ) :
    (δ.torusCorootLift i a).right = TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a :=
  rfl

/-- The projection law: the lift of `α^∨(a)` lies over `α^∨(a)`. -/
@[simp] theorem rightHom_torusCorootLift (i : p.base.support) (a : kˣ) :
    (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom (δ.torusCorootLift i a) =
      TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a :=
  rfl

/-- The lift of `α^∨(a)` is `i({η(α^∨), a}) s(α^∨(a))` for the distinguished section `s`. -/
theorem torusCorootLift_eq_inl_mul_sectionMap (i : p.base.support) (a : kˣ) :
    δ.torusCorootLift i a =
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl
          (MilnorK2.symbol k (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))) a) *
        TorusK2Cover.sectionMap p.isSplitTorus δ.bisector
          (TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a) :=
  (TorusK2Cover.inl_mul_sectionMap p.isSplitTorus δ.bisector (δ.torusCorootLift i a)).symm

/-- The lift at `a = 1` is the identity. -/
@[simp] theorem torusCorootLift_one (i : p.base.support) :
    δ.torusCorootLift i 1 = 1 := by
  apply Langlands.NormalizedTwoCocycle.Extension.ext
  · exact map_one ((MilnorK2.symbol k).toPairing
      (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))))
  · exact map_one (TorusSymbol.cocharacterPoint (p.rootDatum.coroot i))

/-- The product of the lifts of `α^∨(a)` and `α^∨(b)` is the lift of `α^∨(ab)` times the image of
`{a, b} ^ Q(α^∨)` under the inclusion of `K₂(k)` (Brylinski–Deligne (11.1.4)–(11.1.5)). -/
theorem torusCorootLift_mul (i : p.base.support) (a b : kˣ) :
    δ.torusCorootLift i a * δ.torusCorootLift i b =
      δ.torusCorootLift i (a * b) *
        (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl
          (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot i)) := by
  let etaValue := δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))
  let coroot := TorusSymbol.cocharacterPoint (p.rootDatum.coroot i)
  apply Langlands.NormalizedTwoCocycle.Extension.ext
  · have h := (TorusK2Cover.cocycle p.isSplitTorus δ.bisector).one_right (coroot (a * b))
    change MilnorK2.symbol k etaValue a * MilnorK2.symbol k etaValue b *
      TorusK2Cover.cocycle p.isSplitTorus δ.bisector (coroot a, coroot b) =
        MilnorK2.symbol k etaValue (a * b) * MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot i) *
          TorusK2Cover.cocycle p.isSplitTorus δ.bisector (coroot (a * b), 1)
    rw [h, mul_one, TorusK2Cover.cocycle_cocharacterPoint, δ.bisector.diagonal,
      ← (MilnorK2.symbol k).map_mul_right]
  · change coroot a * coroot b = coroot (a * b) * 1
    rw [map_mul, mul_one]

/-- The commutator of a lift `x` of a point `t` of the torus with the lift of `α^∨(a)` is the image
of `{α(t), a} ^ Q(α^∨)` under the inclusion of `K₂(k)`. -/
theorem commutator_torusCorootLift (i : p.base.support) (a : kˣ)
    (t : rationalPoints p.torus.toGrp) (x : TorusK2Cover.Extension p.isSplitTorus δ.bisector)
    (hx : (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom x = t) :
    x * δ.torusCorootLift i a * x⁻¹ * (δ.torusCorootLift i a)⁻¹ =
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl
        (MilnorK2.symbol k (p.charEval (p.rootDatum.root i) t) a ^
          Q.form (p.rootDatum.coroot i)) :=
  TorusK2Cover.commutator_coroot_lift δ.bisector i a t x (δ.torusCorootLift i a) hx
    (δ.rightHom_torusCorootLift i a)

end BisectorDatum

end Langlands.Covering.BrylinskiDeligne
