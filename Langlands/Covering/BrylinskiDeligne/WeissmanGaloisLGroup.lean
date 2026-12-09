import Langlands.Covering.BrylinskiDeligne.GaloisGroupScheme
import Langlands.Covering.BrylinskiDeligne.GaloisPowerClass

/-! # Weissman's L-group over the absolute Galois group

Let `F` be a `p`-adic field with absolute Galois group `Γ_F`, `k` a field, and let `O(G^∨)` be
the coordinate Hopf algebra of the dual group of the degree-`n` cover, graded by the characters
`Y_{Q,n}/Y^sc_{Q,n}` of its centre. The twisting datum `weissmanTwistDatum` (Weissman's twists
in central form, built from the character `χ` of `μ_n(F)`) lives on the finite group
`E = Fˣ/Fˣⁿ`; it is pulled back to `Γ_F` along `galoisPowerClass F n : Γ_F →* E`.
The central double twist of `O(G^∨)` over `Γ_F` with these twisting functions
(`Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist`) is the commutative Hopf `k`-algebra
`WeissmanGaloisLGroupCoordinates`, the counterpart over `k` of Weissman's
`O(Γ_F) ⊗_{τ,χ} O(G^∨)` (Theorem 3.16, whose `χ` is the algebra twist, not the character).
Its relative spectrum is the group scheme `weissmanGaloisLGroup` over `k`.

* `weissmanGaloisLGroupTensorEquiv`: the `k`-linear isomorphism from `O(Γ_F)_k ⊗[k] O(G^∨)`,
  `f ⊗ x ↦ (γ ↦ f(γ) x)`, with the product, comultiplication, counit and antipode of pure
  tensors `f ⊗ x`, `x` of a single weight.
* `dualGroupToWeissmanGaloisLGroup : G^∨ ⟶ ᴸG` (from evaluation at the identity, Weissman's
  `f ⊗ a ↦ ε(f) a`) and `weissmanGaloisLGroupToGalois : ᴸG ⟶ Γ_F` (from `f ↦ f ⊗ 1`), whose
  composite is the trivial homomorphism.
* `weissmanGaloisLGroupToWeissmanLGroup : ᴸG ⟶ ᴸG_E` to the finite-quotient model
  `weissmanLGroupScheme` (from pull-back of functions along `galoisPowerClass F n`), compatible
  with the two maps from `G^∨`.
-/

noncomputable section

universe u v

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.RingTheory Langlands.RingTheory.GroupAlgebraComodule
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Covering.BrylinskiDeligne

section Trivial

open Limits MonoidalCategory CartesianMonoidalCategory

/-- In the category of group objects of a cartesian monoidal category, a composite of
homomorphisms through a group object whose underlying object is terminal is the trivial
homomorphism. -/
theorem grp_comp_eq_zero_of_isTerminal {C : Type v} [Category C] [CartesianMonoidalCategory C]
    {G T H : Grp C} (hT : IsTerminal T.X) (a : G ⟶ T) (b : T ⟶ H) : a ≫ b = 0 := by
  refine Grp.hom_ext _ _ ?_
  rw [Grp.comp_hom_hom, Grp.zero_hom, Mon.zero_hom,
    hT.hom_ext a.hom.hom (toUnit G.X ≫ η[T.X]), Category.assoc, IsMonHom.one_hom]

/-- The relative spectrum of the Hopf algebra `R` over itself is terminal over `Spec R`. -/
def hopfSpecSelfIsTerminal (R : CommRingCat.{u}) :
    IsTerminal ((hopfSpec R).obj (op (CommHopfAlgCat.of R R))).X :=
  IsTerminal.ofIso Over.mkIdTerminal (Over.isoMk (Iso.refl _) (by
    change 𝟙 (Spec R) ≫ Spec.map (𝟙 R) = 𝟙 (Spec R)
    rw [Spec.map_id, Category.id_comp]))

end Trivial

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F.Carrier).Nonempty) (k : Type u) [Field k]
  (χ : rootsOfUnity n F.Carrier →* kˣ) (D : Bisector Q.form) (hfair : D.IsFair P)

private local instance : IsAffine (dualGroup Q n k).X.left :=
  isAffine_of_isAffineHom (dualGroup Q n k).X.hom

attribute [local instance] SplitPinning.isReduced finiteCocharacterLattice unitsModPowFintype
  unitsModPowDecidableEq

/-- The coordinate algebra of Weissman's L-group over `Γ_F`: the central double twist of
`O(G^∨)` over `Γ_F` by Weissman's twisting datum pulled back along `galoisPowerClass F n`, a
commutative `k`-algebra on the locally constant functions `Γ_F → O(G^∨)`. -/
abbrev WeissmanGaloisLGroupCoordinates : Type u :=
  ProfiniteDoubleTwist (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair)
    (galoisPowerClass F n) (isOpen_ker_galoisPowerClass F n)

/-- The commutative Hopf algebra structure on the coordinate algebra of Weissman's L-group over
`Γ_F`. -/
instance weissmanGaloisLGroupCoordinatesHopfAlgebra :
    HopfAlgebra k (WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair) :=
  ProfiniteDoubleTwist.hopfAlgebra _ _ _ _ (isCentral_dualCentreCoordinateMap Q n k)

/-- The coordinate Hopf algebra of Weissman's L-group over `Γ_F`, as an object of
`CommHopfAlgCat`. -/
abbrev weissmanGaloisLGroupCoordinateHopf : CommHopfAlgCat.{u} (CommRingCat.of k) :=
  CommHopfAlgCat.of (CommRingCat.of k) (WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair)

/-- Weissman's L-group of the metaplectic group over the absolute Galois group `Γ_F`, a group
scheme over `k`: the relative spectrum of the double-twisted coordinate Hopf algebra. -/
def weissmanGaloisLGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  (hopfSpec (CommRingCat.of k)).obj (op (weissmanGaloisLGroupCoordinateHopf F Q n hζ k χ D hfair))

/-! ### The structure maps on pure tensors -/

/-- The `k`-linear isomorphism `O(Γ_F)_k ⊗[k] O(G^∨) ≃ O(ᴸG)`, `f ⊗ x ↦ (γ ↦ f(γ) x)`. -/
def weissmanGaloisLGroupTensorEquiv :
    LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k ⊗[k]
        AffineCoordinates.hopfAlgebra (dualGroup Q n k) ≃ₗ[k]
      WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair :=
  ProfiniteDoubleTwist.tensorEquiv _ _ _ _

theorem weissmanGaloisLGroupTensorEquiv_tmul
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    (x : AffineCoordinates.hopfAlgebra (dualGroup Q n k)) (g : Field.absoluteGaloisGroup F.Carrier) :
    weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x) g = f g • x :=
  ProfiniteDoubleTwist.tensorEquiv_tmul _ _ _ _ f x g

/-- The algebra twist `γ ↦ h(γ, γ)^{C(m, m')}` as a locally constant function on `Γ_F`, with
`h(γ₁, γ₂) = χ(Hilb(galoisPowerClass γ₁, galoisPowerClass γ₂))`: the central form of
Weissman's algebra twist of Construction 3.11. -/
def weissmanGaloisAlgebraTwist (m m' : weissmanCentreLattice Q n) :
    LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k :=
  ProfiniteDoubleTwist.twistFunction (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n) m m'

theorem weissmanGaloisAlgebraTwist_apply (m m' : weissmanCentreLattice Q n)
    (g : Field.absoluteGaloisGroup F.Carrier) :
    weissmanGaloisAlgebraTwist F Q n hζ k χ D hfair m m' g =
      ((unitsHilbertPairing F n hζ χ (galoisPowerClass F n g) (galoisPowerClass F n g) ^
        (weissmanBisectorClass Q n D hfair m m').val : kˣ) : k) :=
  rfl

/-- The locally constant function `γ ↦ κ_m(γ)` of the antipode, `κ_m(γ) =
(h(γ⁻¹, γ)^{q(m)} h(γ, γ)^{C(-m, m)})⁻¹`. -/
def weissmanGaloisAntipodeFunction (m : weissmanCentreLattice Q n) :
    LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k :=
  ProfiniteDoubleTwist.antipodeFunction (weissmanTwistDatum F Q n hζ χ D hfair)
    (galoisPowerClass F n) (isOpen_ker_galoisPowerClass F n) m

theorem weissmanGaloisAntipodeFunction_apply (m : weissmanCentreLattice Q n)
    (g : Field.absoluteGaloisGroup F.Carrier) :
    weissmanGaloisAntipodeFunction F Q n hζ k χ D hfair m g =
      (((unitsHilbertPairing F n hζ χ (galoisPowerClass F n g)⁻¹ (galoisPowerClass F n g) ^
          (weissmanQuadraticClass Q n m).val *
        unitsHilbertPairing F n hζ χ (galoisPowerClass F n g) (galoisPowerClass F n g) ^
          (weissmanBisectorClass Q n D hfair (-m) m).val)⁻¹ : kˣ) : k) := by
  rw [weissmanGaloisAntipodeFunction, ProfiniteDoubleTwist.antipodeFunction_apply,
    DoubleTwistDatum.antipodeScalar, weissmanTwistDatum_σ, weissmanTwistDatum_τ]

/-- The product of pure tensors: for `x` of weight `m` and `y` of weight `m'`,
`(f ⊗ x)(g ⊗ y) = χ(m, m') f g ⊗ x y`. -/
theorem weissmanGaloisLGroupTensorEquiv_tmul_mul {m m' : weissmanCentreLattice Q n}
    (f g : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    {x y : AffineCoordinates.hopfAlgebra (dualGroup Q n k)}
    (hx : x ∈ weightSubmodule (coaction (dualCentreCoordinateMap Q n k).hom).toLinearMap m)
    (hy : y ∈ weightSubmodule (coaction (dualCentreCoordinateMap Q n k).hom).toLinearMap m') :
    weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x) *
        weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (g ⊗ₜ y) =
      weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair
        ((weissmanGaloisAlgebraTwist F Q n hζ k χ D hfair m m' * f * g) ⊗ₜ (x * y)) :=
  ProfiniteDoubleTwist.tensorEquiv_tmul_mul_tensorEquiv_tmul _ _ _ _ f g hx hy

/-- Pointwise evaluation of tensors, `F₁ ⊗ F₂ ↦ ((γ₁, γ₂) ↦ F₁(γ₁) ⊗ F₂(γ₂))`, Weissman's
identification of `O(Γ_F) ⊗ O(Γ_F)` with functions on `Γ_F × Γ_F`. -/
abbrev weissmanGaloisLGroupEvalPair :
    WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair ⊗[k]
        WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair →ₗ[k]
      Field.absoluteGaloisGroup F.Carrier → Field.absoluteGaloisGroup F.Carrier →
        AffineCoordinates.hopfAlgebra (dualGroup Q n k) ⊗[k]
          AffineCoordinates.hopfAlgebra (dualGroup Q n k) :=
  ProfiniteDoubleTwist.evalPair _ _ _ _

/-- Pointwise evaluation of tensors is injective. -/
theorem weissmanGaloisLGroupEvalPair_injective :
    Function.Injective (weissmanGaloisLGroupEvalPair F Q n hζ k χ D hfair) :=
  ProfiniteDoubleTwist.evalPair_injective _ _ _ _

/-- The comultiplication of a pure tensor: for `x` of weight `m`,
`Δ(f ⊗ x)(γ₁, γ₂) = h(γ₁, γ₂)^{q(m)} f(γ₁ γ₂) Δx`. -/
theorem weissmanGaloisLGroupEvalPair_comul_tensorEquiv_tmul {m : weissmanCentreLattice Q n}
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    {x : AffineCoordinates.hopfAlgebra (dualGroup Q n k)}
    (hx : x ∈ weightSubmodule (coaction (dualCentreCoordinateMap Q n k).hom).toLinearMap m)
    (γ₁ γ₂ : Field.absoluteGaloisGroup F.Carrier) :
    weissmanGaloisLGroupEvalPair F Q n hζ k χ D hfair
        (Coalgebra.comul (R := k) (weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x)))
        γ₁ γ₂ =
      (((unitsHilbertPairing F n hζ χ (galoisPowerClass F n γ₁) (galoisPowerClass F n γ₂) ^
          (weissmanQuadraticClass Q n m).val : kˣ) : k) * f (γ₁ * γ₂)) •
        Coalgebra.comul (R := k) x :=
  ProfiniteDoubleTwist.evalPair_comul_tensorEquiv_tmul _ _ _ _ f hx γ₁ γ₂

/-- The counit of a pure tensor: `ε(f ⊗ x) = f(1) ε(x)`. -/
theorem counit_weissmanGaloisLGroupTensorEquiv_tmul
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    (x : AffineCoordinates.hopfAlgebra (dualGroup Q n k)) :
    Coalgebra.counit (R := k) (weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x)) =
      f 1 * Coalgebra.counit (R := k) x :=
  ProfiniteDoubleTwist.counit_tensorEquiv_tmul _ _ _ _ f x

/-- The antipode of a pure tensor: for `x` of weight `m`, `S(f ⊗ x) = κ_m f(·⁻¹) ⊗ S(x)`. -/
theorem antipode_weissmanGaloisLGroupTensorEquiv_tmul {m : weissmanCentreLattice Q n}
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    {x : AffineCoordinates.hopfAlgebra (dualGroup Q n k)}
    (hx : x ∈ weightSubmodule (coaction (dualCentreCoordinateMap Q n k).hom).toLinearMap m) :
    HopfAlgebra.antipode k (weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x)) =
      weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair
        ((weissmanGaloisAntipodeFunction F Q n hζ k χ D hfair m *
          f.comap ⟨fun g => g⁻¹, continuous_inv⟩) ⊗ₜ HopfAlgebra.antipode k x) :=
  ProfiniteDoubleTwist.antipode_tensorEquiv_tmul _ _ _ _ f hx

/-! ### Homomorphisms of Hopf algebras -/

/-- Evaluation at the identity `F ↦ F(1)`, a homomorphism of bialgebras onto `O(G^∨)`; on pure
tensors it is Weissman's `f ⊗ a ↦ ε(f) a`. -/
def weissmanGaloisLGroupFibreOne :
    WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair →ₐc[k]
      AffineCoordinates.hopfAlgebra (dualGroup Q n k) where
  __ := ProfiniteDoubleTwist.fibreOne (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n)
  map_smul' := map_smul (ProfiniteDoubleTwist.fibreOne (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n))
  counit_comp := (ProfiniteDoubleTwist.counit_eq_counit_comp_fibreOne _ _ _ _).symm
  map_comp_comul := LinearMap.ext fun y => ProfiniteDoubleTwist.map_fibreOne_comul _ _ _ _ y

theorem weissmanGaloisLGroupFibreOne_apply
    (y : WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair) :
    weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair y = y 1 :=
  rfl

/-- `F(1)` for `F = f ⊗ x` is `f(1) x = ε(f) x`. -/
theorem weissmanGaloisLGroupFibreOne_tensorEquiv_tmul
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    (x : AffineCoordinates.hopfAlgebra (dualGroup Q n k)) :
    weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair
        (weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ x)) =
      Coalgebra.counit (R := k) f • x :=
  weissmanGaloisLGroupTensorEquiv_tmul F Q n hζ k χ D hfair f x 1

/-- Pointwise evaluation of the image of a tensor of locally constant functions under
`f ↦ f ⊗ 1`. -/
theorem weissmanGaloisLGroupEvalPair_map_constMap
    (t : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k ⊗[k]
      LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)
    (γ₁ γ₂ : Field.absoluteGaloisGroup F.Carrier) :
    weissmanGaloisLGroupEvalPair F Q n hζ k χ D hfair
        (TensorProduct.map
          (ProfiniteDoubleTwist.constMap (dualCentreCoordinateMap Q n k).hom
            (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
            (isOpen_ker_galoisPowerClass F n)).toLinearMap
          (ProfiniteDoubleTwist.constMap (dualCentreCoordinateMap Q n k).hom
            (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
            (isOpen_ker_galoisPowerClass F n)).toLinearMap t) γ₁ γ₂ =
      LocallyConstantHopf.tensorProd k t (γ₁, γ₂) •
        (1 : AffineCoordinates.hopfAlgebra (dualGroup Q n k) ⊗[k]
          AffineCoordinates.hopfAlgebra (dualGroup Q n k)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, ProfiniteDoubleTwist.evalPair_tmul,
      LocallyConstantHopf.tensorProd_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      ProfiniteDoubleTwist.constMap_apply, ProfiniteDoubleTwist.constMap_apply,
      TensorProduct.smul_tmul_smul, Algebra.TensorProduct.one_def]
  | add s t hs ht =>
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hs, ht, map_add,
      LocallyConstant.add_apply, add_smul]

/-- The constant functions `f ↦ f ⊗ 1`, a homomorphism of bialgebras from `O(Γ_F)_k`. -/
def galoisToWeissmanGaloisLGroupCoordinates :
    LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k →ₐc[k]
      WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair where
  __ := ProfiniteDoubleTwist.constMap (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n)
  map_smul' := map_smul (ProfiniteDoubleTwist.constMap (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n))
  counit_comp := LinearMap.ext fun f =>
    ProfiniteDoubleTwist.counit_constMap (dualCentreCoordinateMap Q n k).hom
      (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
      (isOpen_ker_galoisPowerClass F n) f
  map_comp_comul := LinearMap.ext fun f => by
    refine weissmanGaloisLGroupEvalPair_injective F Q n hζ k χ D hfair
      (funext fun γ₁ => funext fun γ₂ => ?_)
    refine (weissmanGaloisLGroupEvalPair_map_constMap F Q n hζ k χ D hfair
      (Coalgebra.comul (R := k) f) γ₁ γ₂).trans ?_
    rw [LocallyConstantHopf.tensorProd_comul_apply]
    exact (ProfiniteDoubleTwist.evalPair_comul_constMap (dualCentreCoordinateMap Q n k).hom
      (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
      (isOpen_ker_galoisPowerClass F n) f γ₁ γ₂).symm

theorem galoisToWeissmanGaloisLGroupCoordinates_apply
    (f : LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k) :
    galoisToWeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair f =
      weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ 1) :=
  rfl

/-- Pull-back of functions along `galoisPowerClass F n`, a homomorphism of bialgebras from the
coordinate algebra of Weissman's L-group over `Fˣ/Fˣⁿ`. -/
def weissmanLGroupToGaloisCoordinates :
    WeissmanLGroupCoordinates F Q n hζ k χ D hfair →ₐc[k]
      WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair where
  __ := ProfiniteDoubleTwist.pullback (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n)
  map_smul' := map_smul (ProfiniteDoubleTwist.pullback (dualCentreCoordinateMap Q n k).hom
    (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
    (isOpen_ker_galoisPowerClass F n))
  counit_comp := LinearMap.ext fun y => ProfiniteDoubleTwist.counit_pullback _ _ _ _ y
  map_comp_comul := LinearMap.ext fun y => (ProfiniteDoubleTwist.comul_pullback _ _ _ _ y).symm

theorem weissmanLGroupToGaloisCoordinates_apply (y : WeissmanLGroupCoordinates F Q n hζ k χ D hfair)
    (g : Field.absoluteGaloisGroup F.Carrier) :
    weissmanLGroupToGaloisCoordinates F Q n hζ k χ D hfair y g =
      evalFibre (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair)
        (galoisPowerClass F n g) y :=
  rfl

/-! ### Homomorphisms of group schemes -/

/-- The homomorphism of group schemes `G^∨ → ᴸG` over `k`: the spectrum of evaluation at the
identity, composed with the identification of `G^∨` with the spectrum of its coordinate Hopf
algebra. -/
def dualGroupToWeissmanGaloisLGroup :
    dualGroup Q n k ⟶ weissmanGaloisLGroup F Q n hζ k χ D hfair :=
  (AffineCoordinates.hopfSpecIso (dualGroup Q n k)).inv ≫
    (hopfSpec (CommRingCat.of k)).map
      (CommHopfAlgCat.ofHom (weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair)).op

/-- The homomorphism of group schemes `ᴸG → Γ_F` over `k`: the spectrum of `f ↦ f ⊗ 1`. -/
def weissmanGaloisLGroupToGalois :
    weissmanGaloisLGroup F Q n hζ k χ D hfair ⟶ galoisGroupScheme F k :=
  (hopfSpec (CommRingCat.of k)).map
    (CommHopfAlgCat.ofHom (galoisToWeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair)).op

/-- The composite `G^∨ → ᴸG → Γ_F` is the trivial homomorphism. -/
theorem dualGroupToWeissmanGaloisLGroup_comp_weissmanGaloisLGroupToGalois :
    dualGroupToWeissmanGaloisLGroup F Q n hζ k χ D hfair ≫
        weissmanGaloisLGroupToGalois F Q n hζ k χ D hfair = 0 := by
  have h : (weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair).comp
      (galoisToWeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair) =
      (Bialgebra.unitBialgHom k (AffineCoordinates.hopfAlgebra (dualGroup Q n k))).comp
        (Bialgebra.counitBialgHom k (LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k)) := by
    refine BialgHom.ext fun f => ?_
    change weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair
        (weissmanGaloisLGroupTensorEquiv F Q n hζ k χ D hfair (f ⊗ₜ 1)) =
      algebraMap k _ (Coalgebra.counit (R := k) f)
    rw [weissmanGaloisLGroupFibreOne_tensorEquiv_tmul, Algebra.algebraMap_eq_smul_one]
  have h' : (hopfSpec (CommRingCat.of k)).map
        (CommHopfAlgCat.ofHom (weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair)).op ≫
      (hopfSpec (CommRingCat.of k)).map
        (CommHopfAlgCat.ofHom (galoisToWeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair)).op =
      (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.ofHom
          (Bialgebra.unitBialgHom k (AffineCoordinates.hopfAlgebra (dualGroup Q n k)))).op ≫
        (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom k
          (LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k))).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      ← CommHopfAlgCat.ofHom_comp, ← CommHopfAlgCat.ofHom_comp, h]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun b => (AffineCoordinates.hopfSpecIso (dualGroup Q n k)).inv ≫ b) h').trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact grp_comp_eq_zero_of_isTerminal (hopfSpecSelfIsTerminal (CommRingCat.of k)) _ _

/-- The homomorphism of group schemes `ᴸG → ᴸG_E` over `k` to Weissman's L-group over
`E = Fˣ/Fˣⁿ`: the spectrum of pull-back along `galoisPowerClass F n`. -/
def weissmanGaloisLGroupToWeissmanLGroup :
    weissmanGaloisLGroup F Q n hζ k χ D hfair ⟶ weissmanLGroupScheme F Q n hζ k χ D hfair :=
  (hopfSpec (CommRingCat.of k)).map
    (CommHopfAlgCat.ofHom (weissmanLGroupToGaloisCoordinates F Q n hζ k χ D hfair)).op

/-- The map `ᴸG → ᴸG_E` is compatible with the embeddings of `G^∨`. -/
theorem dualGroupToWeissmanGaloisLGroup_comp_weissmanGaloisLGroupToWeissmanLGroup :
    dualGroupToWeissmanGaloisLGroup F Q n hζ k χ D hfair ≫
        weissmanGaloisLGroupToWeissmanLGroup F Q n hζ k χ D hfair =
      dualGroupToWeissmanLGroup F Q n hζ k χ D hfair := by
  have h : (weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair).comp
      (weissmanLGroupToGaloisCoordinates F Q n hζ k χ D hfair) =
      weissmanLGroupFibreOne F Q n hζ k χ D hfair :=
    BialgHom.ext fun y => ProfiniteDoubleTwist.fibreOne_pullback (dualCentreCoordinateMap Q n k).hom
      (weissmanTwistDatum F Q n hζ χ D hfair) (galoisPowerClass F n)
      (isOpen_ker_galoisPowerClass F n) y
  have h' : (hopfSpec (CommRingCat.of k)).map
        (CommHopfAlgCat.ofHom (weissmanGaloisLGroupFibreOne F Q n hζ k χ D hfair)).op ≫
      (hopfSpec (CommRingCat.of k)).map
        (CommHopfAlgCat.ofHom (weissmanLGroupToGaloisCoordinates F Q n hζ k χ D hfair)).op =
      (hopfSpec (CommRingCat.of k)).map
        (CommHopfAlgCat.ofHom (weissmanLGroupFibreOne F Q n hζ k χ D hfair)).op := by
    rw [← Functor.map_comp, ← op_comp, ← CommHopfAlgCat.ofHom_comp, h]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun b => (AffineCoordinates.hopfSpecIso (dualGroup Q n k)).inv ≫ b) h')

end Langlands.Covering.BrylinskiDeligne
