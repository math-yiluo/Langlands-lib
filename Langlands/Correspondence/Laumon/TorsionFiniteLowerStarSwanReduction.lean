import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction
import Langlands.Correspondence.Laumon.TorsionBoundaryConjugation
import Langlands.Correspondence.Laumon.TorsionCompletionSwanTransport
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.GaloisTransportEmbedding
import Langlands.Correspondence.Laumon.SplitCoverTrivial

/-!
# Reduction of the Swan conductor of a finite étale direct image

`TorsionPointSwanFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction`) states, for a finite
morphism `f : Y ⟶ X` of smooth curves over a finite field `k`, étale over a nonempty open `U` with
nonempty preimage `V`, and a finite locally constant étale sheaf `G` of modules over a finite field
`Λ` on `V` of rank `r`, that at every closed point `z ∉ U`

`deg(z) · sw_z((f|_U)_* G) = Σ_{y ↦ z} deg(y) · (sw_y(G) + (δ_y + 1 - e_y) · r)`.

This module reduces it to two statements, one about sheaves and one about Galois modules:

* `TorsionGenericModuleFiniteLowerStarStatement`: the generic Galois module of `(f|_U)_* G` is
  the module coinduced from the generic Galois module of `G`, along the embedding
  `galoisTransportHom τ hτ` of `Gal(K(Y)^sep / K(Y))` into `Gal(K(X)^sep / K(X))` given by an
  isomorphism `τ : K(Y)^sep ≅ K(X)^sep` over `K(X)`.
* `TorsionInducedCompletionSwanStatement`: for every finite discrete module `N` of
  `Gal(K(Y)^sep / K(Y))`, the formula above with `sw_z`, `sw_y` replaced by the cardinality Swan
  conductors (`cardinalSwan`) of the module coinduced from `N` at `z` and of `N` at `y`, and `r`
  by `log |N|`.

The torsion Swan conductor of the Library (`torsionPointSwan`, `torsionCompletionSwan`) is the
cardinality Swan conductor of the generic Galois module divided by `log |Λ|`
(`torsionCompletionSwan_eq_cardinalSwan`), and `log |N| = r · log |Λ|`
(`natCard_torsionGenericModule`).

## Main definitions

* `coinducedAction j N`: for a group homomorphism `j : H →* G` and an action `N` of `H` on an
  abelian group, the action of `G` by right translation on the functions `f : G → N` with
  `f (j h * g) = h • f g`.
* `cardinalSwan M κ φ`: `∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt` for an action `M` of a group `Γ`
  and a homomorphism `φ` from the absolute Galois group of `κ((t))` to `Γ`.
* `torsionGenericModule Λ F`: the stalk of an étale sheaf `F` of `Λ`-modules on a nonempty open
  `U` of an integral scheme `C` at the geometric generic point, as a `Gal(K(C)^sep / K(C))`-module.
* `TorsionGenericModuleFiniteLowerStarStatement`, `TorsionInducedCompletionSwanStatement`: the two
  inputs.

## Main results

* `cardinalSwan_congr`: isomorphic actions have the same cardinality Swan conductor.
* `torsionCompletionSwan_eq_cardinalSwan`: `torsionCompletionSwan Λ F D` is the cardinality Swan
  conductor of `torsionGenericModule Λ F` through `D`, divided by `log |Λ|`.
* `natCard_torsionGenericModule`: `|torsionGenericModule Λ F| = |Λ| ^ rank(F)` for `F` finite
  locally constant and `Λ` a finite field.
* `isSeparable_functionField_of_etale_morphismRestrict`: `K(Y) / K(X)` is separable.
* `exists_separableClosure_ringEquiv`: an isomorphism `K(Y)^sep ≅ K(X)^sep` over `K(X)` exists.
* `torsionPointSwanFiniteLowerStar_of_inputs`: the two inputs imply
  `TorsionPointSwanFiniteLowerStarStatement`.
* `TorsionPointSwanFiniteLowerStarReductionStatement`: this implication as a proposition, proved
  by `torsionPointSwanFiniteLowerStarReduction`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Etale

section Coinduction

variable {G : Type u} {H : Type w} [Group G] [Group H]

/-- The functions `f : G → N` with `f (j h * g) = h • f g` for all `h ∈ H` and `g ∈ G`. -/
def coinducedSubgroup (j : H →* G) (N : Action AddCommGrpCat.{v} H) : AddSubgroup (G → N.V) where
  carrier := {f | ∀ (h : H) (g : G), f (j h * g) = (N.ρ h).asHom.hom (f g)}
  zero_mem' := by simp
  add_mem' {f₁ f₂} h₁ h₂ h g := by simp [h₁ h g, h₂ h g]
  neg_mem' {f} hf h g := by simp [hf h g]

/-- Right translation by `g` on the coinduced functions. -/
def coinducedTranslate (j : H →* G) (N : Action AddCommGrpCat.{v} H) (g : G) :
    coinducedSubgroup j N →+ coinducedSubgroup j N where
  toFun f := ⟨fun x ↦ f.1 (x * g), fun h x ↦ by simpa [mul_assoc] using f.2 h (x * g)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma coinducedTranslate_apply (j : H →* G) (N : Action AddCommGrpCat.{v} H) (g : G)
    (f : coinducedSubgroup j N) (x : G) : (coinducedTranslate j N g f).1 x = f.1 (x * g) :=
  rfl

/-- **Coinduction along a group homomorphism.** For `j : H →* G` and an action `N` of `H` on an
abelian group, the action of `G` by right translation on the functions `f : G → N` with
`f (j h * g) = h • f g`. -/
def coinducedAction (j : H →* G) (N : Action AddCommGrpCat.{v} H) :
    Action AddCommGrpCat.{max u v} G where
  V := AddCommGrpCat.of (coinducedSubgroup j N)
  ρ :=
    { toFun g := .of <| AddCommGrpCat.ofHom (coinducedTranslate j N g)
      map_one' := End.ext <| AddCommGrpCat.ext fun f ↦
        Subtype.ext (funext fun x ↦ by simp [End.one_asHom])
      map_mul' a b := End.ext <| AddCommGrpCat.ext fun f ↦
        Subtype.ext (funext fun x ↦ by simp [End.mul_asHom, mul_assoc]) }

end Coinduction

section CardinalSwan

variable {Γ : Type w} [Group Γ]

/-- The cardinality form of the Swan conductor of an action `M` of a group `Γ` on an abelian
group, computed through a homomorphism `φ` from the absolute Galois group of `κ((t))` to `Γ`:
`∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt`, where `G^t` is the upper ramification group of
`κ((t))`. -/
def cardinalSwan (M : Action AddCommGrpCat.{v} Γ) (κ : Type u) [Field κ] [Finite κ]
    (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →* Γ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.log ((Nat.card M.V : ℝ) /
    Nat.card {m : M.V // ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) t,
        (M.ρ (φ g)).asHom.hom m = m})

end CardinalSwan

section GenericModule

variable (Λ : Type (u + 1)) [CommRing Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens}
  [Nonempty U]

/-- The generic Galois module of an étale sheaf `F` of `Λ`-modules on a nonempty open `U` of an
integral scheme `C`: the fibre of the pullback of `F` to the generic point `Spec K(C) → U` at the
geometric point `Spec K(C)^sep → Spec K(C)`, with its action of `Gal(K(C)^sep / K(C))`, as an
abelian group. -/
def torsionGenericModule (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    Action AddCommGrpCat.{u + 1} Gal(SeparableClosure C.functionField/C.functionField) :=
  ((Scheme.galoisPoint C.functionField (SeparableClosure C.functionField)).sheafFiberAction
      (Scheme.galoisPointAct _ _)).obj
    ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F))

end GenericModule

/-- **The generic Galois module of a finite étale direct image is coinduced.** Let `f : Y ⟶ X`
be a finite morphism of integral schemes, `U ⊆ X` a nonempty open with nonempty preimage
`V = f⁻¹(U)` such that `f|_U : V ⟶ U` is étale, and assume that `f` maps the generic point of `Y`
to that of `X` (`hgen`), so that `K(Y)` is a `K(X)`-algebra. Let `τ : K(Y)^sep ≅ K(X)^sep` be a
ring isomorphism restricting to the identity of `K(X)` (`hτ`). Then for every commutative ring `Λ`
and every étale sheaf `G` of `Λ`-modules on `V`, the generic Galois module of `(f|_U)_* G` is
isomorphic, as an action of `Gal(K(X)^sep / K(X))` on an abelian group, to the module coinduced
from the generic Galois module of `G` along `galoisTransportHom τ hτ : σ ↦ τ σ τ⁻¹`. -/
def TorsionGenericModuleFiniteLowerStarStatement : Prop :=
  ∀ (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] (U : X.Opens)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] [Etale (f ∣_ U)]
    (hgen : f (genericPoint Y) = genericPoint X),
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ∀ (τ : SeparableClosure Y.functionField ≃+* SeparableClosure X.functionField)
      (hτ : ∀ a : X.functionField,
        τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
            (algebraMap X.functionField Y.functionField a)) =
          algebraMap X.functionField (SeparableClosure X.functionField) a)
      (Λ : Type (u + 1)) [CommRing Λ]
      (G : Sheaf (Scheme.smallEtaleTopology (f ⁻¹ᵁ U)) (ModuleCat.{u + 1} Λ)),
      Nonempty (torsionGenericModule Λ ((f ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) ≅
        coinducedAction (galoisTransportHom τ hτ) (torsionGenericModule Λ G))

set_option synthInstance.maxHeartbeats 400000 in
/-- **The cardinality Swan conductor of a coinduced module at a closed point.** Let
`f : Y ⟶ X` be a finite morphism of smooth separated quasi-compact integral curves of finite type
over a finite field `k`, mapping the generic point of `Y` to that of `X` (`hgen`), with
`K(Y) / K(X)` separable, and let `τ : K(Y)^sep ≅ K(X)^sep` be a ring isomorphism restricting to
the identity of `K(X)` (`hτ`). For every finite discrete `Gal(K(Y)^sep / K(Y))`-module `N`, every
closed point `x` of `X` with a completion choice `cx`, and completion choices `cy` at the closed
points of `Y`,

`deg(x) · sw_x(CoInd N) = Σ_{y ↦ x} deg(y) · (sw_y(N) + (δ_y + 1 - e_y) · log |N|)`,

where `CoInd N` is `coinducedAction (galoisTransportHom τ hτ) N`, `sw_x` and `sw_y` are the
cardinality Swan conductors (`cardinalSwan`) computed through the completion data of `cx` and
`cy y` followed by the inclusions of the decomposition groups, `δ_y` is `curveDifferentExponent`
and `e_y` is `Scheme.Hom.ramificationIndex`. -/
def TorsionInducedCompletionSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (N : Action AddCommGrpCat.{v}
        Gal(SeparableClosure Y.left.functionField/Y.left.functionField)),
      Finite N.V → Action.IsDiscreteModule N →
      ∀ (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
        (cy : ∀ y : Y.left.finitePoints, PointCompletionChoice Y.left y.1),
        (X.hom.degreeOver x.1 : ℝ) *
            cardinalSwan (coinducedAction (galoisTransportHom τ hτ) N) cx.datum.κ
              ((AlgEquiv.restrictScalarsHom X.left.functionField).comp
                cx.datum.φ.toMulEquiv.toMonoidHom) =
          ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
            (cardinalSwan N (cy y).datum.κ
                ((AlgEquiv.restrictScalarsHom Y.left.functionField).comp
                  (cy y).datum.φ.toMulEquiv.toMonoidHom) +
              ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
                Real.log (Nat.card N.V))

section Bridge

variable {Γ : Type w} [Group Γ]

/-- Isomorphic actions have the same cardinality Swan conductor. -/
lemma cardinalSwan_congr {M M' : Action AddCommGrpCat.{v} Γ} (e : M ≅ M') (κ : Type u)
    [Field κ] [Finite κ] (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →* Γ) :
    cardinalSwan M κ φ = cardinalSwan M' κ φ := by
  let a : M.V ≃+ M'.V := ((Action.forget _ _).mapIso e).addCommGroupIsoToAddEquiv
  have ha : ∀ (g : Γ) (m : M.V), a ((M.ρ g).asHom.hom m) = (M'.ρ g).asHom.hom (a m) :=
    fun g m ↦ ConcreteCategory.congr_hom (e.hom.comm g) m
  have hV : Nat.card M.V = Nat.card M'.V := Nat.card_congr a.toEquiv
  have hfix : ∀ t : ℝ,
      Nat.card {m : M.V // ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) t,
        (M.ρ (φ g)).asHom.hom m = m} =
      Nat.card {m : M'.V // ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) t,
        (M'.ρ (φ g)).asHom.hom m = m} := fun t ↦
    Nat.card_congr (a.toEquiv.subtypeEquiv fun m ↦ forall₂_congr fun g _ ↦ by
      change _ ↔ (M'.ρ (φ g)).asHom.hom (a m) = a m
      rw [← ha, a.injective.eq_iff])
  unfold cardinalSwan
  congr 1
  funext t
  rw [hV, hfix t]

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]
  {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- The geometric point `Spec K(C)^sep → Spec K(C) → U` is the one over the punctured henselian
neighbourhood at `Q`. -/
lemma specAlgebraMap_curveGenericPoint_eq_henselianPoint :
    (Iso.refl (Spec (.of (SeparableClosure C.functionField)))).hom ≫
        (Scheme.specAlgebraMap C.functionField (SeparableClosure C.functionField) ≫
          curveGenericPoint C U) =
      Scheme.specAlgebraMap (placeDecompositionField C W Q) (SeparableClosure C.functionField) ≫
        henselianPoint C U W Q := by
  rw [Iso.refl_hom, Category.id_comp, specAlgebraMap_henselianPoint]
  rfl

/-- The additive isomorphism between the generic Galois module of `F` and its local Galois module
at `Q`: both are the stalk of `F` at the geometric generic point of `U`. -/
def torsionGenericBoundaryEquiv (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    ToType (torsionGenericModule Λ F).V ≃+ ToType (torsionBoundaryModule Λ F Q).V :=
  galoisFiberConj Λ (Iso.refl _) specAlgebraMap_curveGenericPoint_eq_henselianPoint F

/-- `torsionGenericBoundaryEquiv` carries the action of `σ ∈ Gal(K(C)^sep / K_Q)` on the local
Galois module to the action of `σ`, viewed in `Gal(K(C)^sep / K(C))`, on the generic one. -/
lemma torsionGenericBoundaryEquiv_ρ (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (m : ToType (torsionGenericModule Λ F).V) :
    torsionGenericBoundaryEquiv (Q := Q) Λ F
        (((torsionGenericModule Λ F).ρ (AlgEquiv.restrictScalars C.functionField σ)).asHom.hom m) =
      ((torsionBoundaryModule Λ F Q).ρ σ).asHom.hom (torsionGenericBoundaryEquiv Λ F m) :=
  galoisFiberConj_presheafFiberAct Λ (Iso.refl _)
    specAlgebraMap_curveGenericPoint_eq_henselianPoint F _ σ (by
      rw [Iso.refl_hom, Category.id_comp]
      erw [Category.comp_id]
      rw [Scheme.galoisOverHom_left, Scheme.galoisOverHom_left]
      rfl) m

/-- **The torsion Swan conductor as a cardinality Swan conductor.** For a completion datum `D` at
`Q`, `torsionCompletionSwan Λ F D` is the cardinality Swan conductor of the generic Galois module
of `F`, computed through `D.φ` followed by the inclusion of the decomposition group, divided by
`log |Λ|`. -/
lemma torsionCompletionSwan_eq_cardinalSwan
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (D : PlaceCompletionDatum C W Q) :
    torsionCompletionSwan Λ F D =
      cardinalSwan (torsionGenericModule Λ F) D.κ
          ((AlgEquiv.restrictScalarsHom C.functionField).comp D.φ.toMulEquiv.toMonoidHom) /
        Real.log (Nat.card Λ) := by
  let a := torsionGenericBoundaryEquiv (Q := Q) Λ F
  have hV : Nat.card (torsionBoundaryModule Λ F Q).V = Nat.card (torsionGenericModule Λ F).V :=
    (Nat.card_congr a.toEquiv).symm
  have hfix : ∀ t : ℝ,
      Nat.card {m : (torsionBoundaryModule Λ F Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) t,
          ((torsionBoundaryModule Λ F Q).ρ (D.φ g)).asHom.hom m = m} =
      Nat.card {m : (torsionGenericModule Λ F).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) t,
          ((torsionGenericModule Λ F).ρ
            (((AlgEquiv.restrictScalarsHom C.functionField).comp
              D.φ.toMulEquiv.toMonoidHom) g)).asHom.hom m = m} := fun t ↦
    (Nat.card_congr (a.toEquiv.subtypeEquiv fun m ↦ forall₂_congr fun g _ ↦ by
      change _ ↔ ((torsionBoundaryModule Λ F Q).ρ (D.φ g)).asHom.hom (a m) = a m
      rw [← torsionGenericBoundaryEquiv_ρ Λ F (D.φ g) m, a.injective.eq_iff]
      rfl)).symm
  rw [torsionCompletionSwan, cardinalSwan, ← MeasureTheory.integral_div]
  congr 1
  funext t
  rw [Real.logb, hV, hfix t]

/-- For a finite locally constant sheaf `F` of modules over a finite field `Λ`, the generic
Galois module of `F` has `|Λ| ^ rank(F)` elements: it is the stalk of `F` at the geometric
generic point, a finite-dimensional `Λ`-vector space of dimension `rank(F)`. -/
lemma natCard_torsionGenericModule [Finite Λ]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    [Scheme.IsFiniteLocallyConstantSheaf F] :
    Nat.card (torsionGenericModule Λ F).V = Nat.card Λ ^ torsionGenericRank Λ U F := by
  let e := galoisFiberUpperStarIso Λ (SeparableClosure C.functionField) (curveGenericPoint C U) F
  let M : ModuleCat.{u + 1} Λ :=
    ((Scheme.pointSmallEtale (curveGeometricGenericPoint U)).sheafFiber
      (A := ModuleCat.{u + 1} Λ)).obj F
  have : Module.Finite Λ M := (ModuleCat.isFinitelyGenerated_iff _).1
    (Scheme.IsFiniteSheaf.isFinitelyGenerated_sheafFiber _ _)
  exact (Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv).trans
    (Module.natCard_eq_pow_finrank (K := Λ) (V := M))

end Bridge

section Separable

variable {C D : Scheme.{u}} [IsIntegral C] [IsIntegral D] (f : D ⟶ C) (U : C.Opens)
  [Nonempty (f ⁻¹ᵁ U)] [Etale (f ∣_ U)] (hgen : f (genericPoint D) = genericPoint C)

include U in
/-- The extension `K(D) / K(C)` of function fields of a morphism `f : D ⟶ C` of integral schemes
that is étale over an open `U` with nonempty preimage is separable. -/
theorem isSeparable_functionField_of_etale_morphismRestrict :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    Algebra.IsSeparable C.functionField D.functionField := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  set V := f ⁻¹ᵁ U
  have hV : V.ι (genericPoint V) = genericPoint D := genericPoint_eq_of_isOpenImmersion V.ι
  have hVf : (V.ι ≫ f) (genericPoint V) = genericPoint C := by
    rw [Scheme.Hom.comp_apply, hV, hgen]
  have : FormallyUnramified (V.ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have : LocallyOfFiniteType (V.ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have hs := isSeparable_functionFieldMap (V.ι ≫ f) hVf
  let := ((V.ι ≫ f).functionFieldMap hVf).hom.toAlgebra
  refine Algebra.IsSeparable.of_algHom (f :=
    ({ toRingHom := (V.ι.functionFieldMap hV).hom, commutes' := fun k ↦ ?_ } :
      D.functionField →ₐ[C.functionField] V.toScheme.functionField))
  change (V.ι.functionFieldMap hV).hom ((f.functionFieldMap hgen).hom k) =
    ((V.ι ≫ f).functionFieldMap hVf).hom k
  rw [functionFieldMap_comp V.ι f hV hgen]
  rfl

end Separable

/-- For a separable extension `KY / KX`, a ring isomorphism `τ` of separable closures
`KY^sep ≅ KX^sep` restricting to the identity of `KX`: `KY^sep` is a separable closure of `KX`. -/
theorem exists_separableClosure_ringEquiv (KX KY : Type*) [Field KX] [Field KY] [Algebra KX KY]
    [Algebra.IsSeparable KX KY] :
    ∃ τ : SeparableClosure KY ≃+* SeparableClosure KX, ∀ a : KX,
      τ (algebraMap KY (SeparableClosure KY) (algebraMap KX KY a)) =
        algebraMap KX (SeparableClosure KX) a := by
  let : Algebra KX (SeparableClosure KY) :=
    ((algebraMap KY (SeparableClosure KY)).comp (algebraMap KX KY)).toAlgebra
  have : IsScalarTower KX KY (SeparableClosure KY) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable KX (SeparableClosure KY) := Algebra.IsSeparable.trans KX KY _
  have : IsSepClosure KX (SeparableClosure KY) := ⟨inferInstance, inferInstance⟩
  exact ⟨(IsSepClosure.equiv KX (SeparableClosure KY) (SeparableClosure KX)).toRingEquiv,
    fun a ↦ (IsSepClosure.equiv KX (SeparableClosure KY) (SeparableClosure KX)).commutes a⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction of `TorsionPointSwanFiniteLowerStarStatement`** to
`TorsionGenericModuleFiniteLowerStarStatement` and `TorsionInducedCompletionSwanStatement`: the
first identifies the generic Galois module of `(f|_U)_* G` with the module coinduced from that of
`G`, the second computes the cardinality Swan conductors, and
`torsionCompletionSwan_eq_cardinalSwan`, `natCard_torsionGenericModule` convert them to the
torsion Swan conductors and the rank. -/
theorem torsionPointSwanFiniteLowerStar_of_inputs
    (hα : TorsionGenericModuleFiniteLowerStarStatement.{u})
    (hβ : TorsionInducedCompletionSwanStatement.{u, u + 1}) :
    TorsionPointSwanFiniteLowerStarStatement.{u} := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ U _ _ _ Λ _ _ _ G _ z _
  have hgen := Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict f.left U
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have hsep := isSeparable_functionField_of_etale_morphismRestrict f.left U hgen
  obtain ⟨τ, hτ⟩ := exists_separableClosure_ringEquiv X.left.functionField Y.left.functionField
  let N := torsionGenericModule Λ G
  have hΛ : 1 < Nat.card Λ := Finite.one_lt_card
  have hL : 0 < Real.log (Nat.card Λ) := Real.log_pos (by exact_mod_cast hΛ)
  have hcardN := natCard_torsionGenericModule Λ G
  have hfin : Finite N.V :=
    Nat.finite_of_card_ne_zero (by rw [hcardN]; exact pow_ne_zero _ (by omega))
  have hdisc : Action.IsDiscreteModule N := Scheme.isDiscreteModule_galoisPoint _ _ _
  have hlogN : Real.log (Nat.card N.V) =
      (torsionGenericRank Λ (f.left ⁻¹ᵁ U) G : ℝ) * Real.log (Nat.card Λ) := by
    rw [hcardN, Nat.cast_pow, Real.log_pow]
  have hcx := nonempty_pointCompletionChoice_of_existence pointCompletionChoiceExistence k X z
  have hcy : ∀ y : Y.left.finitePoints, Nonempty (PointCompletionChoice Y.left y.1) := fun y ↦
    nonempty_pointCompletionChoice_of_existence pointCompletionChoiceExistence k Y y
  have key := hβ k X Y f hgen hsep τ hτ N hfin hdisc z hcx.some (fun y ↦ (hcy y).some)
  have hU : torsionPointSwan Λ U ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) z.1 =
      cardinalSwan (coinducedAction (galoisTransportHom τ hτ) N) hcx.some.datum.κ
        ((AlgEquiv.restrictScalarsHom X.left.functionField).comp
          hcx.some.datum.φ.toMulEquiv.toMonoidHom) / Real.log (Nat.card Λ) := by
    have h1 : torsionPointSwan Λ U ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) z.1 =
        torsionCompletionSwan Λ ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) hcx.some.datum :=
      dite_eq_left hcx
    have e := (hα X.left Y.left f.left U hgen τ hτ Λ G).some
    exact h1.trans ((torsionCompletionSwan_eq_cardinalSwan Λ _ _).trans
      (congrArg (· / Real.log (Nat.card Λ)) (cardinalSwan_congr e _ _)))
  have hV : ∀ y : Y.left.finitePoints, torsionPointSwan Λ (f.left ⁻¹ᵁ U) G y.1 =
      cardinalSwan N (hcy y).some.datum.κ
        ((AlgEquiv.restrictScalarsHom Y.left.functionField).comp
          (hcy y).some.datum.φ.toMulEquiv.toMonoidHom) / Real.log (Nat.card Λ) := fun y ↦
    (dite_eq_left (hcy y)).trans (torsionCompletionSwan_eq_cardinalSwan Λ G _)
  have alg : ∀ A S c LN L r : ℝ, LN = r * L → L ≠ 0 →
      A * (S + c * LN) / L = A * (S / L + c * r) := by
    intro A S c LN L r h hL
    subst h
    field_simp
  rw [finsum_finitePoints_fibre_eq_sum f z.1] at key ⊢
  refine (congrArg (fun s ↦ (X.hom.degreeOver z.1 : ℝ) * s) hU).trans ?_
  refine (mul_div_assoc _ _ _).symm.trans ?_
  refine (congrArg (· / Real.log (Nat.card Λ)) key).trans ?_
  refine (Finset.sum_div _ _ _).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  refine (alg _ _ _ _ _ _ hlogN hL.ne').trans ?_
  exact congrArg (fun t ↦ (Y.hom.degreeOver y.1 : ℝ) * (t + _)) (hV y).symm

/-- **Reduction of the Swan step of Raynaud's finite direct image lemma**:
`TorsionGenericModuleFiniteLowerStarStatement` and `TorsionInducedCompletionSwanStatement` (for
modules in universe `u + 1`) imply `TorsionPointSwanFiniteLowerStarStatement`. -/
def TorsionPointSwanFiniteLowerStarReductionStatement : Prop :=
  TorsionGenericModuleFiniteLowerStarStatement.{u} →
    TorsionInducedCompletionSwanStatement.{u, u + 1} →
      TorsionPointSwanFiniteLowerStarStatement.{u}

/-- `TorsionPointSwanFiniteLowerStarReductionStatement` holds. -/
theorem torsionPointSwanFiniteLowerStarReduction :
    TorsionPointSwanFiniteLowerStarReductionStatement.{u} :=
  torsionPointSwanFiniteLowerStar_of_inputs

end Langlands.Henniart.Laumon
