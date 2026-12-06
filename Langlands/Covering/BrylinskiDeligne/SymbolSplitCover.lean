import Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover
import Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers

/-! # Push-outs along Steinberg symbols of bounded exponent

Let `F` be a topological field, `A` a commutative group and `s : F^× × F^× → A` a Steinberg
symbol. Suppose that every element of `A` has order dividing `n`, that `n` is invertible in `F`
and that the `n`-th powers form an open subset of `F^×`. These are the hypotheses bundled in
`ExponentSymbol F A n`. They hold for the `n`-th Hilbert symbol of a nonarchimedean local field
containing a primitive `n`-th root of unity, and for every Steinberg symbol of `ℝ` or `ℂ` with
values in a finite group of exponent dividing `n`, `n ≥ 1`.

* `SymbolTorusCover.Cover sym hT D`: the cover of the points `T(F)` of a split torus by `A`
  attached to a bisector `D` and the symbol (`TorusSymbol.Extension`), with its exact sequence
  `groupExtension` and distinguished section `sectionMap`. With the product topology of
  `A × T(F)` (`A` discrete) it is a topological group (`isTopologicalGroup`) whose projection is
  a local homeomorphism (`isLocalHomeomorph_rightHom`); the `n`-th powers form an open subgroup
  of `T(F)` (`isOpen_powerSubgroup`).
* `SymbolSplitCover.Cover sym S`: the push-out `SplitK2CoverPushout.Cover S sym.symbol` of a
  cover `S` of `G(F)` by `K₂(F)`, with the extension, the root lifts, the torus map and the
  splittings over unipotent subgroups, and `IsCoverTopology sym S`, the predicate
  `ArchimedeanSplitCover.IsCoverTopology` for the symbol.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

set_option autoImplicit false

/-- **Steinberg symbols of exponent dividing `n`.** A Steinberg symbol `symbol` on `F^×` with
values in a commutative group `A` in which every element has order dividing `n`, where `n` is
invertible in the topological field `F` and the `n`-th powers form an open subset of `F^×`. -/
structure ExponentSymbol (F : Type u) [Field F] [TopologicalSpace F] (A : Type w) [CommGroup A]
    (n : ℕ) where
  /-- The Steinberg symbol. -/
  symbol : SteinbergSymbol F A
  /-- Every element of `A` has order dividing `n`. -/
  pow_eq_one : ∀ a : A, a ^ n = 1
  /-- `n` is invertible in `F`. -/
  natCast_ne_zero : (n : F) ≠ 0
  /-- The `n`-th powers form an open subset of `F^×`. -/
  isOpen_range_pow : IsOpen ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)

namespace ExponentSymbol

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n)

/-- The symbol is trivial when its second argument is an `n`-th power. -/
theorem symbol_pow_right (a z : Fˣ) : sym.symbol a (z ^ n) = 1 := by
  have h := map_pow (sym.symbol.toPairing a) z n
  rw [SteinbergSymbol.toPairing_apply, SteinbergSymbol.toPairing_apply] at h
  rw [h, sym.pow_eq_one]

end ExponentSymbol

end Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.BrylinskiDeligne.SymbolTorusCover

set_option autoImplicit false

attribute [local instance] TorusSymbol.coefficientAction

/-- A map that is homeomorphic to the projection of a product with a discrete fibre is a
covering map. -/
private theorem isCoveringMap_of_isHomeomorphicTrivialFiberBundle {E X I : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I]
    {f : E → X} (h : IsHomeomorphicTrivialFiberBundle I f) : IsCoveringMap f := by
  obtain ⟨e, he⟩ := h
  intro x
  let H : f ⁻¹' Set.univ ≃ₜ ↥(Set.univ : Set X) × I :=
    (Homeomorph.setCongr Set.preimage_univ).trans ((Homeomorph.Set.univ E).trans
      (e.trans ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl I))))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ, H, fun z => ?_⟩
  exact he z

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n) {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsSplitTorus T.toGrp) {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q)

local notation "Points" => rationalPoints T.toGrp

/-- The cover of `T(F)` by `A`: pairs of an element of `A` and a point, with the multiplication
twisted by the tensor symbol of the bisector `D` and the Steinberg symbol. -/
abbrev Cover : Type _ :=
  TorusSymbol.Extension hT D.form sym.symbol.toPairing

/-- The short exact sequence `A → Cover → T(F)`. -/
def groupExtension : GroupExtension A (Cover sym hT D) Points where
  inl := TorusSymbol.inclusion hT D.form sym.symbol.toPairing
  rightHom := TorusSymbol.projection hT D.form sym.symbol.toPairing
  inl_injective := TorusSymbol.inclusion_injective hT D.form _
  rightHom_surjective := TorusSymbol.projection_surjective hT D.form _
  range_inl_eq_ker_rightHom := TorusSymbol.range_inclusion_eq_ker_projection hT D.form _

/-- The kernel inclusion is `TorusSymbol.inclusion`. -/
theorem groupExtension_inl :
    (groupExtension sym hT D).inl = TorusSymbol.inclusion hT D.form sym.symbol.toPairing :=
  rfl

/-- The projection is `TorusSymbol.projection`. -/
theorem groupExtension_rightHom :
    (groupExtension sym hT D).rightHom = TorusSymbol.projection hT D.form sym.symbol.toPairing :=
  rfl

/-- The distinguished set-theoretic section `x ↦ (1, x)`, the section
`TorusSymbol.sectionMap` of the tensor-symbol extension. -/
def sectionMap : (groupExtension sym hT D).Section where
  toFun := TorusSymbol.sectionMap hT D.form sym.symbol.toPairing
  rightInverse_rightHom := TorusSymbol.projection_sectionMap hT D.form sym.symbol.toPairing

theorem sectionMap_apply (x : Points) :
    sectionMap sym hT D x = TorusSymbol.sectionMap hT D.form sym.symbol.toPairing x :=
  rfl

@[simp] theorem rightHom_sectionMap (x : Points) :
    (groupExtension sym hT D).rightHom (sectionMap sym hT D x) = x :=
  rfl

@[simp] theorem sectionMap_one : sectionMap sym hT D 1 = 1 :=
  rfl

/-- The homomorphism from the cover of `T(F)` by `MilnorK2 F`: the homomorphism
`MilnorK2.lift` of the symbol on the kernels, the identity on `T(F)`. -/
def fromK2 : TorusK2Cover.Extension hT D →* Cover sym hT D :=
  TorusK2Cover.pushoutMap hT D sym.symbol

/-- On the kernels, `fromK2` is `MilnorK2.lift` of the symbol. -/
@[simp] theorem fromK2_inl (k : MilnorK2 F) :
    fromK2 sym hT D ((TorusK2Cover.groupExtension hT D).inl k) =
      (groupExtension sym hT D).inl (MilnorK2.lift sym.symbol k) :=
  TorusK2Cover.pushoutMap_inl hT D _ k

/-- `fromK2` lies over the identity of `T(F)`. -/
@[simp] theorem rightHom_fromK2 (t : TorusK2Cover.Extension hT D) :
    (groupExtension sym hT D).rightHom (fromK2 sym hT D t) =
      (TorusK2Cover.groupExtension hT D).rightHom t :=
  rfl

/-- `fromK2` carries the distinguished section to the distinguished section. -/
@[simp] theorem fromK2_sectionMap (x : Points) :
    fromK2 sym hT D (TorusK2Cover.sectionMap hT D x) = sectionMap sym hT D x :=
  TorusK2Cover.pushoutMap_sectionMap hT D _ x

/-- Every element of the cover is an element of `A` times the distinguished section at its
projection. -/
theorem eq_inl_mul_sectionMap (y : Cover sym hT D) :
    ∃ a : A, y = (groupExtension sym hT D).inl a *
      sectionMap sym hT D ((groupExtension sym hT D).rightHom y) := by
  have hk : y * (sectionMap sym hT D ((groupExtension sym hT D).rightHom y))⁻¹ ∈
      (groupExtension sym hT D).inl.range := by
    rw [(groupExtension sym hT D).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      rightHom_sectionMap, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hk
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

/-- Over the subgroup of `n`-th powers the distinguished section is a homomorphism. -/
theorem sectionMap_mul_of_mem_left {u : Points} (hu : u ∈ TorusSymbol.powerSubgroup T n)
    (x : Points) : sectionMap sym hT D (u * x) = sectionMap sym hT D u * sectionMap sym hT D x := by
  rw [sectionMap_apply, sectionMap_apply, sectionMap_apply, TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_left hT D.form _ sym.pow_eq_one hu, map_one,
    one_mul]

/-- The distinguished section is multiplicative when the right factor is an `n`-th power. -/
theorem sectionMap_mul_of_mem_right (x : Points) {u : Points}
    (hu : u ∈ TorusSymbol.powerSubgroup T n) :
    sectionMap sym hT D (x * u) = sectionMap sym hT D x * sectionMap sym hT D u := by
  rw [sectionMap_apply, sectionMap_apply, sectionMap_apply, TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_right hT D.form _ sym.pow_eq_one x hu, map_one,
    one_mul]

/-! ### Topology -/

variable [IsTopologicalRing F] [IsAffine T.toGrp.X.left]

include sym hT in
/-- The `n`-th powers form an open subgroup of `T(F)`. -/
theorem isOpen_powerSubgroup :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsOpen (TorusSymbol.powerSubgroup T n : Set Points) :=
  ArchimedeanCoverPowers.isOpen_powerSubgroup hT sym.isOpen_range_pow

variable [TopologicalSpace A] [DiscreteTopology A]

/-- With the product topology of `A × T(F)`, the cover is a topological group. -/
theorem isTopologicalGroup :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsTopologicalGroup (Cover sym hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup Points := rationalPoint_isTopologicalGroup F T.toGrp
  exact TorusSymbol.isTopologicalGroup_extension hT D.form _ sym.pow_eq_one
    (isOpen_powerSubgroup sym hT)

omit [IsTopologicalRing F] [DiscreteTopology A] in
/-- The projection to `T(F)` is continuous. -/
theorem continuous_rightHom :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (groupExtension sym hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact NormalizedTwoCocycle.Extension.continuous_projection _

omit [IsTopologicalRing F] [DiscreteTopology A] in
/-- The distinguished section `x ↦ (1, x)` is continuous. -/
theorem continuous_sectionMap :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    Continuous (sectionMap sym hT D) := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact NormalizedTwoCocycle.Extension.continuous_sectionMap _

omit [IsTopologicalRing F] [DiscreteTopology A] in
/-- The projection is homeomorphic to the first projection `T(F) × A → T(F)`. -/
theorem isHomeomorphicTrivialFiberBundle :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsHomeomorphicTrivialFiberBundle A (groupExtension sym hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact ⟨(NormalizedTwoCocycle.Extension.homeomorphProd _).trans (Homeomorph.prodComm _ _),
    fun _ => rfl⟩

omit [IsTopologicalRing F] in
/-- The projection `Cover → T(F)` is a local homeomorphism. -/
theorem isLocalHomeomorph_rightHom :
    letI : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
    IsLocalHomeomorph (groupExtension sym hT D).rightHom := by
  let : TopologicalSpace Points := rationalPointTopology F T.toGrp.X
  exact (isCoveringMap_of_isHomeomorphicTrivialFiberBundle
    (isHomeomorphicTrivialFiberBundle sym hT D)).isLocalHomeomorph

end Langlands.Covering.BrylinskiDeligne.SymbolTorusCover

namespace Langlands.Covering.BrylinskiDeligne.SymbolSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly LocalSplitCover

set_option autoImplicit false

attribute [local instance] TorusSymbol.coefficientAction

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-! ### The cover -/

/-- The push-out of the cover `S` of `G(F)` by `K₂(F)` along the symbol. -/
abbrev Cover : Type _ :=
  SplitK2CoverPushout.Cover S sym.symbol

/-- The extension `A → Cover sym S → G(F)`. -/
abbrev extension : GroupExtension A (Cover sym S) (rationalPoints G) :=
  SplitK2CoverPushout.extension S sym.symbol

/-- The image of `A` is central. -/
theorem central : (extension sym S).inl.range ≤ Subgroup.center (Cover sym S) :=
  SplitK2CoverPushout.central S _

/-- The lift `x̃_α(t)` of the root point `x_α(t)`. -/
abbrev rootLift (α : q.pinning.rootIndex) (t : F) : Cover sym S :=
  SplitK2CoverPushout.rootLift S sym.symbol α t

/-- The root lift lies over the root point. -/
theorem rightHom_rootLift (α : q.pinning.rootIndex) (t : F) :
    (extension sym S).rightHom (rootLift sym S α t) = rootPoint q M α t :=
  SplitK2CoverPushout.rightHom_rootLift S _ α t

/-- The map from the cover `SymbolTorusCover.Cover` of the torus. -/
abbrev torusLift : SymbolTorusCover.Cover sym p.isSplitTorus δ.bisector →* Cover sym S :=
  SplitK2CoverPushout.torusLift S sym.symbol

/-- The torus map lies over `T(F) → G(F)`. -/
theorem rightHom_torusLift (x : SymbolTorusCover.Cover sym p.isSplitTorus δ.bisector) :
    (extension sym S).rightHom (torusLift sym S x) =
      torusMap (p.derivedCoverChoice d π h)
        ((SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom x) :=
  SplitK2CoverPushout.rightHom_torusLift S _ x

/-- The torus map is injective. -/
theorem torusLift_injective : Function.Injective (torusLift sym S) :=
  SplitK2CoverPushout.torusLift_injective S _

/-! ### Unipotent subgroups -/

section Unipotent

variable {Ψ : Set q.pinning.rootIndex}

/-- The splitting of the cover over `U_Ψ(F)`, given injectivity of `St → G(F)` on `St_Ψ`. -/
abbrev unipotentSplitting
    (hinj : Set.InjOn (steinbergPoints q M)
      (steinbergRootSubgroup F (chevalleySteinbergData CD .atLeastTwo) Ψ)) :
    rootSubgroupPoints q M Ψ →* Cover sym S :=
  SplitK2CoverPushout.unipotentSplitting S sym.symbol hinj

/-- **Uniqueness of the splitting over `U_Ψ(F)`.** Every homomorphism `U_Ψ(F) → Cover sym S`
over the inclusion in `G(F)` is the splitting. -/
theorem eq_unipotentSplitting
    (hinj : Set.InjOn (steinbergPoints q M)
      (steinbergRootSubgroup F (chevalleySteinbergData CD .atLeastTwo) Ψ))
    {f : rootSubgroupPoints q M Ψ →* Cover sym S}
    (hf : ∀ u, (extension sym S).rightHom (f u) = u) :
    f = unipotentSplitting sym S hinj :=
  SplitK2CoverPushout.eq_unipotentSplitting S _ hinj sym.natCast_ne_zero sym.pow_eq_one hf

end Unipotent

/-! ### Cover topologies -/

/-- The cover topologies (`ArchimedeanSplitCover.IsCoverTopology`) of the push-out along the
symbol. -/
abbrev IsCoverTopology [TopologicalSpace A] [τ : TopologicalSpace (Cover sym S)] : Prop :=
  ArchimedeanSplitCover.IsCoverTopology sym.symbol S (τ := τ)

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
