import Langlands.GroupScheme.SimplyConnected.DerivedCoverBigCell
import Langlands.Covering.BrylinskiDeligne.LocalSplitCover
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Langlands.BruhatTits.RationalPoints.AdditiveSmoothAnnihilation

/-! # The big cell of `G(F)` in the root points of the Steinberg group

Let `F` be a topological field whose unit group is open, let `p` be a split pinning of a connected
reductive group `G` over `F` with simply connected derived cover `C`, based pinning `q` of `C` and
Chevalley model `M`, and fix enumerations `neg`, `pos` of the negative and the positive roots of
`C`.

* `bigCellPoint q M neg pos`: the map
  `F^m × T(F) × F^n → G(F)`, `(a, t, b) ↦ (∏ᵣ x_{neg r}(a r)) · t · (∏ᵣ x_{pos r}(b r))`, where
  `x_α(c) = rootPoint q M α c` is the image of the root generator of the full Steinberg group and
  the products are taken in increasing order of `r`.
* `isOpenEmbedding_bigCellPoint`: this map is an open embedding for the topologies of rational
  points (`pointTopology`, `torusPointTopology`).

The proof identifies the map with the map on `F`-points of the scheme-level big cell
`SplitPinning.DerivedCoverPinning.cellMap`, which is an open immersion
(`SplitPinning.DerivedCoverPinning.isOpenImmersion_cellMap`), and open immersions give open
embeddings on points (`isOpenEmbedding_rationalSchemePointMap`). The root point
`x_α(c)` is the Chevalley root parametrization of `C` evaluated at `ε_α c`, where `ε_α = ±1` is
the integral sign of the root (`pinnedSteinbergRoot_eq_rationalPoint`); the signs are absorbed by
a homeomorphism of `F^m × T(F) × F^n`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
  Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitReductiveCoverAssembly Langlands.BruhatTits.RationalPoints
  Langlands.GroupScheme.SplitPinning.DerivedCoverPinning

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### Points of vector groups -/

section VectorPoints

variable (F : Type u) [Field F]

/-- The `F`-point of the vector group `𝔾ₐʳ` with coordinates `a`. -/
def vecPoint (r : ℕ) (a : Fin r → F) :
    RationalPoint F (VectorGroup.groupScheme (CommRingCat.of F) r).X :=
  (VectorCoordinates.rationalCoordinates F r).symm (Multiplicative.ofAdd a)

variable {F}

theorem coordinates_vecPoint {r : ℕ} (a : Fin r → F) :
    (VectorGroup.coordinates (CommRingCat.of F) r _ (vecPoint F r a)).toAdd =
      fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).inv (a i) := by
  funext i
  have h := congrArg (fun z => z.toAdd i)
    ((VectorCoordinates.rationalCoordinates F r).apply_symm_apply (Multiplicative.ofAdd a))
  simp only [VectorCoordinates.rationalCoordinates_apply, toAdd_ofAdd] at h
  rw [VectorGroup.coordinates_apply, ← h]
  simp only [vecPoint, Iso.hom_inv_id_apply]

theorem rationalCoordinates_vecPoint {r : ℕ} (a : Fin r → F) :
    VectorCoordinates.rationalCoordinates F r (vecPoint F r a) = Multiplicative.ofAdd a :=
  (VectorCoordinates.rationalCoordinates F r).apply_symm_apply _

theorem vecPoint_rationalCoordinates {r : ℕ}
    (z : RationalPoint F (VectorGroup.groupScheme (CommRingCat.of F) r).X) :
    vecPoint F r (VectorCoordinates.rationalCoordinates F r z).toAdd = z := by
  rw [vecPoint, ofAdd_toAdd]
  exact (VectorCoordinates.rationalCoordinates F r).symm_apply_apply z

local instance vectorGroup_isAffine (r : ℕ) :
    IsAffine (VectorGroup.groupScheme (CommRingCat.of F) r).X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin r) F))))

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem continuous_vecPoint (r : ℕ) :
    Continuous[_, rationalSchemeTopology F _] (vecPoint F r) := by
  rw [← rationalPointTopology_eq_rationalSchemeTopology]
  let : TopologicalSpace
      (rationalPoints (VectorGroup.groupScheme (CommRingCat.of F) r)) :=
    rationalPointTopology F _
  exact (VectorCoordinates.rationalCoordinatesHomeomorph F r).symm.continuous.comp
    continuous_ofAdd

theorem continuous_rationalCoordinates (r : ℕ) :
    Continuous[rationalSchemeTopology F _, _]
      (fun z : RationalPoint F (VectorGroup.groupScheme (CommRingCat.of F) r).X =>
        (VectorCoordinates.rationalCoordinates F r z).toAdd) := by
  rw [← rationalPointTopology_eq_rationalSchemeTopology]
  let : TopologicalSpace
      (rationalPoints (VectorGroup.groupScheme (CommRingCat.of F) r)) :=
    rationalPointTopology F _
  exact continuous_toAdd.comp (VectorCoordinates.rationalCoordinatesHomeomorph F r).continuous

end VectorPoints

/-! ### Points of the cell -/

section CellPoints

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))} {m n : ℕ}

/-- The `F`-point of the cell `𝔾ₐᵐ × T × 𝔾ₐⁿ` with the given coordinates. -/
def cellPointEquiv :
    (Fin m → F) × RationalPoint F T.X × (Fin n → F) ≃ RationalPoint F (cellObj F T m n) where
  toFun x := lift (lift (vecPoint F m x.1) x.2.1) (vecPoint F n x.2.2)
  invFun z := ((VectorCoordinates.rationalCoordinates F m (z ≫ fst _ _ ≫ fst _ _)).toAdd,
    z ≫ fst _ _ ≫ snd _ _, (VectorCoordinates.rationalCoordinates F n (z ≫ snd _ _)).toAdd)
  left_inv x := by
    simp only [lift_fst_assoc, lift_fst, lift_snd, rationalCoordinates_vecPoint, toAdd_ofAdd]
  right_inv z := by
    simp only [vecPoint_rationalCoordinates]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (lift_snd _ _)
    rw [lift_fst]
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc])
      (by rw [lift_snd, Category.assoc])

theorem cellNeg_cellPointEquiv (x : (Fin m → F) × RationalPoint F T.X × (Fin n → F)) :
    cellNeg (cellPointEquiv x) = fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).inv (x.1 i) := by
  simp only [cellNeg, cellPointEquiv, Equiv.coe_fn_mk, lift_fst_assoc, lift_fst,
    coordinates_vecPoint]

theorem cellPos_cellPointEquiv (x : (Fin m → F) × RationalPoint F T.X × (Fin n → F)) :
    cellPos (cellPointEquiv x) = fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).inv (x.2.2 i) := by
  simp only [cellPos, cellPointEquiv, Equiv.coe_fn_mk, lift_snd, coordinates_vecPoint]

theorem cellTorus_cellPointEquiv (x : (Fin m → F) × RationalPoint F T.X × (Fin n → F)) :
    cellTorus (cellPointEquiv x) = x.2.1 := by
  simp only [cellTorus, cellPointEquiv, Equiv.coe_fn_mk, lift_fst_assoc, lift_snd]

variable [TopologicalSpace F] [IsTopologicalRing F] [IsOpenUnits F]

/-- The cell point with given coordinates depends continuously on the coordinates. -/
theorem continuous_cellPointEquiv :
    letI := rationalSchemeTopology F T.X
    Continuous[_, rationalSchemeTopology F _]
      (cellPointEquiv (F := F) (T := T) (m := m) (n := n)) := by
  let := rationalSchemeTopology F T.X
  let := rationalSchemeTopology F (VectorGroup.groupScheme (CommRingCat.of F) m).X
  let := rationalSchemeTopology F (VectorGroup.groupScheme (CommRingCat.of F) n).X
  let := rationalSchemeTopology F
    ((VectorGroup.groupScheme (CommRingCat.of F) m).X ⊗ T.X)
  let := rationalSchemeTopology F (cellObj F T m n)
  have h1 : Continuous (fun q : RationalPoint F (VectorGroup.groupScheme (CommRingCat.of F) m).X ×
      RationalPoint F T.X => lift q.1 q.2) :=
    continuous_rationalSchemePointPair F _ _
  have h2 : Continuous (fun q : RationalPoint F
      ((VectorGroup.groupScheme (CommRingCat.of F) m).X ⊗ T.X) ×
      RationalPoint F (VectorGroup.groupScheme (CommRingCat.of F) n).X => lift q.1 q.2) :=
    continuous_rationalSchemePointPair F _ _
  have he : (cellPointEquiv (F := F) (T := T) (m := m) (n := n) :
      (Fin m → F) × RationalPoint F T.X × (Fin n → F) → RationalPoint F (cellObj F T m n)) =
      (fun q => lift q.1 q.2) ∘ (fun x : (Fin m → F) × RationalPoint F T.X × (Fin n → F) =>
        ((fun q => lift q.1 q.2) (vecPoint F m x.1, x.2.1), vecPoint F n x.2.2)) := rfl
  rw [he]
  refine h2.comp ((h1.comp (((continuous_vecPoint m).comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_vecPoint n).comp (continuous_snd.comp continuous_snd)))

/-- The coordinates of a cell point depend continuously on the point. -/
theorem continuous_cellPointEquiv_symm :
    letI := rationalSchemeTopology F T.X
    Continuous[rationalSchemeTopology F _, _]
      (cellPointEquiv (F := F) (T := T) (m := m) (n := n)).symm := by
  let := rationalSchemeTopology F T.X
  let := rationalSchemeTopology F (VectorGroup.groupScheme (CommRingCat.of F) m).X
  let := rationalSchemeTopology F (VectorGroup.groupScheme (CommRingCat.of F) n).X
  let := rationalSchemeTopology F (cellObj F T m n)
  have hm : Continuous (fun z : RationalPoint F (cellObj F T m n) => z ≫ fst _ _ ≫ fst _ _) :=
    continuous_rationalSchemePointMap F _
  have ht : Continuous (fun z : RationalPoint F (cellObj F T m n) => z ≫ fst _ _ ≫ snd _ _) :=
    continuous_rationalSchemePointMap F _
  have hn : Continuous (fun z : RationalPoint F (cellObj F T m n) => z ≫ snd _ _) :=
    continuous_rationalSchemePointMap F _
  exact ((continuous_rationalCoordinates m).comp hm).prodMk
    (ht.prodMk ((continuous_rationalCoordinates n).comp hn))

/-- The coordinates of the cell as a homeomorphism for the topologies of points. -/
def cellPointHomeomorph :
    letI := rationalSchemeTopology F T.X
    letI := rationalSchemeTopology F (cellObj F T m n)
    (Fin m → F) × RationalPoint F T.X × (Fin n → F) ≃ₜ RationalPoint F (cellObj F T m n) :=
  letI := rationalSchemeTopology F T.X
  letI := rationalSchemeTopology F (cellObj F T m n)
  { cellPointEquiv with
    continuous_toFun := continuous_cellPointEquiv
    continuous_invFun := continuous_cellPointEquiv_symm }

theorem cellPointHomeomorph_apply (x : (Fin m → F) × RationalPoint F T.X × (Fin n → F)) :
    cellPointHomeomorph x = cellPointEquiv x := rfl

end CellPoints

/-! ### Rescaling coordinates by signs -/

section Signs

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {X : Type*}
  [TopologicalSpace X] {m n : ℕ}

/-- Multiplication of the outer coordinates by fixed scalars. -/
def signScale {F : Type u} [Field F] {X : Type*} {m n : ℕ} (ε : Fin m → F) (ε' : Fin n → F)
    (x : (Fin m → F) × X × (Fin n → F)) : (Fin m → F) × X × (Fin n → F) :=
  (fun r => ε r * x.1 r, x.2.1, fun r => ε' r * x.2.2 r)

theorem signScale_signScale {F : Type u} [Field F] {X : Type*} {m n : ℕ} {ε : Fin m → F}
    {ε' : Fin n → F} (hε : ∀ r, ε r * ε r = 1) (hε' : ∀ r, ε' r * ε' r = 1)
    (x : (Fin m → F) × X × (Fin n → F)) : signScale ε ε' (signScale ε ε' x) = x := by
  simp only [signScale, ← mul_assoc, hε, hε', one_mul]

theorem continuous_signScale (ε : Fin m → F) (ε' : Fin n → F) :
    Continuous (signScale (X := X) ε ε') := by
  unfold signScale
  fun_prop

/-- Multiplication of the outer coordinates by fixed square roots of `1`, an involutive
homeomorphism of `F^m × X × F^n`. -/
def signHomeomorph (ε : Fin m → F) (ε' : Fin n → F) (hε : ∀ r, ε r * ε r = 1)
    (hε' : ∀ r, ε' r * ε' r = 1) : (Fin m → F) × X × (Fin n → F) ≃ₜ (Fin m → F) × X × (Fin n → F)
    where
  toFun := signScale ε ε'
  invFun := signScale ε ε'
  left_inv := signScale_signScale hε hε'
  right_inv := signScale_signScale hε hε'
  continuous_toFun := continuous_signScale ε ε'
  continuous_invFun := continuous_signScale ε ε'

end Signs

/-! ### The big cell of `G(F)` -/

section BigCell

variable {F : Type u} [Field F] {G D C : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup F) {m n : ℕ}
  (neg : Fin m ≃ {a // ¬ q.pinning.base.IsPos a}) (pos : Fin n ≃ {a // q.pinning.base.IsPos a})

local notation "coverChoice" => p.derivedCoverChoice d π h

variable {q} in
/-- The integral sign `ε_α = ±1` relating the root point `x_α` to the Chevalley root
parametrization of the cover. -/
abbrev rootSign (CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base)
    (a : q.pinning.rootIndex) : F :=
  ((CD.toChevalleyData.steinbergSign a : ℤ) : F)

theorem rootSign_mul_self (a : q.pinning.rootIndex) :
    rootSign (F := F) CD a * rootSign CD a = 1 := by
  rw [rootSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The root point `x_α(t)` of `G(F)` is the root map `rootMap` of the cover evaluated at
`ε_α t`. -/
theorem rootPoint_eq_cellRootPoint (a : q.pinning.rootIndex) (t : F) :
    rootPoint q M a t = LocalSplitCell.rootPoint (q.rootMap M a) (Over.mk (𝟙 _))
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv (rootSign CD a * t)) := by
  rw [rootPoint, steinbergPoints_apply, pinnedFullSteinbergProjection_rootGenerator,
    pinnedSteinbergRoot_eq_rationalPoint]
  simp only [SplitPinning.RootParametrization.rationalPoint,
    SplitPinning.RootParametrization.point, LocalSplitCell.rootPoint, rootMap, Grp.comp_hom_hom]
  change (VectorGroup.scalarPoint (CommRingCat.of F) (Over.mk (𝟙 _)) _ ≫
    (q.pinning.chevalleyRootParametrization M a).hom.hom.hom) ≫ (π ≫ d).hom.hom = _
  rw [Grp.comp_hom_hom, Category.assoc]


/-- **The big-cell map of `G(F)`**:
`(a, t, b) ↦ (∏ᵣ x_{neg r}(a r)) · t · (∏ᵣ x_{pos r}(b r))`, products in increasing order. -/
def bigCellPoint (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin n → F)) :
    rationalPoints G :=
  (List.ofFn fun r => rootPoint q M (neg r) (x.1 r)).prod * torusMap (coverChoice) x.2.1 *
    (List.ofFn fun r => rootPoint q M (pos r) (x.2.2 r)).prod

/-- The big-cell map of `G(F)` is the map on points of the scheme-level big cell, after the
rescaling of the coordinates by the root signs. -/
theorem bigCellPoint_eq (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin n → F)) :
    bigCellPoint q M neg pos x =
      cellPointEquiv (signScale (fun r => rootSign CD (neg r : q.pinning.rootIndex))
        (fun r => rootSign CD (pos r : q.pinning.rootIndex)) x) ≫ q.cellMap M neg pos := by
  rw [cellMap, MonObj.comp_mul, MonObj.comp_mul, LocalSplitCell.comp_orderedProduct,
    LocalSplitCell.comp_orderedProduct, ← Category.assoc, ← cellNeg_comp, ← cellPos_comp,
    ← cellTorus_comp, Category.comp_id,
    cellNeg_cellPointEquiv, cellPos_cellPointEquiv, cellTorus_cellPointEquiv]
  simp only [bigCellPoint, LocalSplitCell.orderedProduct, rootPoint_eq_cellRootPoint]
  rfl

/-- **The big cell of `G(F)` is open.** For a topological field `F` with open unit group, the
big-cell map `F^m × T(F) × F^n → G(F)` is an open embedding for the topologies of rational
points. -/
theorem isOpenEmbedding_bigCellPoint [TopologicalSpace F] [IsTopologicalRing F]
    [IsOpenUnits F] :
    letI := LocalSplitCover.pointTopology G
    letI := LocalSplitCover.torusPointTopology p
    IsOpenEmbedding (bigCellPoint q M neg pos) := by
  have e1 : LocalSplitCover.pointTopology G = rationalSchemeTopology F G.X := by
    have := isAffine_of_isAffineHom G.X.hom
    exact rationalPointTopology_eq_rationalSchemeTopology F G.X
  have e2 : LocalSplitCover.torusPointTopology p =
      rationalSchemeTopology F p.torus.toGrp.X := by
    have := TorusSymbol.isAffine_left p.isSplitTorus
    exact rationalPointTopology_eq_rationalSchemeTopology F _
  rw [e1, e2]
  let := rationalSchemeTopology F G.X
  let := rationalSchemeTopology F p.torus.toGrp.X
  let := rationalSchemeTopology F (cellObj F p.torus m n)
  have := q.isOpenImmersion_cellMap M neg pos
  have hf : bigCellPoint q M neg pos =
      (fun z => z ≫ q.cellMap M neg pos) ∘ cellPointHomeomorph ∘
        signHomeomorph (X := rationalPoints p.torus.toGrp)
          (fun r => rootSign CD (neg r : q.pinning.rootIndex))
          (fun r => rootSign CD (pos r : q.pinning.rootIndex)) (fun r => rootSign_mul_self q _)
          (fun r => rootSign_mul_self q _) :=
    funext (bigCellPoint_eq q M neg pos)
  rw [hf]
  exact (isOpenEmbedding_rationalSchemePointMap F _).comp
    (cellPointHomeomorph.isOpenEmbedding.comp (Homeomorph.isOpenEmbedding _))

end BigCell

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
