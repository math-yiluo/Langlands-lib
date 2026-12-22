import Langlands.Ngo.Hitchin.FixedNormComparison

/-! # Evaluation of the specialized group in all frames -/

noncomputable section
universe u v w d e f
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left}

/-- Forget that the base of a frame lies in a given open. -/
def RegularTorusFrame.widen {V : Over C.left} (F : RegularTorusFrame rs π P V) :
    RegularTorusFrame ⊤ π P V where
  b := F.b
  w := F.w
  toral := F.toral
  regular := fun _ _ => trivial
  outer := F.outer

variable (X π P) (J₀ : CommGroupScheme C.left) (M : Type u) [AddCommGroup M]
  (a : Parameter X C A)

/-- Evaluation of the points of the specialized group in every frame of the
toral cover and of the outer cover along the parameter, natural in the test.
No regularity is imposed on the frames. -/
structure TorusEvaluation where
  ev : ∀ {V : Over (family X A).left}, RegularTorusFrame ⊤ π P ((Over.map a.left).obj V) →
    ((V ⟶ (centralizer X J₀ a).X) →* (Multiplicative M →* Γ(V.left, ⊤)ˣ))
  natural : ∀ {V W : Over (family X A).left}
    (F : RegularTorusFrame ⊤ π P ((Over.map a.left).obj V)) (f : W ⟶ V)
    (g : V ⟶ (centralizer X J₀ a).X) (χ : M),
    ev (F.restrict ((Over.map a.left).map f)) (f ≫ g) (Multiplicative.ofAdd χ) =
      Units.map f.left.appTop.hom.toMonoidHom (ev F g (Multiplicative.ofAdd χ))

variable {X π P J₀ M a}

namespace TorusEvaluation

variable (e : TorusEvaluation X π P J₀ M a)

/-- On regular frames the evaluation is the given regular torus chart. -/
def Extends (H : RegularTorusChart rs π P J₀ M) : Prop :=
  ∀ {V : Over (family X A).left} (F : RegularTorusFrame rs π P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X J₀ a).X), e.ev F.widen g = H.chart X a V F g

/-- Translating the frame and lift by a constant label acts on the character
in the convention of `RegularTorusChart.RespectsDeck`. -/
def RespectsDeck {Θ : Type w} [Group Θ] {I : Type d} {N : Type f} [AddCommGroup N]
    {R : RootDatum I M N} (δ : Θ →* R.Aut) {L : GroupScheme X.left}
    (Z : DeckSections P L (weylAction δ)) (α : SchemeAction L T) (hπ : α.IsInvariant π) :
    Prop :=
  ∀ {V : Over (family X A).left} (F : RegularTorusFrame ⊤ π P ((Over.map a.left).obj V))
    (q : R.weylGroup ⋊[weylAction δ] Θ) (g : V ⟶ (centralizer X J₀ a).X) (χ : M),
    e.ev (F.move Z α hπ q) g (Multiplicative.ofAdd χ) =
      e.ev F g (Multiplicative.ofAdd ((weylLift δ q).weightEquiv χ))

end TorusEvaluation

/-- Every test lies over the regular open of the whole base. -/
theorem range_subset_regularOpen_top (V : Over (family X A).left) :
    Set.range V.hom ⊆ (regularOpen X (⊤ : C.left.Opens) a : Set _) :=
  fun _ _ => trivial

namespace UnitRestriction
open MarkedModification RegularTorusFrame

variable {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {I : Type f} [Fintype I] {J K : CommGroupScheme (family X A).left}
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J) (U₀ : PowerCoordinates J K I)
  (ev : TorusEvaluation X π P J₀ M a) (χ : I → M)

local notation "p" => ν ≫ Over.hom (splitCameralCover X P π a)

section Points

variable {S : Scheme.{u}}

/-- Precomposition as a homomorphism of groups of points. -/
private def precomp (G : CommGroupScheme S) {V W : Over S} (f : W ⟶ V) :
    (V ⟶ G.X) →* (W ⟶ G.X) where
  toFun y := f ≫ y
  map_one' := MonObj.comp_one f
  map_mul' y z := MonObj.comp_mul f y z

/-- Postcomposition with a homomorphism as a homomorphism of groups of points. -/
private def postcomp {G H : CommGroupScheme S} (h : G ⟶ H) (V : Over S) :
    (V ⟶ G.X) →* (V ⟶ H.X) where
  toFun y := y ≫ (CommGroupScheme.groupHom h).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' _ _ := MonObj.mul_comp _ _ _

end Points

/-- The base change of a test to the cover, as a test over the curve. -/
private abbrev test (V : Over (family X A).left) : Over (family X A).left :=
  Over.mk (pullback.fst V.hom p ≫ V.hom)

private def testProj (V : Over (family X A).left) : test ν V ⟶ V :=
  Over.homMk (pullback.fst V.hom p) rfl

private def testLift (V : Over (family X A).left) : test ν V ⟶ Over.mk p :=
  Over.homMk (pullback.snd V.hom p) pullback.condition.symm

/-- The tautological frame on the base change of a test. -/
private def testFrame (V : Over (family X A).left) :
    RegularTorusFrame ⊤ π P ((Over.map a.left).obj (test ν V)) :=
  ofLift ν (range_subset_regularOpen_top (test ν V)) (testLift ν V)

/-- The restricted unit given by the value of one character in the
tautological frame. -/
private def coordinate (V : Over (family X A).left) (m : M) :
    (V ⟶ (centralizer X J₀ a).X) →* (V ⟶ J.X) :=
  (E.points V).symm.toMonoidHom.comp ((MonoidHom.eval (Multiplicative.ofAdd m)).comp
    ((ev.ev (testFrame ν V)).comp (precomp (centralizer X J₀ a) (testProj ν V))))

private theorem points_coordinate (V : Over (family X A).left) (m : M)
    (y : V ⟶ (centralizer X J₀ a).X) :
    E.points V (coordinate ν E ev V m y) =
      ev.ev (testFrame ν V) (testProj ν V ≫ y) (Multiplicative.ofAdd m) :=
  (E.points V).apply_symm_apply _

private def testMap {V W : Over (family X A).left} (f : W ⟶ V) : test ν W ⟶ test ν V :=
  Over.homMk ((Over.pullback p).map f).left (by
    change ((Over.pullback p).map f).left ≫ pullback.fst V.hom p ≫ V.hom =
      pullback.fst W.hom p ≫ W.hom
    rw [← Category.assoc, (RelativeIdentityComponent.overPullback_isPullback p f).w,
      Category.assoc, Over.w f])

private theorem testMap_proj {V W : Over (family X A).left} (f : W ⟶ V) :
    testMap ν f ≫ testProj ν V = testProj ν W ≫ f :=
  Over.OverMorphism.ext (RelativeIdentityComponent.overPullback_isPullback p f).w

private theorem testMap_lift {V W : Over (family X A).left} (f : W ⟶ V) :
    testMap ν f ≫ testLift ν V = testLift ν W :=
  Over.OverMorphism.ext (Over.w ((Over.pullback p).map f))

private theorem testFrame_restrict {V W : Over (family X A).left} (f : W ⟶ V) :
    (testFrame ν V).restrict ((Over.map a.left).map (testMap ν f)) = testFrame ν W := by
  unfold testFrame
  rw [← ofLift_restrict, testMap_lift]

private theorem coordinate_natural {V W : Over (family X A).left} (f : W ⟶ V) (m : M)
    (y : V ⟶ (centralizer X J₀ a).X) :
    coordinate ν E ev W m (f ≫ y) = f ≫ coordinate ν E ev V m y := by
  apply (E.points W).injective
  rw [points_coordinate, E.natural, points_coordinate]
  have h := ev.natural (testFrame ν V) (testMap ν f) (testProj ν V ≫ y) m
  rw [testFrame_restrict, ← Category.assoc, testMap_proj, Category.assoc] at h
  exact h

/-- The point of the power whose coordinates are the character values. -/
private def pointMap (V : Over (family X A).left) :
    (V ⟶ (centralizer X J₀ a).X) →* (V ⟶ K.X) :=
  ∏ i, (postcomp (U₀.single i) V).comp (coordinate ν E ev V (χ i))

private theorem pointMap_natural {V W : Over (family X A).left} (f : W ⟶ V)
    (y : V ⟶ (centralizer X J₀ a).X) :
    pointMap ν E U₀ ev χ W (f ≫ y) = f ≫ pointMap ν E U₀ ev χ V y := by
  change _ = precomp K f (pointMap ν E U₀ ev χ V y)
  simp only [pointMap, MonoidHom.finsetProd_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change coordinate ν E ev W (χ i) (f ≫ y) ≫ _ = f ≫ coordinate ν E ev V (χ i) y ≫ _
  rw [coordinate_natural, Category.assoc]

private theorem pointMap_proj (V : Over (family X A).left) (y : V ⟶ (centralizer X J₀ a).X)
    (j : I) :
    pointMap ν E U₀ ev χ V y ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom =
      coordinate ν E ev V (χ j) y := by
  change postcomp (U₀.proj j) V (pointMap ν E U₀ ev χ V y) = _
  simp only [pointMap, MonoidHom.finsetProd_apply, map_prod]
  rw [Finset.prod_eq_single j]
  · change (coordinate ν E ev V (χ j) y ≫ _) ≫ _ = _
    rw [Category.assoc, ← Grp.comp_hom_hom]
    change coordinate ν E ev V (χ j) y ≫
      (CommGroupScheme.groupHom (U₀.single j ≫ U₀.proj j)).hom.hom = _
    rw [U₀.diag]
    rfl
  · intro i _ hi
    change (coordinate ν E ev V (χ i) y ≫ _) ≫ _ = _
    rw [Category.assoc, ← Grp.comp_hom_hom]
    change coordinate ν E ev V (χ i) y ≫
      (CommGroupScheme.groupHom (U₀.single i ≫ U₀.proj j)).hom.hom = _
    rw [U₀.offDiag i j hi]
    exact congrArg Additive.toMul (map_zero (evalPoint (H := J) (coordinate ν E ev V (χ i) y)))
  · simp

/-- The homomorphism from the specialized group to the power of restricted
units whose coordinates evaluate the given characters on the tautological
frame of the cover. -/
def evaluationMap : centralizer X J₀ a ⟶ K :=
  Additive.ofMul (homOfPoints (fun V => pointMap ν E U₀ ev χ V)
    (fun f y => pointMap_natural ν E U₀ ev χ f y))

/-- On every lift of every test, the coordinates of the image are the
evaluations of the chosen characters in the frame given by the lift. -/
theorem sheetValue_evaluationMap {V : Over (family X A).left} {l : V.left ⟶ Z}
    (hl : l ≫ p = V.hom) (y : V ⟶ (centralizer X J₀ a).X) (i : I) :
    E.sheetValue (sheet hl)
      ((y ≫ (CommGroupScheme.groupHom (E.evaluationMap ν U₀ ev χ)).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
    ev.ev (ofLift ν (range_subset_regularOpen_top V) (Over.homMk l hl)) y
      (Multiplicative.ofAdd (χ i)) := by
  have hy : y ≫ (CommGroupScheme.groupHom (E.evaluationMap ν U₀ ev χ)).hom.hom =
      pointMap ν E U₀ ev χ V y :=
    comp_homOfPoints _ (fun f y => pointMap_natural ν E U₀ ev χ f y) V y
  rw [hy, pointMap_proj]
  let s : V ⟶ test ν V := Over.homMk (sheet hl) (sheet_fst_assoc hl _)
  have hp : s ≫ testProj ν V = 𝟙 V := Over.OverMorphism.ext (sheet_fst hl)
  have hs : s ≫ testLift ν V = Over.homMk l hl := Over.OverMorphism.ext (sheet_snd hl)
  simp only [sheetValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, points_coordinate]
  have hn := ev.natural (testFrame ν V) s (testProj ν V ≫ y) (χ i)
  rw [← Category.assoc, hp, Category.id_comp] at hn
  have hf : (testFrame ν V).restrict ((Over.map a.left).map s) =
      ofLift ν (range_subset_regularOpen_top V) (Over.homMk l hl) := by
    unfold testFrame
    rw [← ofLift_restrict, hs]
  rw [hf] at hn
  exact hn.symm

/-- The map with the coordinates given by the coordinate characters of the
basis is the given chart on every regular lift. -/
theorem isChartMap_evaluationMap {Λ : Type d} {N : Type e} [AddCommGroup N]
    {R : RootDatum Λ M N} (b : Module.Basis I ℤ N) (T₀ : RegularTorusChart rs π P J₀ M)
    (h : ev.Extends T₀) :
    E.IsChartMap (R := R) ν U₀ b T₀
      (E.evaluationMap ν U₀ ev fun i => R.toPerfPair.symm (b.coord i)) := by
  intro V hr l y i
  rw [sheetValue_evaluationMap]
  exact DFunLike.congr_fun (h (ofLift ν hr l) y) _

section Fixed
variable {Θ : Type w} [Group Θ] {Λ : Type d} {N : Type e} [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : Θ →* R.Aut) {H : GroupScheme X.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  {G : Type v} [Group G]
  (iG : G →* SemidirectProduct R.weylGroup Θ (weylAction δ))
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (b : Module.Basis I ℤ N)

/-- The coordinate characters of the basis, transported by the cameral
action, are the coordinate characters of the transformed basis. -/
private theorem weightEquiv_coord (q : SemidirectProduct R.weylGroup Θ (weylAction δ)) (i : I) :
    (weylLift δ q).weightEquiv
        (∑ j, b.repr (cameralRepresentation δ q (b j)) i • R.toPerfPair.symm (b.coord j)) =
      R.toPerfPair.symm (b.coord i) := by
  apply R.toPerfPair.injective
  apply LinearMap.ext
  intro n
  have h := cameralRepresentation_dual δ q⁻¹
    (∑ j, b.repr (cameralRepresentation δ q (b j)) i • R.toPerfPair.symm (b.coord j)) n
  rw [inv_inv] at h
  rw [← h, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
  have hn : b.repr n i = b.repr (cameralRepresentation δ q (cameralRepresentation δ q⁻¹ n)) i := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hn]
  conv_rhs => rw [← b.sum_repr (cameralRepresentation δ q⁻¹ n)]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- On a lift, each coordinate of a translate under the induced action is a
product of powers of the coordinates on the translated sheet. -/
private theorem sheetValue_induced (ρ : Representation ℤ G N) {V : Over (family X A).left}
    {l : V.left ⟶ Z} (hl : l ≫ p = V.hom) (z : V ⟶ K.X) (g : G) (i : I) :
    E.sheetValue (sheet hl) ((z ≫ (CommGroupScheme.groupHom
      (E.inducedAction σ U₀ b ρ g).asHom).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
    ∏ j, E.sheetValue (deckSheet σ hl g) (z ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom) ^
      (b.repr (ρ g (b j)) i) := by
  rw [← comp_groupHom_comp]
  change E.sheetValue (sheet hl) (z ≫ (CommGroupScheme.groupHom
    (U₀.matrix b (ρ g) (E.deckAction σ g).asHom ≫ U₀.proj i)).hom.hom) = _
  rw [PowerCoordinates.matrix, PowerCoordinates.assemble, Preadditive.sum_comp,
    comp_groupHom_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, U₀.column_proj, comp_groupHom_comp, comp_groupHom_comp,
    comp_groupHom_zsmul, show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl,
    Category.comp_id, map_zpow, E.sheetValue_deck]

include hσ in
/-- The map given by the coordinate characters is invariant under the
induced action when the evaluation respects the deck translations. -/
theorem evaluationMap_act (hev : ev.RespectsDeck δ F α hπ) (g : G) :
    E.evaluationMap ν U₀ ev (fun i => R.toPerfPair.symm (b.coord i)) ≫
      (E.inducedAction σ U₀ b ((cameralRepresentation δ).comp iG) g).asHom =
    E.evaluationMap ν U₀ ev (fun i => R.toPerfPair.symm (b.coord i)) := by
  apply CommGroupScheme.hom_ext_points
  intro V y
  apply E.power_sheet_ext U₀
  intro W t l i
  have hl : l.left ≫ p = W.hom := Over.w l
  have hl' : (l.left ≫ (σ g⁻¹).asIso.hom.left) ≫ p = W.hom := by
    rw [Category.assoc, show (σ g⁻¹).asIso.hom.left ≫ p = p from Over.w _, hl]
  have hm := ofLift_move ν (range_subset_regularOpen_top W) (Over.homMk l.left hl) F α hπ
    (Over.homMk (l.left ≫ (σ g⁻¹).asIso.hom.left) hl') (iG g) (by
      change (l.left ≫ (σ g⁻¹).asIso.hom.left) ≫ ν = l.left ≫ ν ≫ _
      rw [Category.assoc, hσ, map_inv])
  have hj (j : I) : E.sheetValue (deckSheet σ hl g)
      (((t ≫ y) ≫ (CommGroupScheme.groupHom
        (E.evaluationMap ν U₀ ev fun i => R.toPerfPair.symm (b.coord i))).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj j)).hom.hom) =
      ev.ev (ofLift ν (range_subset_regularOpen_top W)
          (Over.homMk (l.left ≫ (σ g⁻¹).asIso.hom.left) hl')) (t ≫ y)
        (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord j))) :=
    sheetValue_evaluationMap ν E U₀ ev _ hl' (t ≫ y) j
  have hp (φ : Multiplicative M →* Γ(W.left, ⊤)ˣ) :
      ∏ j, φ (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord j))) ^
          (b.repr (cameralRepresentation δ (iG g) (b j)) i) =
        φ (Multiplicative.ofAdd (∑ j, b.repr (cameralRepresentation δ (iG g) (b j)) i •
          R.toPerfPair.symm (b.coord j))) := by
    rw [ofAdd_sum, map_prod]
    simp only [ofAdd_zsmul, map_zpow]
  change E.sheetValue (sheet hl) _ = E.sheetValue (sheet hl) _
  rw [← Category.assoc t y, ← Category.assoc t y, comp_groupHom_comp, sheetValue_evaluationMap,
    sheetValue_induced]
  simp only [hj, MonoidHom.comp_apply]
  rw [hm, hp, hev, weightEquiv_coord]

end Fixed

end UnitRestriction
end Langlands.Ngo.Hitchin
