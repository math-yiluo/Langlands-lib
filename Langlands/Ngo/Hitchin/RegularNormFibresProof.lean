import Langlands.Ngo.Hitchin.RegularNormFibres
import Langlands.Ngo.Hitchin.UnitInterpolation
import Langlands.Ngo.Hitchin.RegularFixedIso
import Langlands.Ngo.Hitchin.FixedTorusSections
import Langlands.Ngo.Hitchin.ComponentNeutralNorm
import Langlands.GroupScheme.Reductive.ReductiveFibreIrreducibility
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting

/-! # Splitting the norm by extension from a single sheet -/

noncomputable section
universe u v w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeIdentityComponent
set_option autoImplicit false
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MarkedModification

namespace UnitRestriction

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K W : CommGroupScheme Y}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I] {N : Type e} [AddCommGroup N]
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
  (Q : PowerCoordinates K W G)
  {O : Y.Opens} [Etale (p ∣_ O)] [IsSeparated p]
  (ht : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x y : Spec (.of Ω) ⟶ Z),
    x ≫ p = y ≫ p → Set.range (x ≫ p) ⊆ (O : Set Y) → ∃! g : G, y = x ≫ (σ g).asIso.hom.left)

include ht in
/-- Over a test object `V` lying over the open `O`, with a chosen lift `l` of `V` to the
cover, every point of the fixed group lifts through the norm. The lift is obtained by
restricting each coordinate to the sheet of `l` in `V ×_Y Z` and extending its unit by one
on the complementary open and closed part. -/
theorem fixedNorm_lift {V : Over Y} (hr : Set.range V.hom ⊆ (O : Set Y))
    (l : V ⟶ Over.mk p) (x : V ⟶ (Q.fixedGroup (E.inducedAction σ D b ρ)).X) :
    ∃ z : V ⟶ K.X,
      z ≫ (CommGroupScheme.groupHom (Q.fixedNorm (E.inducedAction σ D b ρ))).hom.hom = x := by
  let a := E.inducedAction σ D b ρ
  let inc := Q.fixedInclusion a
  let w := x ≫ (CommGroupScheme.groupHom inc).hom.hom
  have : Mono (CommGroupScheme.groupHom inc).hom.hom :=
    inferInstanceAs (Mono (kernelι (CommGroupScheme.groupHom (Q.coboundary a))).hom.hom)
  have htr : DeckTransitive σ O := fun Ω _ _ y y' h r => (ht Ω y y' h r).exists
  have : Etale (pullback.fst V.hom p) :=
    PointedSmoothLocus.etale_of_range (IsPullback.of_hasPullback _ _).flip O hr
  have hl : l.left ≫ p = V.hom := Over.w l
  have : IsOpenImmersion (sheet hl) := sheet_open hl
  have : IsClosedImmersion (sheet hl ≫ pullback.fst V.hom p) := by
    rw [sheet_fst]
    infer_instance
  have : IsClosedImmersion (sheet hl) :=
    IsClosedImmersion.of_comp _ (pullback.fst V.hom p)
  have hd := deckSheet_disjoint σ hl (by
    intro Ω _ _ c g hg
    have h : Set.range ((c ≫ l.left) ≫ p) ⊆ (O : Set Y) := by
      rw [Category.assoc, hl]
      rintro _ ⟨z, rfl⟩
      exact hr ⟨c z, rfl⟩
    exact (ht Ω (c ≫ l.left) (c ≫ l.left) rfl h).unique hg.symm (by simp))
  let u (i : I) := E.sheetValue (sheet hl) (D.pointsEquiv V w i)
  have hunit (i : I) : ∃ y : V ⟶ J.X,
      ExtendsByOne (sheet hl) (u i) (E.points V y) := by
    obtain ⟨s, hs⟩ := ExtendsByOne.exists_of_section (sheet hl) _
      (sheet_fst hl) (u i)
    refine ⟨(E.points V).symm (hs.isUnit (u i).isUnit).unit, ?_⟩
    rw [MulEquiv.apply_symm_apply]
    exact hs
  choose y hy using hunit
  let z := (D.pointsEquiv V).symm y
  have hz (i : I) : z ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom = y i :=
    congrFun ((D.pointsEquiv V).apply_symm_apply y) i
  refine ⟨z, ?_⟩
  apply (cancel_mono (CommGroupScheme.groupHom inc).hom.hom).mp
  apply E.fixed_ext σ D b ρ htr hr l
  · exact (Q.fixed_points a _).mp ⟨_, rfl⟩
  · exact (Q.fixed_points a _).mp ⟨x, rfl⟩
  intro i
  rw [← comp_groupHom_comp z _ inc, show inc = Q.fixedInclusion (E.inducedAction σ D b ρ) from rfl,
    Q.fixedNorm_inclusion, ← comp_groupHom_comp z, Preadditive.sum_comp, comp_groupHom_sum, map_prod]
  rw [Finset.prod_eq_single 1]
  · rw [map_one, show (1 : CategoryTheory.End K).asHom = 𝟙 _ from rfl, Category.id_comp, hz]
    exact Units.ext (hy i).on_image
  · intro g _ hg
    rw [comp_groupHom_comp, E.sheetValue_inducedAction σ D b ρ]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [hz]
    have he : E.sheetValue (deckSheet σ hl g) (y j) = 1 := by
      apply Units.ext
      apply (hy j).off_image
      simpa only [deckSheet_one] using hd g hg
    rw [he, one_zpow]
  · simp

/-- A retract of a connected scheme over `Y` is connected. -/
private theorem connected_retract {V T : Over Y} [ConnectedSpace V.left]
    (i : T ⟶ V) (r : V ⟶ T) (h : i ≫ r = 𝟙 T) : ConnectedSpace T.left := by
  have hs : Function.Surjective r.left := by
    intro t
    refine ⟨i.left t, ?_⟩
    change (i ≫ r).left t = t
    rw [h, Over.id_left]
    rfl
  exact hs.connectedSpace r.left.continuous

/-- Let `f : A ⟶ B` be a homomorphism of group schemes and `s : B × T ⟶ A` a map whose
composite with `f` is the first projection. If `A × T` is connected, then so are `B × T`
and `(ker f) × T`: both are retracts of `A × T` over `T`. -/
private theorem connected_products_of_section {A B : GroupScheme Y} (f : A ⟶ B)
    (T : Over Y) [ConnectedSpace (A.X ⨯ T).left]
    (s : B.X ⨯ T ⟶ A.X) (hs : s ≫ f.hom.hom = prod.fst) :
    ConnectedSpace (B.X ⨯ T).left ∧ ConnectedSpace ((GroupScheme.kernel f).X ⨯ T).left := by
  constructor
  · apply connected_retract (prod.lift s prod.snd)
      (prod.lift (prod.fst ≫ f.hom.hom) prod.snd)
    ext <;> simp [hs]
  let V := A.X ⨯ T
  let a : V ⟶ A.X := prod.fst
  let p : V ⟶ T := prod.snd
  let b : V ⟶ A.X := prod.lift (a ≫ f.hom.hom) p ≫ s
  let c : V ⟶ A.X := prod.lift 1 p ≫ s
  have hb : b ≫ f.hom.hom = a ≫ f.hom.hom := by simp only [b, Category.assoc, hs, prod.lift_fst]
  have hc : c ≫ f.hom.hom = 1 := by simp only [c, Category.assoc, hs, prod.lift_fst]
  let k := (kernelPointsEquiv f V).symm ⟨c * b⁻¹ * a, by
    change (c * b⁻¹ * a) ≫ f.hom.hom = 1
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hc, hb, one_mul, inv_mul_cancel]⟩
  have hk : k ≫ (kernelι f).hom.hom = c * b⁻¹ * a :=
    congrArg Subtype.val ((kernelPointsEquiv f V).apply_symm_apply _)
  let U := (GroupScheme.kernel f).X ⨯ T
  let j : U ⟶ V := prod.lift (prod.fst ≫ (kernelι f).hom.hom) prod.snd
  have hj : j ≫ a = prod.fst ≫ (kernelι f).hom.hom := prod.lift_fst _ _
  have hjf : (j ≫ a) ≫ f.hom.hom = 1 := by
    rw [hj]
    exact (kernelPointsEquiv f U prod.fst).property
  have hjb : j ≫ b = j ≫ c := by
    unfold b c
    rw [← Category.assoc, ← Category.assoc j, prod.comp_lift, prod.comp_lift,
      ← Category.assoc, hjf, MonObj.comp_one]
  apply connected_retract j (prod.lift k p)
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, Category.id_comp]
    apply (cancel_mono (kernelι f).hom.hom).mp
    rw [Category.assoc, hk, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hjb, mul_inv_cancel,
      one_mul, hj]
  · rw [Category.assoc, prod.lift_snd, Category.id_comp]
    exact prod.lift_snd _ _

/-- The fibre-product form of `connected_products_of_section` when the underlying space
of `T` is a single point and the source is geometrically connected. -/
private theorem connected_pullbacks_of_section {A B : GroupScheme Y} (f : A ⟶ B)
    [GeometricallyConnected A.X.hom] (T : Over Y) [Subsingleton T.left] [Nonempty T.left]
    (s : B.X ⨯ T ⟶ A.X) (hs : s ≫ f.hom.hom = prod.fst) :
    ConnectedSpace ↥(pullback B.X.hom T.hom) ∧
      ConnectedSpace ↥(pullback (GroupScheme.kernel f).X.hom T.hom) := by
  have : ConnectedSpace ↥(pullback A.X.hom T.hom) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd _ _)
  let i := Over.prodLeftIsoPullback A.X T
  have : ConnectedSpace (A.X ⨯ T).left := i.inv.surjective.connectedSpace i.inv.continuous
  obtain ⟨h₁,h₂⟩ := connected_products_of_section f T s hs
  let j := Over.prodLeftIsoPullback B.X T
  let k := Over.prodLeftIsoPullback (GroupScheme.kernel f).X T
  exact ⟨j.hom.surjective.connectedSpace j.hom.continuous,
    k.hom.surjective.connectedSpace k.hom.continuous⟩

include ht in
/-- At a point of the open where the cover is étale and the deck action is simply transitive
on geometric fibres, the residue fibres of the fixed group and of the kernel of the norm
are connected. -/
theorem connected_regular_norm [LocallyOfFiniteType p] [Surjective p] [Smooth J.X.hom]
    [GeometricallyConnected J.X.hom] (y : Y) (hy : y ∈ O) :
    ConnectedSpace (residueFiber (Q.fixedGroup (E.inducedAction σ D b ρ)).toGrp y).X.left ∧
    ConnectedSpace (residueFiber (Q.normKernel (E.inducedAction σ D b ρ)).toGrp y).X.left := by
  let a := E.inducedAction σ D b ρ
  let f := CommGroupScheme.groupHom (Q.fixedNorm a)
  let T := Over.mk (geometricPoint Y y)
  have : Subsingleton T.left := inferInstanceAs
    (Subsingleton ↥(Spec (.of (AlgebraicClosure (Y.residueField y)))))
  have : Nonempty T.left := inferInstanceAs
    (Nonempty ↥(Spec (.of (AlgebraicClosure (Y.residueField y)))))
  let V := (Q.fixedGroup a).X ⨯ T
  obtain ⟨l, hl⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective p (geometricPoint Y y)
  let u : V ⟶ T := prod.snd
  have hr : Set.range V.hom ⊆ (O : Set Y) := by
    rw [← Over.w u]
    rintro _ ⟨z, rfl⟩
    change Y.fromSpecResidueField y (toAlgebraicClosure (Y.residueField y) (u.left z)) ∈ O
    rwa [Scheme.fromSpecResidueField_apply]
  obtain ⟨s, hs⟩ := E.fixedNorm_lift σ D b ρ Q ht hr (u ≫ Over.homMk l hl) prod.fst
  have : GeometricallyConnected K.X.hom := D.connected
  obtain ⟨h₁, h₂⟩ := connected_pullbacks_of_section f T s hs
  have : ConnectedSpace (geometricFiber (Q.fixedGroup a).toGrp y).X.left := h₁
  have : ConnectedSpace (geometricFiber (Q.normKernel a).toGrp y).X.left := h₂
  exact ⟨connectedSpace_residueFiber_of_geometricFiber (Q.fixedGroup a).toGrp y,
    connectedSpace_residueFiber_of_geometricFiber (Q.normKernel a).toGrp y⟩

end UnitRestriction

/-- Proof of `RegularNormFibresStatement`. -/
theorem regularNormFibres : RegularNormFibresStatement.{u,v,w,e} := by
  intro Y Z p _ _ J K W _ G _ _ I _ N _ E σ D b ρ Q O _ ht y hy
  have : GeometricallyConnected J.X.hom := E.geometricallyConnected
  exact E.connected_regular_norm σ D b ρ Q ht y hy

end Langlands.Ngo.Hitchin
