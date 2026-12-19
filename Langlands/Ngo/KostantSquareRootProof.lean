import Langlands.Ngo.KostantSquareRoot
import Langlands.Ngo.Hitchin.TwistedStabilizer

/-! # Descent of the Kostant pair in square root frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Langlands.Ngo
open Hitchin

namespace Hitchin.SquareAction

variable {S : Scheme.{u}} {G : GroupScheme S} {V C T R : Over S}
  {D L : LineBundle S} (K : SquareAction G V C)

/-- A change of frame acts on the coordinate in the group by inverse right translation. -/
private def right : Dilation G.X where
  act {T} r g := g * ((Gm.pointsEquiv S T).symm r ≫ K.principal.hom.hom)⁻¹
  act_one g := by rw [map_one, MonObj.one_comp, inv_one, mul_one]
  act_mul r s g := by rw [map_mul, MonObj.mul_comp, mul_inv_rev, mul_assoc]
  naturality {T R} f r g := by
    have h : f ≫ (Gm.pointsEquiv S T).symm r =
        (Gm.pointsEquiv S R).symm (Units.map f.left.appTop.hom.toMonoidHom r) := by
      apply (Gm.pointsEquiv S R).injective
      rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, h]

private theorem right_commutes : K.right.Commutes (ModObj.regular G.X : SchemeAction G G.X) := by
  intro T r h g
  exact (mul_assoc h g _).symm

variable (P : LineTwist K.right L)

private theorem chart_smul (e : LineFrame L T) (g : T ⟶ G.X) (x : T ⟶ P.bundle) :
    letI := Dilation.Commutes.action K.right_commutes P
    P.chart e (g • x) = g * P.chart e x :=
  Dilation.Commutes.action_chart K.right_commutes P e g x

private theorem chart_change (e e' : LineFrame L T) (x : T ⟶ P.bundle) :
    P.chart e' x = P.chart e x * ((Gm.pointsEquiv S T).symm (e.ratio e') ≫
      K.principal.hom.hom)⁻¹ := P.chart_change e e' x

/-- The translate from `x` to `y` is independent of the frame, since the two
right factors in the quotient cancel. -/
private theorem shear :
    letI := Dilation.Commutes.action K.right_commutes P
    IsIso (ModObj.leftSMul G.X P.bundle) := by
  let _ := Dilation.Commutes.action K.right_commutes P
  apply ModObj.isIso_leftSMul_iff.mpr
  intro T x y
  obtain ⟨g, hg, -⟩ := LineFrame.existsUnique_descend (W := T) (C := G.X) L
    (fun p e => P.chart e (p ≫ y) * (P.chart e (p ≫ x))⁻¹) (by
      intro U U' p q e e'
      rw [MonObj.comp_mul, GrpObj.comp_inv, P.chart_natural, P.chart_natural,
        Category.assoc, Category.assoc, K.chart_change P (e.restrict q) e',
        K.chart_change P (e.restrict q) e', mul_inv_rev, ← mul_assoc, mul_inv_cancel_right])
  refine ⟨g, ?_, ?_⟩
  · apply P.chart_ext
    intro U p e
    rw [ModObj.comp_smul, K.chart_smul P, hg p e, inv_mul_cancel_right]
  · intro h hh
    apply LineFrame.hom_ext L
    intro U p e
    rw [hg p e, ← hh, ModObj.comp_smul, K.chart_smul P, mul_inv_cancel_right]

private theorem projection_property {X : Over S} {δ : Dilation X} (E : LineTwist δ L)
    (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q] [Q.IsStableUnderBaseChange]
    (h : Q X.hom) : Q E.bundle.hom := by
  apply IsZariskiLocalAtTarget.of_openCover (lineFrameCover L)
  intro s
  let i := E.chartIso (localFrame L s)
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  change Q ((Over.pullback (Over.mk (L.trivializingOpen s).ι).hom).obj E.bundle).hom
  rw [← Over.w i.hom, MorphismProperty.cancel_left_of_respectsIso Q]
  exact MorphismProperty.pullback_snd _ _ h

private def framePoint (e : LineFrame L T) : T ⟶ P.bundle := (P.chart e).symm 1

private theorem framePoint_coord (e : LineFrame L T) : P.chart e (K.framePoint P e) = 1 :=
  Equiv.apply_symm_apply _ _

private theorem framePoint_natural (i : R ⟶ T) (e : LineFrame L T) :
    i ≫ K.framePoint P e = K.framePoint P (e.restrict i) := by
  apply (P.chart (e.restrict i)).injective
  rw [← P.chart_natural, K.framePoint_coord, MonObj.comp_one, K.framePoint_coord]

private theorem framePoint_change (e e' : LineFrame L T) :
    letI := Dilation.Commutes.action K.right_commutes P
    K.framePoint P e' = ((Gm.pointsEquiv S T).symm (e.ratio e') ≫ K.principal.hom.hom) •
      K.framePoint P e := by
  let _ := Dilation.Commutes.action K.right_commutes P
  apply (P.chart e').injective
  rw [K.framePoint_coord, K.chart_smul, K.chart_change P e e', K.framePoint_coord,
    one_mul, mul_inv_cancel]

variable (θ : tensorObj L.obj L.obj ≅ D.obj) (M : LineTwist K.space D)
  (N : LineTwist K.base D) (a : Over.mk (𝟙 S) ⟶ N.bundle)

private def parameter (T : Over S) : T ⟶ N.bundle :=
  Over.homMk T.hom (Category.comp_id _) ≫ a

private theorem parameter_natural (i : R ⟶ T) :
    i ≫ K.parameter N a T = K.parameter N a R := by
  unfold parameter
  rw [← Category.assoc]
  exact congrArg (· ≫ a) (Over.OverMorphism.ext (Over.w i))

/-- In the induced frame the field is the translate of the section value by
the group coordinate of the torsor point. -/
private def coord (p : T ⟶ P.bundle) (e : LineFrame L T) : T ⟶ V :=
  K.adjoint.act (P.chart e p) (N.chart (e.square θ) (K.parameter N a T) ≫ K.sectionMap)

private theorem coord_natural (p : T ⟶ P.bundle) (i : R ⟶ T) (e : LineFrame L T) :
    i ≫ K.coord P θ N a p e = K.coord P θ N a (i ≫ p) (e.restrict i) := by
  unfold coord
  rw [SchemeAction.naturality, P.chart_natural, ← Category.assoc, N.chart_natural,
    LineFrame.square_restrict, K.parameter_natural]

/-- The cocharacter factor from the square formula cancels the inverse
right translation from the group chart. -/
private theorem coord_change (p : T ⟶ P.bundle) (e e' : LineFrame L T) :
    K.coord P θ N a p e' = K.space.act ((e.square θ).ratio (e'.square θ))
      (K.coord P θ N a p e) := by
  unfold coord
  rw [K.chart_change P e e', N.chart_change (e.square θ) (e'.square θ),
    LineFrame.square_ratio, K.square, ← SchemeAction.act_mul, inv_mul_cancel_right,
    K.commutes]

private theorem exists_field :
    ∃ φ : P.bundle ⟶ M.bundle, ∀ {T : Over S} (p : T ⟶ P.bundle) (e : LineFrame L T),
      M.chart (e.square θ) (p ≫ φ) = K.coord P θ N a p e := by
  obtain ⟨φ, hφ, -⟩ := LineFrame.existsUnique_descend (W := P.bundle) (C := M.bundle) L
    (fun p e => (M.chart (e.square θ)).symm (K.coord P θ N a p e)) (by
      intro U U' p i e e'
      apply (M.chart (e'.square θ)).injective
      rw [Equiv.apply_symm_apply, K.coord_change P θ N a _ (e.restrict i) e',
        M.chart_change ((e.restrict i).square θ) (e'.square θ), ← LineFrame.square_restrict,
        ← M.chart_natural, Equiv.apply_symm_apply, K.coord_natural])
  refine ⟨φ, ?_⟩
  intro U p e
  rw [hφ p e, Equiv.apply_symm_apply]

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

private def torsor : FppfTorsor G where
  X := P.bundle
  action := Dilation.Commutes.action K.right_commutes P
  flat := projection_property P @Flat inferInstance
  lfp := projection_property P @LocallyOfFinitePresentation inferInstance
  surjective := by
    constructor
    intro s
    let x := K.framePoint P (localFrame L s)
    let t : (L.trivializingOpen s).toScheme := ⟨s, L.mem_trivializingOpen s⟩
    refine ⟨x.left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, Over.w]
    rfl
  isIso_leftSMul := K.shear P

include P in
private theorem nonempty_section : Nonempty (K.Section M N θ a) := by
  let _ := Dilation.Commutes.action K.commutes M
  let _ := Dilation.Commutes.action K.right_commutes P
  obtain ⟨φ, hφ⟩ := K.exists_field P θ M N a
  have heq : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ P.bundle),
      (g • x) ≫ φ = g • (x ≫ φ) := by
    intro T g x
    apply LineFrame.hom_ext L
    intro U p e
    apply (M.chart (e.square θ)).injective
    rw [← Category.assoc, ModObj.comp_smul, hφ, ModObj.comp_smul, ← Category.assoc]
    change _ = M.chart (e.square θ)
      ((Dilation.Commutes.action K.commutes M).act (p ≫ g) ((p ≫ x) ≫ φ))
    rw [Dilation.Commutes.action_chart K.commutes, hφ, coord, K.chart_smul, SchemeAction.act_mul]
    rfl
  let H : HiggsPair G M.bundle := ⟨K.torsor P, ⟨φ, heq⟩⟩
  have at_point {T : Over S} (e : LineFrame L T) :
      M.chart (e.square θ) (K.framePoint P e ≫ φ) =
        N.chart (e.square θ) (K.parameter N a T) ≫ K.sectionMap := by
    rw [hφ, coord, K.framePoint_coord, SchemeAction.act_one]
  refine ⟨⟨H, fun e => K.framePoint P e, fun i e => K.framePoint_natural P i e,
    fun e e' => K.framePoint_change P e e', fun e => at_point e, ?_, ?_⟩⟩
  · have hf : φ ≫ Dilation.Equivariant.map K.equivariant M N = K.parameter N a P.bundle := by
      apply LineFrame.hom_ext L
      intro U p e
      apply (N.chart (e.square θ)).injective
      rw [← Category.assoc, Dilation.Equivariant.map_chart K.equivariant, hφ, coord, K.invariant,
        Category.assoc, K.section_comp, Category.comp_id, K.parameter_natural]
    rw [← cancel_epi H.bundle.X.hom, HiggsPair.characteristic_fac]
    exact congrArg Over.Hom.left hf
  · intro O hO hs
    apply top_unique
    intro s _
    let e := localFrame L s
    let t : (L.trivializingOpen s).toScheme := ⟨s, L.mem_trivializingOpen s⟩
    refine ⟨(K.framePoint P e).left t, ?_, ?_⟩
    · change t ∈ (K.framePoint P e ≫ φ).left ⁻¹ᵁ M.twistOpen O
      rw [M.preimage_twistOpen hO (e.square θ), at_point]
      exact hs ⟨_, rfl⟩
    · change P.bundle.hom ((K.framePoint P e).left t) = s
      rw [← Scheme.Hom.comp_apply, Over.w]
      rfl

end Hitchin.SquareAction

/-- Ngô, Lemma 2.2.5, in the scheme and line frame formulation. -/
theorem kostantSquareRoot : KostantSquareRootStatement.{u} := by
  intro S G hflat hlfp V C K D L θ M N a
  exact K.nonempty_section (scalarTwist K.right L) θ M N a

end Langlands.Ngo
