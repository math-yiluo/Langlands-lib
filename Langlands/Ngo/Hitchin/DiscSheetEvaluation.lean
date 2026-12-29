import Langlands.Ngo.Hitchin.TameSheetLoop

/-! # The generic test of an integral branch on a formal disc -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
  {J : CommGroupScheme X.left} {p : Z ⟶ X}
  {G : Type v} [Group G] (τ : G →* Aut (Over.mk p.left))
  {F : Type u} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]

local notation "O" => PowerSeries k
local notation "K₀" => LaurentSeries k
local notation "A₀" => CommAlgCat.of (CommRingCat.of k) k

/-- Regard an affine scheme over the disc as a test scheme over the curve. -/
abbrev branchTest (B : Type u) [CommRing B] [Algebra O B] : Over X.left :=
  Over.mk (Spec.algebraMap O B ≫ d.p)

/-- Projection of the test to the coordinate disc. -/
def branchProjection (B : Type u) [CommRing B] [Algebra O B] :
    d.branchTest B ⟶ Over.mk d.p := Over.homMk (Spec.algebraMap O B) rfl

private theorem spec_comp (B : Type u) [CommRing B] [Algebra O B]
    (C : Type u) [CommRing C] [Algebra O C] [Algebra B C] [IsScalarTower O B C] :
    Spec.algebraMap B C ≫ Spec.algebraMap O B = Spec.algebraMap O C := by
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext x
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq O B C).symm x

/-- The morphism used to restrict the integral lift to the field test. -/
def branchRestriction (B : Type u) [CommRing B] [Algebra O B] [Algebra B F]
    [IsScalarTower O B F] : d.branchTest F ⟶ d.branchTest B :=
  Over.homMk (Spec.algebraMap B F) (by
    change _ ≫ Spec.algebraMap O B ≫ d.p = Spec.algebraMap O F ≫ d.p
    rw [← Category.assoc, spec_comp])

/-- The generic point of a branch maps to the punctured disc. -/
def genericPoint : d.branchTest F ⟶ d.overlap :=
  Over.homMk (Spec.algebraMap K₀ F) (by
    have hm : PowerSeries.map (algebraMap k k) = RingHom.id O := by ext z n; rfl
    have hb : (puncturedSpec A₀).hom = Spec.algebraMap O K₀ := by
      change Spec.map (CommRingCat.ofHom
        ((algebraMap O K₀).comp (PowerSeries.map (algebraMap k k)))) = _
      rw [hm, RingHom.comp_id]
    change _ ≫ (puncturedSpec A₀).hom ≫ d.p = Spec.algebraMap O F ≫ d.p
    rw [hb, ← Category.assoc, spec_comp])

omit [Algebra (PowerSeries k) F] [IsScalarTower (PowerSeries k) (LaurentSeries k) F] in
private theorem spec_fixed (theta : F ≃ₐ[LaurentSeries k] F) :
    Spec.map (CommRingCat.ofHom theta.toRingHom) ≫ Spec.algebraMap K₀ F =
      Spec.algebraMap K₀ F := by
  rw [Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext x
  exact theta.commutes x

/-- The automorphism of the field gives an endomorphism over the puncture. -/
def branchRotation (theta : F ≃ₐ[LaurentSeries k] F) : d.branchTest F ⟶ d.branchTest F :=
  Over.homMk (Spec.map (CommRingCat.ofHom theta.toRingHom)) (by
    rw [← Over.w (d.genericPoint (F := F)), ← Category.assoc]
    change (Spec.map _ ≫ Spec.algebraMap K₀ F) ≫ _ = Spec.algebraMap K₀ F ≫ _
    rw [spec_fixed])

theorem rotation_generic (theta : F ≃ₐ[LaurentSeries k] F) :
    d.branchRotation theta ≫ d.genericPoint = d.genericPoint := by
  ext1
  exact spec_fixed theta

/-- The canonical identification of the field test's global sections with the field. -/
abbrev branchRing : Γ((d.branchTest F).left, ⊤) →+* F :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom

theorem rotation_ring (theta : F ≃ₐ[LaurentSeries k] F) (z) :
    d.branchRing ((d.branchRotation theta).left.appTop z) = theta (d.branchRing z) :=
  congrArg (fun k => k.hom z) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom theta.toRingHom))

variable {B : Type u} [CommRing B] [Algebra (PowerSeries k) B] [Algebra B F]
  [IsScalarTower (PowerSeries k) B F]
  (m : d.branchTest B ⟶ Over.mk p.left)

/-- Transport equivariance of a lift to the integral branch to the generic test. -/
theorem rotation_lift (theta : F ≃ₐ[LaurentSeries k] F) (h : G) (psi : B →ₐ[O] B)
    (hpsi : ∀ x, algebraMap B F (psi x) = theta (algebraMap B F x))
    (hm : Spec.map (CommRingCat.ofHom psi.toRingHom) ≫ m.left =
      m.left ≫ (τ h⁻¹).asIso.hom.left) :
    d.branchRotation theta ≫ d.branchRestriction B ≫ m =
      (d.branchRestriction (F := F) B ≫ m) ≫ (τ h⁻¹).asIso.hom := by
  have e : Spec.map (CommRingCat.ofHom theta.toRingHom) ≫ Spec.algebraMap B F =
      Spec.algebraMap B F ≫ Spec.map (CommRingCat.ofHom psi.toRingHom) := by
    rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (hpsi x).symm
  ext1
  change Spec.map _ ≫ Spec.algebraMap B F ≫ m.left = (Spec.algebraMap B F ≫ m.left) ≫ _
  rw [← Category.assoc, e, Category.assoc, hm, Category.assoc]

theorem generic_to_disc :
    d.genericPoint (F := F) ≫ d.toDisc =
      d.branchRestriction B ≫ d.branchProjection B := by
  have hm : PowerSeries.map (algebraMap k k) = RingHom.id O := by ext z n; rfl
  have hb : (puncturedSpec A₀).hom = Spec.algebraMap O K₀ := by
    change Spec.map (CommRingCat.ofHom
      ((algebraMap O K₀).comp (PowerSeries.map (algebraMap k k)))) = _
    rw [hm, RingHom.comp_id]
  ext1
  change Spec.algebraMap K₀ F ≫ (puncturedSpec A₀).hom =
    Spec.algebraMap B F ≫ Spec.algebraMap O B
  rw [hb, spec_comp, spec_comp]

/-- Evaluate on an integral branch after translating the lift by the inverse deck element. -/
def branchSheet (g : G) :
    (d.branchTest B).left ⟶ ((Over.pullback p.left).obj (Over.mk d.p)).left :=
  deckSheet τ (Over.w m) g ≫ ((Over.pullback p.left).map (d.branchProjection B)).left

theorem branchSheet_snd (g : G) :
    d.branchSheet τ m g ≫ ((Over.pullback p.left).obj (Over.mk d.p)).hom =
      m.left ≫ (τ g⁻¹).asIso.hom.left := by
  rw [branchSheet, Category.assoc, Over.w]
  exact deckSheet_snd τ (Over.w m) g

/-- Restricting an integral sheet to the field agrees with forming the generic sheet
and composing with the inclusion of the punctured disc. -/
theorem generic_sheet (g : G) :
    deckSheet τ (Over.w (d.branchRestriction (F := F) B ≫ m)) g ≫
      ((Over.pullback p.left).map d.genericPoint).left ≫
        ((Over.pullback p.left).map d.toDisc).left =
    Spec.algebraMap B F ≫ d.branchSheet τ m g := by
  have e := congrArg (Over.pullback p.left).map (d.generic_to_disc (B := B) (F := F))
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [← Over.comp_left, e]
  conv_lhs => rhs; rw [Over.comp_left]
  rw [← Category.assoc]
  exact congrArg (fun a => a ≫ ((Over.pullback p.left).map (d.branchProjection B)).left)
    (deckSheet_restrict τ (Over.w m) (d.branchRestriction (F := F) B) g)

open Scheme.IdealSheafData

/-- The ideal of the inverse image of a closed point on a chosen affine branch. -/
def branchIdeal {S : Scheme.{u}} (y : S) (hy : IsClosed {y}) {R : Type u} [CommRing R]
    (f : Spec (.of R) ⟶ S) : Ideal R :=
  Ideal.map (Scheme.ΓSpecIso (.of R)).hom.hom
    (((vanishingIdeal (X := S) ⟨{y}, hy⟩).comap f).ideal ⟨⊤, isAffineOpen_top _⟩)

variable (E : UnitRestriction p.left J)

/-- A parameter evaluated at a generic sheet is the image of a generator of the
scheme-theoretic inverse image ideal on the corresponding integral sheet. -/
theorem branch_parameter [IsFinite p.left] {y : Z.left} {hy : IsClosed {y}}
    {x : d.loops J} (hx : d.IsParameter p E y hy x) (g : G) :
    ∃ a : B, branchIdeal y hy (m.left ≫ (τ g⁻¹).asIso.hom.left) = Ideal.span {a} ∧
      (↑(d.loopValues E τ (d.branchRestriction (F := F) B ≫ m) d.genericPoint d.branchRing x g) : F) =
        algebraMap B F a := by
  obtain ⟨t, ht, he⟩ := hx
  have : IsAffine ((Over.pullback p.left).obj (Over.mk d.p)).left :=
    inferInstanceAs (IsAffine (pullback d.p p.left))
  let z := (d.branchSheet τ m g).appTop t
  refine ⟨(Scheme.ΓSpecIso (.of B)).hom z, ?_, ?_⟩
  · rw [← d.branchSheet_snd τ m g, branchIdeal, comap_comp, ht,
      ideal_top_comap_of_isAffine, ideal_top_ofIdealTop, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton]
    rfl
  · simp only [loopValues, UnitRestriction.sheetValue, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, E.natural, Units.coe_map, he]
    change d.branchRing ((deckSheet τ (Over.w (d.branchRestriction (F := F) B ≫ m)) g ≫
      ((Over.pullback p.left).map d.genericPoint).left ≫
        ((Over.pullback p.left).map d.toDisc).left).appTop t) = _
    rw [generic_sheet]
    exact congrArg (fun k => k.hom z) (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap B F)))

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
