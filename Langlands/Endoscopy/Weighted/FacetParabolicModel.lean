import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetChartHeightProof

/-! # Local face parabolics from rational parabolics with specified roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t : Transport R k} {s : Transport T k}
  {v₀ : ToralPoint D ℚ} {N : ℕ} {W : Words I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

local notation "K" => SeparableClosure F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in a represented subgroup on dual numbers over a coefficient
field detects the image of the differential over that field. -/
theorem mem_range_of_represented_iff {E : Type u} [Field E] [Algebra F E]
    {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    {j : H ⟶ G} {U : SubgroupFunctor G} (h : U.IsRepresentedBy j)
    (X : Additive (lieKernel G E)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j E) ↔ X.toMul.val ∈ U.carrier _ := by
  have : Mono j.hom.hom := h.1
  rw [← h.2]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y.toMul.val, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    have hyk : y ∈ lieKernel H E := mem_lieKernel_of_comp j y (by rw [hy]; exact X.toMul.property)
    refine ⟨Additive.ofMul ⟨y, hyk⟩, ?_⟩
    apply Additive.toMul.injective
    exact Subtype.ext hy

/-- The full ambient action on characters and the restricted action have
identical fixed spaces for evaluating the intermediate Levi characters. -/
theorem Transport.Restricts.injective_eval {h : T ⊆ R} (hs : t.Restricts s h)
    (L : Chart T P) (hl : L.Realizes s) : Function.Injective (L.eval t e) := by
  have hi := ChartHeight.eval_injective (e := e) L hl
  have hw := funext hs.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  exact hi

namespace Inherited

variable {Y : Inherited t S W v₀ e P}

/-- Scheme and root conditions for a parabolic with a chosen Levi containing
the initial Levi. All Lie coordinates are in the ambient chart. -/
structure RootParabolic (Y : Inherited t S W v₀ e P) (T q : Set D.I) where
  Q : GroupScheme (Spec (CommRingCat.of F))
  L : GroupScheme (Spec (CommRingCat.of F))
  [affineQ : IsAffineHom Q.X.hom]
  [affineL : IsAffineHom L.X.hom]
  p : Q ⟶ Y.C.G
  l : L ⟶ Q
  parabolic : IsParabolicSubgroup p
  levi : IsRationalLeviSubgroup l
  contains : S ⊆ T
  roots : q ⊆ R
  le : SubgroupFunctor.range Y.i ≤ SubgroupFunctor.range (l ≫ p)
  subsystem : Y.C.Subsystem T (l ≫ p)
  lie (X : ToralPoint D K) (z : R → K) :
    Y.C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear p K) ↔
      ∀ a : R, a.val ∉ q → z a = 0

attribute [instance] RootParabolic.affineQ RootParabolic.affineL

/-- The ambient torus already factors through the initial Levi. Thus
containment of that Levi and the two Lie support conditions suffice. -/
def RootParabolic.ofLie {Q L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom Q.X.hom] [IsAffineHom L.X.hom] (p : Q ⟶ Y.C.G) (l : L ⟶ Q)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hst : S ⊆ T) (ht : T ⊆ R) (hq : q ⊆ R)
    (hle : SubgroupFunctor.range Y.i ≤ SubgroupFunctor.range (l ≫ p))
    (hL : ∀ (X : ToralPoint D K) (z : R → K),
      Y.C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear (l ≫ p) K) ↔
        ∀ a : R, a.val ∉ T → z a = 0)
    (hQ : ∀ (X : ToralPoint D K) (z : R → K),
      Y.C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear p K) ↔
        ∀ a : R, a.val ∉ q → z a = 0) : Y.RootParabolic T q where
  Q := Q
  L := L
  p := p
  l := l
  parabolic := hp
  levi := hl
  contains := hst
  roots := hq
  le := hle
  subsystem := by
    refine ⟨ht, hl.isClosedSubgroup.comp hp.isClosedSubgroup, hl.isConnectedReductive, ?_, hL⟩
    intro a
    obtain ⟨b, hb, _⟩ := Y.levi.torus a
    exact SubgroupFunctor.mem_range.mp (hle _ (show Y.C.point a ∈
      (SubgroupFunctor.range Y.i).carrier _ from ⟨Y.M.point b, hb⟩))
  lie := hQ

/-- A cocharacter with the prescribed support on geometric tangent vectors
gives the two required subgroup functors. -/
theorem RootParabolic.exists_of_dynamic (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G)
    (hst : S ⊆ T) (ht : T ⊆ R) (hq : q ⊆ R)
    (hle : SubgroupFunctor.range Y.i ≤ Dynamic.centralizer χ)
    (hL : ∀ (X : ToralPoint D K) (z : R → K),
      (Y.C.expand (X, z)).toMul.val ∈ (Dynamic.centralizer χ).carrier _ ↔
        ∀ a : R, a.val ∉ T → z a = 0)
    (hQ : ∀ (X : ToralPoint D K) (z : R → K),
      (Y.C.expand (X, z)).toMul.val ∈ (Dynamic.parabolic χ).carrier _ ↔
        ∀ a : R, a.val ∉ q → z a = 0) :
    ∃ X : Y.RootParabolic T q, SubgroupFunctor.range X.p = Dynamic.parabolic χ ∧
      SubgroupFunctor.range (X.l ≫ X.p) = Dynamic.centralizer χ := by
  let Z := Dynamic.rationalParabolicModel Y.C.redG χ
  have : IsAffineHom Z.P.X.hom := Z.levi.isAffineHom
  have : IsAffineHom Z.M.X.hom := Z.levi.isConnectedReductive.isAffineHom
  refine ⟨RootParabolic.ofLie (Y := Y) Z.p Z.m Z.parabolic Z.levi hst ht hq
    (hle.trans Z.centralizer_rep.2.ge) ?_ ?_, Z.parabolic_rep.2, Z.centralizer_rep.2⟩
  · exact fun X z => (mem_range_of_represented_iff Z.centralizer_rep _).trans (hL X z)
  · exact fun X z => (mem_range_of_represented_iff Z.parabolic_rep _).trans (hQ X z)

variable [FiniteDimensional ℝ V]

/-- Extend a height functional from the intermediate Levi to the original
Levi, then project the vector representing it onto the intermediate flat. -/
theorem bijective_eval_of_retains (he : t.Invariant e) {L : Chart T P}
    {h : T ⊆ R} (hs : t.Restricts s h) (hl : L.Realizes s)
    {hst : S ⊆ T} {j : Y.M.G ⟶ L.G} (hm : L.Restricts Y.M hst j) :
    Function.Bijective (L.eval t e) := by
  refine ⟨hs.injective_eval L hl, ?_⟩
  intro y
  have hinj : Function.Injective (characterRestrict j) := by
    intro χ ψ hχ
    refine ChartHeight.restrict_injective L ?_
    rw [← hm.character χ, ← hm.character ψ, hχ]
  obtain ⟨y', hy'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (characterRestrict j) hinj y
  obtain ⟨a, ha⟩ := Y.height.2 y'
  refine ⟨(t.flat e T).orthogonalProjectionOnto a.val, AddMonoidHom.ext fun χ => ?_⟩
  rw [Chart.eval_projection L he hs a χ, ← hm.character χ,
    ← DFunLike.congr_fun hy' χ, AddMonoidHom.comp_apply, ← ha]
  rfl

/-- Equip the two specified subgroup functors with the inherited local data. -/
theorem RootParabolic.exists_parabolic (X : Y.RootParabolic T q)
    (hC : SubsystemChartStatement.{i,x,y,r,u})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hB : LeviBaseStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) :
    ∃ J : Y.Parabolic T q, SubgroupFunctor.range J.Q.p = SubgroupFunctor.range X.p ∧
      SubgroupFunctor.range J.l = SubgroupFunctor.range (X.l ≫ X.p) := by
  obtain ⟨L, a, ha⟩ := hC Y.realizes X.subsystem
  obtain ⟨s, hs, hl⟩ := hT Y.realizes ha
  let l := a.hom ≫ X.l
  have hlevi : IsRationalLeviSubgroup l := X.levi.iso_comp a
  have hrest : Y.C.Restricts L X.subsystem.subset (l ≫ X.p) := by
    rw [show l ≫ X.p = a.hom ≫ X.l ≫ X.p from Category.assoc _ _ _]
    exact ha
  have heq : SubgroupFunctor.range (l ≫ X.p) = SubgroupFunctor.range (X.l ≫ X.p) := by
    rw [show l ≫ X.p = a.hom ≫ X.l ≫ X.p from Category.assoc _ _ _, SubgroupFunctor.range_iso_comp]
  have hle := X.le.trans heq.ge
  have hrep : (SubgroupFunctor.range (l ≫ X.p)).IsRepresentedBy (l ≫ X.p) :=
    ⟨hrest.closed.mono_overHom, rfl⟩
  let j := hrep.factorHom Y.i hle
  have hj : j ≫ l ≫ X.p = Y.i := hrep.factorHom_comp Y.i hle
  have hm := hrest.of_comp Y.levi X.contains hj
  obtain ⟨b, hb⟩ := hB hp hr h₀ Y.realizes Y.words hrest
    ⟨X.Q, X.p, l, X.parabolic, hlevi, rfl⟩ Y.base
  obtain ⟨U, u, hu, _⟩ := X.levi.exists_unipotentRadical
  have : IsAffineHom U.X.hom := hu.1.isClosedSubgroup.isAffineHom
  have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have : Smooth U.X.hom := hu.1.smooth
  refine ⟨{
      contains := X.contains
      sub := X.subsystem.subset
      roots := X.roots
      L := L
      j := j
      l := l ≫ X.p
      inclusion := hj
      restricts := hrest
      retains := hm
      Q := Y.parabolics.enlarge Y.C.redG X.p l X.parabolic hlevi hle
      affineQ := X.affineQ
      lie := X.lie
      U := U
      u := u
      radical := hu.1
      model := b.model
      compact := hb
      height := bijective_eval_of_retains (Y := Y) he hs hl hm
    }, rfl, heq⟩

end Inherited
end Langlands.Endoscopy.Weighted.Facet
