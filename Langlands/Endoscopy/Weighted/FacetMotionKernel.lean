import Langlands.Endoscopy.Weighted.FacetMotionRestriction

/-! # The motion fibre as a coset of a centralizer in the congruence kernel -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k} {S₀ : SplitChart R₀ k}
    {h : R ⊆ R₀} {W : Words I} {N : ℕ} {j : C.G ⟶ C₀.G} {f : S.G ⟶ S₀.G}
    {t : Transport R k} {v w : ToralPoint D ℚ}
    {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

namespace Chart.OriginModel

variable (M : C.OriginModel S) (M₀ : C₀.OriginModel S₀)
    {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    {a₀ b₀ : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    {z : GeometricLie.Points (AlgebraicClosure k) S.G} {z₀ : GeometricLie.Points (AlgebraicClosure k) S₀.G}
    {x y : GeometricLie.Points (SeparableClosure F) C.G}

/-- The elements of the shifted congruence kernel centralizing the values of
every cocharacter of the split apartment. -/
def directionKernel (t : Transport R k) (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Set (GeometricLie.Points K C.G) :=
  {g | M.ShiftedFibre a a 1 g ∧ ∀ l : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l (t.weight τ χ) = l χ) →
    C.TransportsPair g l l}

private theorem same_reduction (hx : M.ShiftedFibre a b z x) :
    M.ShiftedFibre a b z y ↔ M.ShiftedFibre a a 1 (x⁻¹ * y) := by
  obtain ⟨s, hs, hr⟩ := hx
  constructor
  · rintro ⟨s', hs', hr'⟩
    refine ⟨s⁻¹ * s', ?_, by rw [map_mul, map_inv, hr, hr', inv_mul_cancel]⟩
    rw [map_mul, map_inv, map_mul, map_inv, hs, hs']
    group
  · rintro ⟨s', hs', hr'⟩
    refine ⟨s * s', ?_, by rw [map_mul, hr, hr', mul_one]⟩
    rw [map_mul, map_mul, hs, hs']
    group

private theorem same_directions (hL : t.DirectionRelation L)
    (hx : ∀ l l', L l l' → C.TransportsPair x l l') :
    (∀ l l', L l l' → C.TransportsPair y l l') ↔
    ∀ l : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l (t.weight τ χ) = l χ) → C.TransportsPair (x⁻¹ * y) l l := by
  constructor
  · intro hy l hf s
    obtain ⟨l', hl⟩ := hL.forward l hf
    calc
      _ = x⁻¹ * (y * C.point (C.directionPoint l s) * y⁻¹) * (x⁻¹)⁻¹ := by group
      _ = _ := by rw [hy _ _ hl s, (hx _ _ hl).inv s]
  · intro hy l l' hl s
    calc
      _ = x * (x⁻¹ * y * C.point (C.directionPoint l s) * (x⁻¹ * y)⁻¹) * x⁻¹ := by group
      _ = _ := by rw [hy l (hL.fixed hl).1 s, hx _ _ hl s]

/-- Two generic points have the same constrained reduction precisely when
their quotient lies in the shifted kernel centralizing the split apartment. -/
theorem same_motion_iff (hL : t.DirectionRelation L) (hx : M.ShiftedFibre a b z x)
    (hl : ∀ l l', L l l' → C.TransportsPair x l l') :
    (M.ShiftedFibre a b z y ∧ ∀ l l', L l l' → C.TransportsPair y l l') ↔
    x⁻¹ * y ∈ M.directionKernel t a :=
  and_congr (M.same_reduction hx) (same_directions hL hl)

/-- Transfer the ambient reduction condition to the subgroup, using compatibility
at the origin and lifts of the two shifts. -/
theorem shiftedFibre_restrict (hres : OriginRestrictionStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn₀ : C₀.NormalizedBy W) (hj : C₀.Restricts C h j)
    (hs₀ : S₀.NormalizedBy W) (hsr₀ : S₀.Rational) (hf : S₀.Restricts S h f)
    (ha : C.point a ≫ j.hom.hom = C₀.point a₀) (hb : C.point b ≫ j.hom.hom = C₀.point b₀) :
    M₀.ShiftedFibre a₀ b₀ z₀ (x ≫ j.hom.hom) ↔
      ∃ z, M.ShiftedFibre a b z x ∧ z ≫ f.hom.hom = z₀ := by
  have he := hres hp hr hn₀ hj hs₀ hsr₀ hf M M₀ (C.point b * x * (C.point a)⁻¹) z₀
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ha, hb] at he
  exact he

/-- A nonempty constrained motion fibre is a single coset described in the
smaller chart, independent of the choice of the enclosing group. -/
theorem motionFibre_eq_coset (hres : OriginRestrictionStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn₀ : C₀.NormalizedBy W) (hj : C₀.Restricts C h j)
    (hs₀ : S₀.NormalizedBy W) (hsr₀ : S₀.Rational) (hf : S₀.Restricts S h f)
    (ha : C.point a ≫ j.hom.hom = C₀.point a₀) (hb : C.point b ≫ j.hom.hom = C₀.point b₀)
    (hL : t.DirectionRelation L) (hx : x ∈ M₀.motionFibre C j a₀ b₀ z₀ L) :
    ∃ z, M.ShiftedFibre a b z x ∧
      M₀.motionFibre C j a₀ b₀ z₀ L = {y | x⁻¹ * y ∈ M.directionKernel t a} := by
  have he (g : GeometricLie.Points K C.G) := M.shiftedFibre_restrict M₀ hres hp hr hn₀ hj
    hs₀ hsr₀ hf ha hb (x := g) (z₀ := z₀)
  obtain ⟨z, hz, hfz⟩ := (he x).mp hx.1
  refine ⟨z, hz, ?_⟩
  let : Mono f.hom.hom := hf.closed.mono_overHom
  ext y
  change (M₀.ShiftedFibre a₀ b₀ z₀ (y ≫ j.hom.hom) ∧ _) ↔ x⁻¹ * y ∈ M.directionKernel t a
  rw [← M.same_motion_iff hL hz hx.2, he y]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨z', hz', hfz'⟩
    have e := (cancel_mono f.hom.hom).mp (hfz'.trans hfz.symm)
    exact e ▸ hz'
  · exact fun hy => ⟨z, hy, hfz⟩

end Chart.OriginModel

/-- The parameter assertion for a coset of the centralizer kernel in a single
chart. A representative is required to carry invariant cocharacters onto one
another and to be integral after the two prescribed tame shifts. -/
def DirectionKernelParametersStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {C : Chart R P} {t : Transport R k} {S : SplitChart R k},
    C.Realizes t → C.NormalizedBy W → C.MaxApartment → S.NormalizedBy W → S.Rational →
  ∀ (M : C.OriginModel S) {v w : ToralPoint D ℚ}, t.Position v → t.Position w →
  ∀ (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w), t.FixedDirection (w - v) →
  ∀ {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)},
    C.FullShift hv a → C.FullShift hw b →
  ∀ (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}, t.DirectionRelation L →
  ∀ x : GeometricLie.Points (SeparableClosure F) C.G, M.ShiftedFibre a b z x →
    (∀ l l', L l l' → C.TransportsPair x l l') →
    (∀ σ : Gal(SeparableClosure F/F), ∀ y, x⁻¹ * y ∈ M.directionKernel t a →
      x⁻¹ * (σ • y) ∈ M.directionKernel t a) →
    Nonempty (OriginFibre.TameParameters B {y | x⁻¹ * y ∈ M.directionKernel t a})

/-- For the parameter assertion the enclosing group can be removed, assuming
compatibility of reduction with the inclusion. -/
theorem motionTameParameters_of_directionKernel (hres : OriginRestrictionStatement.{i,x,y,r,u})
    (hpar : DirectionKernelParametersStatement.{i,x,y,r,u}) :
    MotionTameParametersStatement.{i,x,y,r,u} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ A B P W h C C₀ j t t₀ ht htC htC₀ hn hn₀ hj hmax hmax₀
    S₀ hs₀ hsr₀ M₀ v w hv₀ hw₀ hv hw hd a₀ b₀ ha₀ hb₀ z₀ L hL hne hstable
  obtain ⟨x, hx⟩ := hne
  obtain ⟨S, f, hf, hs, hsr⟩ := SplitChart.exists_restriction hp hr hj hs₀ hsr₀
  obtain ⟨M⟩ := originModelExistence hp hr hn S hs
  obtain ⟨a, ha, ea⟩ := hj.torus a₀
  obtain ⟨b, hb, eb⟩ := hj.torus b₀
  have ha' : C.FullShift hv a := fun χ => (congrArg Units.val (ea χ)).trans (ha₀ χ)
  have hb' : C.FullShift hw b := fun χ => (congrArg Units.val (eb χ)).trans (hb₀ χ)
  have hd' : t.FixedDirection (w - v) := fun τ χ => by rw [ht.weight, hd τ χ]
  obtain ⟨z, hz, heq⟩ := M.motionFibre_eq_coset M₀ hres hp hr hn₀ hj hs₀ hsr₀ hf ha hb hL hx
  rw [heq] at hstable ⊢
  exact hpar hp hr htC hn hmax hs hsr M (ht.position hv₀) (ht.position hw₀) hv hw hd'
    ha' hb' z hL x hz hx.2 hstable

end Langlands.Endoscopy.Weighted.Facet
