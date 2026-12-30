import Langlands.Endoscopy.Weighted.FacetWildTransfer
import Langlands.Endoscopy.Weighted.FacetNonTameSupport
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginInertiaFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof
import Langlands.Endoscopy.Weighted.FacetOriginKernelOpenProof

/-! # Matching full fixers by a common displacement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 160000

namespace Wild

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {p : ℕ} {v w z : ToralPoint D ℚ}

/-- A compatible support relation acts by a substitution on directions. In a
row supported only in the torus, the input root is tame and can stand for itself. -/
theorem Invariant.compatible (hz : Invariant R p v z) (hp : p.Prime)
    {J : Option R → Option R → Prop} (hJ : Compatible p v J) :
    ∀ a b, J a b → coordShift z a = coordShift z b := by
  classical
  choose F hF using fun a : R => hJ.row (some a)
  let f : R → R := fun a => (F a).getD a
  have ht (a : R) (h : F a = none) : ¬ p ∣ (v (D.datum.root a)).den := by
    have h' := hF a
    rw [h] at h'
    simpa [coordShift] using hJ.tame _ _ h'
  have pick (x : ToralPoint D ℚ) (hx : Direction R p v x) :
      ∃ y, Direction R p v y ∧ (∀ a b, J a b → coordShift y a = coordShift x b) ∧
        ∀ a : R, y (D.datum.root a) = x (D.datum.root (f a)) := by
    obtain ⟨y, hy, he⟩ := hJ.pull x hx
    refine ⟨y, hy, he, fun a => ?_⟩
    have h := he _ _ (hF a)
    cases ha : F a with
    | none => simpa [f, ha, coordShift, hx a (ht a ha)] using h
    | some b => simpa [f, ha, coordShift] using h
  have hf : Substitution R p v f := by
    constructor
    · intro a
      cases ha : F a with
      | none => simpa [f, ha] using hp.not_dvd_one
      | some b => simpa [f, ha, coordShift] using hJ.tame _ _ (hF a)
    · rintro q ⟨⟨x, hx⟩, hq⟩
      obtain ⟨y, hy, -, he⟩ := pick x (fun a ha => (hx a).trans (hq a ha))
      have eq (a : R) : y (D.datum.root a) = (q ∘ f) a := (he a).trans (hx (f a))
      exact ⟨⟨y, eq⟩, fun a ha => (eq a).symm.trans (hy a ha)⟩
    · rintro q ⟨⟨x, hx⟩, hq⟩ h0 a
      obtain ⟨y, -, hj, he⟩ := pick x (fun c h => (hx c).trans (hq c h))
      obtain ⟨c, hc⟩ := hJ.col (some a)
      refine (hx a).symm.trans ((hj _ _ hc).symm.trans ?_)
      cases c with
      | none => rfl
      | some b => exact (he b).trans ((hx (f b)).trans (h0 b))
  obtain ⟨y, -, hj, he⟩ := pick z hz.vanish
  intro a b hab
  refine Eq.trans ?_ (hj _ _ hab)
  cases a with
  | none => rfl
  | some a => exact ((he a).trans (hz.fixed f hf a)).symm

variable {k : Type r} [Field k] [Finite k] {t : Transport R k} {N : ℕ} {b : Words W}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P}

/-- The change of position is constant on every pair linked by any compatible
support, independently of the chart or the element acting. -/
def RespectsSupports (R : Set D.I) (p : ℕ) (v w : ToralPoint D ℚ) : Prop :=
  ∀ ⦃J : Option R → Option R → Prop⦄, Compatible p v J →
    ∀ a b, J a b → changeAt v w a = changeAt v w b

omit [Finite k] in
theorem exists_nearby_respecting_supports (hp : WaldspurgerGood N p)
    (hr : Module.finrank ℤ D.X ≤ N) {e : ℕ} (he : 0 < e) (hv : t.Position v)
    (hs : ∀ τ a, ¬ p ∣ (t.shift τ a).den) :
    ∃ w, t.Position w ∧ (∀ a : R, ¬ p ∣ (w (D.datum.root a)).den) ∧ Near R e v w ∧
      RespectsSupports R p v w := by
  obtain ⟨z, hz⟩ := exists_invariant R v hp hr
  obtain ⟨w, hw, htame, hn, heq⟩ := hz.nearby hp.1 he hv hs
  exact ⟨w, hw, htame, hn, fun _ hJ a b hab => heq a b (hz.compatible hp.1 hJ a b hab)⟩

omit [Finite k] in
private theorem active_iff (Z : Residues R k) (a : Option R) :
    Active Z a ↔ ¬ EqualAt Z 0 a := by cases a <;> rfl

theorem RespectsSupports.preserves (he : RespectsSupports R (ringChar k) v w)
    (hS : NonTameSupportStatement.{i,x,y,r,u}) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b) (hc : C.Realizes t)
    (hv : t.Position v) (f : C.Coordinates) {g : rationalPoints C.G} (hg : g ∈ C.fixer v) :
    Preserves f v w g := by
  obtain ⟨J, hJ, hact⟩ := hS hp hr hb hc hv f g hg
  intro d X X' hx a h0
  by_contra h
  obtain ⟨c, ha, hj⟩ := hact d X X' hx a ((active_iff _ _).mpr h)
  exact (active_iff _ _).mp ha (h0 c (he hJ c a hj))

private theorem point_reduction (h : OriginSurjectiveStatement.{i,x,y,r,u}) :
    GeometricPointReductionStatement.{i,x,y,r,u} :=
  geometricPointReduction_of_origin originModelExistence shiftExistence originFixerIntegral
    originInertiaFixed originFrobeniusFixed originEquivariant originKernelOpen h

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q}

/-- Compare the two reductions directly in the geometric group of one
standard grading at a position with tame root values. -/
private theorem tame_match (h₁ : OriginSurjectiveStatement.{i,x,y,r,u})
    (h₂ : OriginSurjectiveStatement.{i,x,y,r,u'}) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b) (hb' : E.NormalizedBy b)
    (hc : C.Realizes t) (hc' : E.Realizes t) (hw : t.Position w)
    (ht : ∀ a : R, ¬ ringChar k ∣ (w (D.datum.root a)).den)
    (f : C.Coordinates) (f' : E.Coordinates) {g : rationalPoints C.G} (hg : g ∈ C.fixer w) :
    ∃ g' : rationalPoints E.G, g' ∈ E.fixer w ∧ f.Matches f' w g g' := by
  obtain ⟨Γ, hΓ⟩ := standardGeometricGrading hp hr hb hc hw ht
  obtain ⟨U⟩ := point_reduction h₁ hp hr hb hc hw ht f Γ hΓ
  obtain ⟨V⟩ := point_reduction h₂ hp hr hb' hc' hw ht f' Γ hΓ
  let x : C.fixer w := ⟨g, hg⟩
  have hrange : U.red x ∈ Set.range V.red := by
    rw [V.range, ← U.range]
    exact Set.mem_range_self x
  obtain ⟨y, hy⟩ := hrange
  refine ⟨y.val, y.property, ?_⟩
  intro d X X' Y Y' hx hy' he
  have hx₁ := (hc.leading_range d hw f).le
  have hy₁ := (hc'.leading_range d hw f').le
  apply Γ.S.expand.injective
  rw [U.equivariant d x X X' hx (hx₁ ⟨X, rfl⟩) (hx₁ ⟨X', rfl⟩),
    V.equivariant d y Y Y' hy' (hy₁ ⟨Y, rfl⟩) (hy₁ ⟨Y', rfl⟩), hy, he]

end Wild

/-- Support on the two Lie algebras and surjectivity at tame positions imply
matching of the full fixers at positions with non-tame root values. -/
theorem nonTameImage_of_support (hS : NonTameSupportStatement.{i,x,y,r,u})
    (hS' : NonTameSupportStatement.{i,x,y,r,u'}) (h₁ : OriginSurjectiveStatement.{i,x,y,r,u})
    (h₂ : OriginSurjectiveStatement.{i,x,y,r,u'}) : NonTameImageStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E b t v N hp hr hb hb' hc hc' hv _ f f' g hg
  obtain ⟨e, he, hpe, ht, hf, hf'⟩ := hc.common_grid hc' f f'
  obtain ⟨w, hw, htame, hn, heq⟩ :=
    Wild.exists_nearby_respecting_supports hp hr he hv (fun τ a => (ht.1 τ a).primeDen hpe)
  have h := heq.preserves hS hp hr hb hc hv f (g := g) hg
  have hi := heq.preserves hS hp hr hb hc hv f (g := g⁻¹) (inv_mem (show g ∈ C.fixer v from hg))
  have hg' := Wild.fixes_nearby hp hr hb hc hv hw he hf hn hg h hi
  obtain ⟨g', hh', hm⟩ := Wild.tame_match h₁ h₂ hp hr hb hb' hc hc' hw htame f f' hg'
  have hh := Wild.fixes_original hp hr hb' hc' hv he hf' hn hh'
  have h' := heq.preserves hS' hp hr hb' hc' hv f' hh
  exact ⟨g', hh, Wild.transfer hc hc' hv hw hn hf hf' hg hg' hh hh' h h' hm⟩

end Langlands.Endoscopy.Weighted.Facet
