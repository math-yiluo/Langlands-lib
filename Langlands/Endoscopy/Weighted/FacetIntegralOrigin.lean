import Langlands.Endoscopy.Weighted.FacetMatchedTransport
import Langlands.Endoscopy.Weighted.FacetIntegralAction
import Langlands.Endoscopy.Weighted.FacetHyperspecialSpecialProof
import Langlands.Endoscopy.Weighted.FacetTestPair

/-! # Paired hyperspecial origins for integral test pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.TestPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {C : LocalLevi π ρ S} {a : TestPinning C}
  {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k} {N : ℕ}

/-- A chart with the given model at its special origin and the integral
indicator realized by the constant finite test. -/
structure Origin (a : TestPinning C) (P : TameGrading B) (w : Words (Set.univ : Set D.I))
    (t : Transport (Set.univ : Set D.I) k) where
  e : (a.data P).Expansion w
  real : e.chart.Realizes t
  zero : t.Admissible 0 0
  base : e.chart.Base 0
  model : base.model = C.B
  f : e.chart.Coordinates
  lattice : (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B
  indicator : real.inflate f zero.1 (fun _ : t.grade 0 0 => 1) =
    (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ))

/-- Every realized test expansion on an integral datum has this origin. -/
def origin (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (e : (a.data P).Expansion w) (ht : e.chart.Realizes t) :
    a.Origin P w t where
  e := e
  real := ht
  zero := origin_admissible hp hr hC ht
  base := testBase testFixer testSpecialStatement hp hr C hC a e
  model := rfl
  f := ht.coordinates
  lattice := (testLatticeStatement hp hr C hC a e).1 ht.coordinates
  indicator := (inflate_integral_iff hp hr hC ht ht.coordinates _ _).mpr rfl

namespace Origin

variable (O : a.Origin P w t)

theorem maxApartment : O.e.chart.MaxApartment := by
  obtain ⟨T, hT, j, hj, hs, _⟩ := O.base.special
  exact ⟨T, hT, j, hj, hs⟩

/-- Every full compact in these coordinates gives the prescribed model test. -/
theorem realizesTest {M : Residual t 0} {U : Compact O.f M} (hu : U.Full) :
    RealizesTest (e := O.e) U := by
  refine ⟨⟨O.base, O.model⟩, ?_, O.indicator⟩
  rw [← O.model]
  exact Subgroup.ext fun g => (hu g).trans (O.base.points g).symm

end Origin

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ} {E : LocalLevi π' ρ S} {a' : TestPinning E}
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

/-- Common words, descent, grade and grid, with both original models
as the special bases. -/
theorem pairedOrigins (a : TestPinning C) (a' : TestPinning E)
    (P : TameGrading B) (Q : TameGrading B')
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (hE : E.Integral) (b : a.p.base.support ≃ a'.p.base.support)
    (hi : ∀ j : a.p.base.support, a.L.index j.val = a'.L.index (b j).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    ∃ (w : Words (Set.univ : Set D.I)) (t : Transport (Set.univ : Set D.I) k)
        (O : a.Origin P w t) (O' : a'.Origin Q w t),
      O'.e.b = O.e.b.trans b ∧ (∀ τ χ, t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ) ∧
      Finite (t.grade 0 0) ∧
      ∃ n : ℕ, 0 < n ∧ ¬ ringChar k ∣ n ∧ t.Grid n ∧ O.f.Gridded n ∧ O'.f.Gridded n := by
  have hm := a.matched (P := P) (Q := Q) a' b hi hπ hπ'
  obtain ⟨w, e, e', hb⟩ := pinnedExpansion hp hr hm
  have hl := hm.left hp hr e e' hb
  have hr' := hm.right hp hr e e' hb
  exact ⟨w, _, origin hp hr hC e hl, origin hp hr hE e' hr', hb,
    a.weight hπ (pinnedWeight e hl), finiteGrade _ 0 0,
    hl.common_grid hr' hl.coordinates hr'.coordinates⟩

/-- At these two origins, a common model uses the actual integral subgroups
and one grading with split comparison for both orbit conditions. -/
theorem Origin.common (O : a.Origin P w t) (O' : a'.Origin Q w t)
    (U : CommonModel O.f O'.f t 0) :
    RealizesTest (e := O.e) U.left ∧ RealizesTest (e := O'.e) U.right ∧
    ∃ L : U.M.Grading, U.left.NilpotentSupport L ∧ U.right.NilpotentSupport L ∧ L.Split := by
  obtain ⟨L, hl, hr, hs⟩ := U.graded O.zero.tame_roots
  exact ⟨O.realizesTest U.full, O'.realizesTest U.full', L, hl, hr, hs O.maxApartment⟩

/-- The two integral subgroups act through the same finite permutation group. -/
theorem Origin.actions (O : a.Origin P w t) (O' : a'.Origin Q w t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (hE : E.Integral) (U : CommonModel O.f O'.f t 0) :
    Finite (integralPerm hp hr hC O.real O.f).range ∧
      (integralPerm hp hr hC O.real O.f).range = (integralPerm hp hr hE O'.real O'.f).range :=
  ⟨finite_integralPerm_range hp hr hC O.real O.f,
    integralPerm_range_eq hp hr hC O.real O.f hE O'.real O'.f U⟩

end Langlands.Endoscopy.Weighted.Facet.TestPinning
