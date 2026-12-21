import Langlands.Endoscopy.Weighted.FacetPinning
import Langlands.Endoscopy.Weighted.TameQuotient

/-! # Common Lie charts from paired normalizer products -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u v g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

/-- The common finite action on the pinned character lattices gives
    the matching condition before applying the normalizer products. -/
theorem PinnedData.Matched.of_compatible
    {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : PinnedData R P} {E : PinnedData R Q} {b : C.p.base.support ≃ E.p.base.support}
    {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient F' Γ}
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {ρ : Γ →* D.datum.Aut}
    (hc : RationalKostant.Compatible π ρ C.p C.L) (he : RationalKostant.Compatible π' ρ E.p E.L)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀)
    (hi : ∀ a : C.p.base.support, C.L.index a.val = E.L.index (b a).val)
    (h : C.PairedProducts E b) : C.Matched E b := by
  refine ⟨hi, hc.pinned, he.pinned, ?_, h⟩
  rintro τ σ σ' ⟨s, hs, es⟩ ⟨s', hs', es'⟩ χ
  rw [hc.action, he.action, hπ σ τ s hs es, hπ' σ' τ s' hs' es',
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Choose one system of simple words giving Lie expansions over both fields. -/
def PinnedExpansionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : PinnedData R P} {E : PinnedData R Q} {b : C.p.base.support ≃ E.p.base.support}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → C.Matched E b →
    ∃ (w : Words R) (e : C.Expansion w) (e' : E.Expansion w), e'.b = e.b.trans b

/-- The two word expansions have a common transport. -/
def PinnedTransportStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : PinnedData R P} {E : PinnedData R Q} {b : C.p.base.support ≃ E.p.base.support}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → C.Matched E b →
    ∀ {w : Words R} (e : C.Expansion w) (e' : E.Expansion w), e'.b = e.b.trans b →
      ∃ t : Transport R k, e.chart.Realizes t ∧ e'.chart.Realizes t

/-- Determine the weight action of any realized expansion. -/
def PinnedWeightStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : PinnedData R P} {w : Words R} (e : C.Expansion w) {t : Transport R k},
    e.chart.Realizes t → C.WeightFormula t

/-- Realize the common chart data on both prescribed local groups. -/
def PinnedInitialStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : PinnedData R P} {E : PinnedData R Q} {b : C.p.base.support ≃ E.p.base.support}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → C.Matched E b →
    ∃ (w : Words R) (e : C.Expansion w) (e' : E.Expansion w) (t : Transport R k),
      e'.b = e.b.trans b ∧ e.chart.Realizes t ∧ e'.chart.Realizes t ∧
        C.WeightFormula t ∧ E.WeightFormula t

theorem pinnedInitial_of_pieces (hE : PinnedExpansionStatement.{i,x,y,r,u,v})
    (hT : PinnedTransportStatement.{i,x,y,r,u,v}) (h : PinnedWeightStatement.{i,x,y,r,u})
    (h' : PinnedWeightStatement.{i,x,y,r,v}) : PinnedInitialStatement.{i,x,y,r,u,v} := by
  intro D R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E b N hp hr hm
  obtain ⟨w, e, e', hb⟩ := hE hp hr hm
  obtain ⟨t, hc, he⟩ := hT hp hr hm e e' hb
  exact ⟨w, e, e', t, hb, hc, he, h e hc, h' e' he⟩

end Langlands.Endoscopy.Weighted.Facet
