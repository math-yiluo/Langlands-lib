import Langlands.Endoscopy.Weighted.FacetFamilyOrigin
import Langlands.Endoscopy.Weighted.FacetNearbySum
import Langlands.Endoscopy.Weighted.FacetAcrossProof
import Langlands.Endoscopy.Weighted.FacetRechartProof
import Langlands.Endoscopy.Weighted.FacetTameModelAssembly
import Langlands.Endoscopy.Weighted.FacetSubsystemTorus
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof
import Langlands.Endoscopy.Weighted.FacetSubsystemRepinning

/-! # Common graded Lie facets from matching normalizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {N e : ℕ} {w : Words W} {t : Transport R k} {C : Chart R P} {E : Chart R Q}

/-- Retain prescribed rational coordinates and a common tame grid in the two charts. -/
def TameCommonFacets.ofGrid
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : C.NormalizedBy w) (hn' : E.NormalizedBy w)
    (hc : C.Realizes t) (he : E.Realizes t) (f : C.Coordinates) (g : E.Coordinates)
    (hpos : 0 < e) (htame : ¬ ringChar k ∣ e) (hg : t.Grid e)
    (hf : f.Gridded e) (hg' : g.Gridded e) : TameCommonFacets C E w t e where
  f := f
  g := g
  norm := hn
  norm' := hn'
  real := hc
  real' := he
  pos := hpos
  tame := htame
  grid := hg
  gridded := hf
  gridded' := hg'
  finite v d _ := finiteGrade t v d
  model _ hv ha := (tameCommonModel hp hr hn hn' hc he hv ha f g).some

/-- The two pinnings determine compatible expansions with a common model.
Either chart determines the transport uniquely. -/
theorem PinnedData.Matched.commonFacets
    {U : PinnedData R P} {V : PinnedData R Q} {b : U.p.base.support ≃ V.p.base.support}
    (hm : U.Matched V b) (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    ∃ (w : Words R) (a : U.Expansion w) (a' : V.Expansion w) (t : Transport R k) (e : ℕ),
      a'.b = a.b.trans b ∧ U.WeightFormula t ∧ V.WeightFormula t ∧
      (∀ s, a.chart.Realizes s ↔ s = t) ∧ (∀ s, a'.chart.Realizes s ↔ s = t) ∧
      Nonempty (TameCommonFacets a.chart a'.chart w t e) := by
  obtain ⟨w, a, a', t, hb, hu, hv, hl, hr', f, g, e, he, ht, hgrid, hf, hg⟩ :=
    hm.exists_common_grid hp hr
  exact ⟨w, a, a', t, e, hb, hu, hv, hl, hr',
    ⟨TameCommonFacets.ofGrid hp hr a.fromWords.normalizedBy a'.fromWords.normalizedBy
      ((hl t).mpr rfl) ((hr' t).mpr rfl) f g he ht hgrid hf hg⟩⟩

/-- Restrict on the two original subgroups. Every other placement uses the
same transport and grid with the same quotient comparison and reductions. -/
theorem TameCommonFacets.onSubsystems (Z : TameCommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] {j : H ⟶ C.G}
    {H' : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H'.X.hom] {j' : H' ⟶ E.G}
    (h : C.Subsystem S j) (h' : E.Subsystem S j') :
    ∃ (s : Transport S k)
      (Y : TameCommonFacets (h.placement.chart h) (h'.placement.chart h') w s e),
      Z.Restricts Y h.subset j j' ∧
      ∀ (c : C.Placement j) (c' : E.Placement j'), Z.Restricts (Y.repin c c') h.subset j j' := by
  obtain ⟨s, Y, r⟩ := Z.restrict descent descent subsystemTransportStatement
    subsystemTransportStatement subsystemLatticeStatement subsystemLatticeStatement
    tameCommonModel hp hr (h.placement.restricts h) (h'.placement.restricts h')
  exact ⟨s, Y, r, fun c c' => r.repin c c'⟩

open Plancherel in
/-- Change the torus on both sides and restrict the resulting ambient model.
The new models are independent of the positions used for the rational moves. -/
theorem TameCommonFacets.movedSubsystems (Z : TameCommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {L : Chart S P} {L' : Chart S Q} {h : S ⊆ R} {j : L.G ⟶ C.G} {j' : L'.G ⟶ E.G}
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j')
    {g : GeometricLie.Points (SeparableClosure F) L.G}
    {g' : GeometricLie.Points (SeparableClosure F') L'.G}
    (hg : L.PairedTransporters L' g g') :
    ∃ (q : Transport R k) (s : Transport S k) (e' : ℕ)
      (Z' : TameCommonFacets (C.rechart (g ≫ j.hom.hom)) (E.rechart (g' ≫ j'.hom.hom)) w q e')
      (Y : TameCommonFacets (L.rechart g) (L'.rechart g') w s e'),
      (∀ τ, (t.weight τ).symm.trans (q.weight τ) ∈ leviWeyl D S) ∧
      Z'.Restricts Y h j j' ∧
      ∀ (v z : ToralPoint D ℚ) (d : ℚ), t.Admissible v d → q.Admissible z d →
        (∃ n, C.CarriesTo (g ≫ j.hom.hom) v z n) →
        ∃ (τ : s.grade z d →+ t.grade v d) (n : rationalPoints C.G) (n' : rationalPoints E.G),
          C.CarriesTo (g ≫ j.hom.hom) v z n ∧ E.CarriesTo (g' ≫ j'.hom.hom) v z n' ∧
          Z.Embeds Y j j' n n' τ := by
  obtain ⟨q, e', ⟨Z'⟩, hk, hk', hw⟩ := Z.rechart hp hr hj hj' hg facetRechart descent descent
    weightImageStatement denominatorStatement denominatorStatement tameCommonModel
  obtain ⟨s, Y, r⟩ := Z'.restrict descent descent subsystemTransportStatement
    subsystemTransportStatement subsystemLatticeStatement subsystemLatticeStatement
    tameCommonModel hp hr hk hk'
  exact ⟨q, s, e', Z', Y, hw, r, fun _ _ _ hv hz hm =>
    Z.across hp hr hj hj' hg facetAcross r hv hz hm⟩

namespace TestPinning

attribute [local instance] affineBaseChange

variable {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient F' Γ} {ρ : Γ →* D.datum.Aut}
  {J : LocalLevi π ρ S} {J' : LocalLevi π' ρ S}
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

/-- At integral origins, the same common model supplies the original tests,
the split grading and the identical image of the two integral actions. -/
theorem pairedFacets
    (a : TestPinning J) (a' : TestPinning J') (P : TameGrading B) (Q : TameGrading B')
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hJ : J.Integral) (hJ' : J'.Integral) (b : a.p.base.support ≃ a'.p.base.support)
    (hi : ∀ j : a.p.base.support, a.L.index j.val = a'.L.index (b j).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    ∃ (w : Words (Set.univ : Set D.I)) (t : Transport (Set.univ : Set D.I) k)
      (O : a.Origin P w t) (O' : a'.Origin Q w t) (e : ℕ)
      (Z : TameCommonFacets O.e.chart O'.e.chart w t e),
      O'.e.b = O.e.b.trans b ∧ (∀ τ χ, t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ) ∧
      Z.f = O.f ∧ Z.g = O'.f ∧
      Z.tests 0 0 O.zero.1 (fun _ => 1) =
        ((RationalLie.lattice J.B).indicator (fun _ => (1 : ℂ)),
         (RationalLie.lattice J'.B).indicator (fun _ => (1 : ℂ))) ∧
      RealizesTest (e := O.e) (Z.atAdmissible O.zero).left ∧
      RealizesTest (e := O'.e) (Z.atAdmissible O.zero).right ∧
      (Z.grading O.zero).Split ∧
      Finite (integralPerm hp hr hJ O.real O.f).range ∧
      (integralPerm hp hr hJ O.real O.f).range = (integralPerm hp hr hJ' O'.real O'.f).range := by
  obtain ⟨w, t, O, O', hb, hw, _, e, he, ht, hg, hf, hg'⟩ :=
    pairedOrigins a a' P Q hp hr hJ hJ' b hi hπ hπ'
  let Z := TameCommonFacets.ofGrid hp hr O.e.fromWords.normalizedBy O'.e.fromWords.normalizedBy
    O.real O'.real O.f O'.f he ht hg hf hg'
  let U := Z.atAdmissible O.zero
  exact ⟨w, t, O, O', e, Z, hb, hw, rfl, rfl, Prod.ext O.indicator O'.indicator,
    O.realizesTest U.full, O'.realizesTest U.full', Z.grading_split O.zero O.maxApartment,
    O.actions O' hp hr hJ hJ' U⟩

end TestPinning
end Langlands.Endoscopy.Weighted.Facet
