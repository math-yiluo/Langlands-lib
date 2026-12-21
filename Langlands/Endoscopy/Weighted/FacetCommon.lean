import Langlands.Endoscopy.Weighted.FacetModel
import Langlands.Endoscopy.Weighted.FacetInitial
import Langlands.Endoscopy.Weighted.FacetDenominator
import Langlands.Endoscopy.Weighted.FacetDescent
import Langlands.Endoscopy.Weighted.FacetPullback
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.FacetGradeRestriction

/-! # Common models at all fixed positions and restriction with unchanged grid -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {e N : ℕ}

/-- A single grid for the coordinates and transport, and full compact
reductions on the same grades at every fixed position. -/
structure CommonFacets (C : Chart R P) (E : Chart R Q) (w : Words W) (t : Transport R k) (e : ℕ) where
  f : C.Coordinates
  g : E.Coordinates
  norm : C.NormalizedBy w
  norm' : E.NormalizedBy w
  real : C.Realizes t
  real' : E.Realizes t
  pos : 0 < e
  tame : ¬ ringChar k ∣ e
  grid : t.Grid e
  gridded : f.Gridded e
  gridded' : g.Gridded e
  finite (v : ToralPoint D ℚ) (d : ℚ) : t.Position v → Finite (t.grade v d)
  model (v : ToralPoint D ℚ) : t.Position v → CommonModel f g t v

namespace CommonFacets

variable (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hW : WeightImageStatement.{i,x,y,r,u})
    (hB : DenominatorStatement.{i,x,y,r,u}) (hB' : DenominatorStatement.{i,x,y,r,u'})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)

include hD hD' hW hB hB' hM hp hr in
/-- Assemble the common model for normalized realizations of one transport. -/
theorem of_charts (hc : C.NormalizedBy w) (he : E.NormalizedBy w)
    (ht : C.Realizes t) (ht' : E.Realizes t) : ∃ e, Nonempty (CommonFacets C E w t e) := by
  obtain ⟨f⟩ := (hD ht).1
  obtain ⟨g⟩ := (hD' ht').1
  obtain ⟨n, hn, hpn, hg, hf, hg'⟩ := Chart.Coordinates.common_grid t f g (hW ht)
    (hB ht f) (hB' ht' g)
  exact ⟨n, ⟨⟨f, g, hc, he, ht, ht', hn, hpn, hg, hf, hg',
    fun v d hv => ((hD ht).2 f v d hv).1,
    fun _ hv => (hM hp hr hc he ht ht' hv f g).some⟩⟩⟩

include hD hD' hW hB hB' hM hp hr in
/-- Start directly with the paired normalizer corrections. -/
theorem of_matched (hI : PinnedInitialStatement.{i,x,y,r,u,u'})
    {U : PinnedData R P} {V : PinnedData R Q} {b : U.p.base.support ≃ V.p.base.support}
    (hm : U.Matched V b) :
    ∃ (w : Words R) (a : U.Expansion w) (a' : V.Expansion w) (t : Transport R k) (e : ℕ),
      a'.b = a.b.trans b ∧ U.WeightFormula t ∧ V.WeightFormula t ∧
        Nonempty (CommonFacets a.chart a'.chart w t e) := by
  obtain ⟨w, a, a', t, hb, ht, ht', hu, hv⟩ := hI hp hr hm
  obtain ⟨e, h⟩ := of_charts hD hD' hW hB hB' hM hp hr a.fromWords.normalizedBy
    a'.fromWords.normalizedBy ht ht'
  exact ⟨w, a, a', t, e, hb, hu, hv, h⟩

variable (Z : CommonFacets C E w t e) (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Position v)

/-- Compare the two actual rational Lie quotients through their common grade. -/
def compareQuotient :
    (Z.f.lattice v d ⧸ (Z.f.strict v d).comap (Z.f.lattice v d).subtype) ≃+
    (Z.g.lattice v d ⧸ (Z.g.strict v d).comap (Z.g.lattice v d).subtype) :=
  (Z.f.quotient v d t ((Z.model v hv).left.range_eq d)).trans
    (Z.g.quotient v d t ((Z.model v hv).right.range_eq d)).symm

theorem compare_mk_iff (X : Z.f.lattice v d) (Y : Z.g.lattice v d) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y ↔
    Z.f.reduce v d t ((Z.model v hv).left.range_eq d).le X =
      Z.g.reduce v d t ((Z.model v hv).right.range_eq d).le Y := by
  rw [compareQuotient, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  rfl

/-- Equal residual elements preserve the comparison on representatives. -/
theorem compare_smul (X : Z.f.lattice v d) (Y : Z.g.lattice v d)
    (hxy : Z.compareQuotient v d hv (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y)
    (a : (Z.model v hv).left.K) (b : (Z.model v hv).right.K)
    (hab : (Z.model v hv).left.red a = (Z.model v hv).right.red b) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk
      (⟨a.val • X.val, (Z.model v hv).left.stable d a X⟩ : Z.f.lattice v d)) =
    QuotientAddGroup.mk (⟨b.val • Y.val, (Z.model v hv).right.stable d b Y⟩ : Z.g.lattice v d) := by
  rw [Z.compare_mk_iff v d hv] at hxy ⊢
  rw [(Z.model v hv).left.equivariant d a X, (Z.model v hv).right.equivariant d b Y, hab, hxy]

include hp hr in
/-- One upper endpoint for the two closure comparisons, with a denominator
independent of the starting point and depth. -/
theorem upper (hG : FixedEndpointStatement.{i,x,y,r})
    (hP : PullbackStatement.{i,x,y,r,u}) (hP' : PullbackStatement.{i,x,y,r,u'}) :
    ∃ n : ℕ, 0 < n ∧ ∀ v d (h : t.Admissible v d),
      ∃ (u : ToralPoint D ℚ) (s : ℚ) (hu : t.Upper e v d u s), OnGrid n s ∧
      Z.f.ClosureAt t v d u s h.1 hu.1.1 ((Z.model v h.1).left.range_eq d).le
        ((Z.model u hu.1.1).left.range_eq s).le ∧
      Z.g.ClosureAt t v d u s h.1 hu.1.1 ((Z.model v h.1).right.range_eq d).le
        ((Z.model u hu.1.1).right.range_eq s).le := by
  obtain ⟨n, hn, hu⟩ := hG R e Z.pos
  refine ⟨n, hn, ?_⟩
  intro v d h
  obtain ⟨u, s, H, hs⟩ := hu hp hr Z.tame t Z.grid v d h
  exact ⟨u, s, H, hs,
    (hP Z.f e Z.gridded t v d u s h.1 H.1.1 ((Z.model v h.1).left.range_eq d).le
      ((Z.model u H.1.1).left.range_eq s).le H.2.2.1).1,
    (hP' Z.g e Z.gridded' t v d u s h.1 H.1.1 ((Z.model v h.1).right.range_eq d).le
      ((Z.model u H.1.1).right.range_eq s).le H.2.2.1).1⟩

/-- The same arbitrarily small move works for both fields and every
weight-two vector of the old grade. -/
theorem nearby (hG : NearbyStepStatement.{i,x,y,r}) (hP : PullbackStatement.{i,x,y,r,u})
    (hP' : PullbackStatement.{i,x,y,r,u'}) (h : t.Admissible v d)
    (m : D.X →ₗ[ℤ] ℤ) (hm : t.Direction m) (ε : ℚ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ ¬ ringChar k ∣ δ.den ∧
      ∃ h' : t.Admissible (step v m δ) (d + 2 * δ),
        CellClosure (cuts R) e (step v m δ, d + 2 * δ) (v, d) ∧
        ∀ X : t.grade v d, t.weightTwo v d m X →
          Z.f.MoveAt t v d (step v m δ) (d + 2 * δ) h.1 h'.1
            ((Z.model v h.1).left.range_eq d).le
            ((Z.model _ h'.1).left.range_eq _).le m X ∧
          Z.g.MoveAt t v d (step v m δ) (d + 2 * δ) h.1 h'.1
            ((Z.model v h.1).right.range_eq d).le
            ((Z.model _ h'.1).right.range_eq _).le m X := by
  obtain ⟨δ, hδ, hl, hden, h', hc⟩ := hG t e Z.pos v d h m hm ε hε
  refine ⟨δ, hδ, hl, hden, h', hc, fun X hx => ?_⟩
  exact ⟨(hP Z.f e Z.gridded t _ _ v d h'.1 h.1 ((Z.model _ h'.1).left.range_eq _).le
    ((Z.model v h.1).left.range_eq d).le hc).2 m δ hδ rfl rfl X hx,
    (hP' Z.g e Z.gridded' t _ _ v d h'.1 h.1 ((Z.model _ h'.1).right.range_eq _).le
    ((Z.model v h.1).right.range_eq d).le hc).2 m δ hδ rfl rfl X hx⟩

end CommonFacets

omit [Finite k] in
theorem Transport.Restricts.grid {s : Transport S k} {h : S ⊆ R} (hs : t.Restricts s h)
    (hg : t.Grid e) : s.Grid e := by
  refine ⟨fun τ a => ?_, ?_⟩
  · rw [hs.shift]
    exact hg.1 τ _
  · have he : s.weight = t.weight := funext hs.weight
    rw [he]
    exact hg.2

theorem Chart.Coordinates.Restricts.gridded {L : Chart S P} {j : L.G ⟶ C.G}
    {f : C.Coordinates} {b : L.Coordinates} {h : S ⊆ R}
    (hf : f.Restricts b h j) (hg : f.Gridded e) : b.Gridded e := by
  constructor
  · intro X χ s hs
    apply hg.1 (Lie.targetMapLinear j F X) χ
    rw [hf.coords]
    exact hs
  · intro X a s hs
    apply hg.2 (Lie.targetMapLinear j F X) (Set.inclusion h a)
    rw [hf.coords]
    simpa only [insertRoots_inclusion] using hs

/-- Simultaneous passage to the two given reductive subgroups. The word
normalization, grid denominator and retained coordinates are inherited. -/
theorem CommonFacets.subsystems (Z : CommonFacets C E w t e)
    (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hS : SubsystemStatement.{i,x,y,r,u}) (hS' : SubsystemStatement.{i,x,y,r,u'})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] {j : H ⟶ C.G}
    {H' : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H'.X.hom] {j' : H' ⟶ E.G}
    (hc : C.Subsystem S j) (he : E.Subsystem S j') :
    ∃ (L : Chart S P) (L' : Chart S Q) (i : L.G ≅ H) (i' : L'.G ≅ H')
      (s : Transport S k) (Y : CommonFacets L L' w s e), t.Restricts s hc.subset ∧
      C.Restricts L hc.subset (i.hom ≫ j) ∧ E.Restricts L' he.subset (i'.hom ≫ j') ∧
      Z.f.Restricts Y.f hc.subset (i.hom ≫ j) ∧ Z.g.Restricts Y.g he.subset (i'.hom ≫ j') := by
  obtain ⟨L, i, s, hl, hs, hL, hf⟩ := hS Z.real hc
  obtain ⟨L', i', s', hl', hs', hL', hg⟩ := hS' Z.real' he
  obtain rfl := hs.unique hs'
  obtain ⟨b⟩ := (hD hL).1
  obtain ⟨b'⟩ := (hD' hL').1
  have hn := Z.norm.restrict hl
  have hn' := Z.norm'.restrict hl'
  let Y : CommonFacets L L' w s e :=
    ⟨b, b', hn, hn', hL, hL', Z.pos, Z.tame, hs.grid Z.grid,
      (hf Z.f b).gridded Z.gridded, (hg Z.g b').gridded Z.gridded',
      fun v d hv => ((hD hL).2 b v d hv).1,
      fun _ hv => (hM hp hr hn hn' hL hL' hv b b').some⟩
  exact ⟨L, L', i, i', s, Y, hs, hl, hl', hf Z.f b, hg Z.g b'⟩

end Langlands.Endoscopy.Weighted.Facet
