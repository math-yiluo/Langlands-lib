import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.FacetModel
import Langlands.Endoscopy.Weighted.FacetDescent

/-! # Common hyperspecial tests after alignment of the simple roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

local notation "K" => SeparableClosure F

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ}

theorem reduce_one_at_zero (P : TameGrading B) :
    P.graded.reduce 0 ⟨1, (P.graded.mem_piece _ _).mpr (by simp)⟩ = 1 := by
  have hp := CharP.char_is_prime k (ringChar k)
  have ht : ¬ ringChar k ∣ (0 : ℚ).den := by simp [hp.ne_one]
  obtain ⟨hx, he⟩ := P.reduce_eq 0 ht ⟨1, (P.graded.mem_piece _ _).mpr (by simp)⟩
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← he, map_one B.residue.symm, map_one (fixedFieldResidueInclusion F)]
  have h : (⟨(1 : B.tameField).val / B.power 0 ht, hx⟩ : sepClosureIntegers F) = 1 := by
    apply Subtype.ext
    simp [TameFrame.power]
  exact (congrArg (IsLocalRing.residue (sepClosureIntegers F)) h).trans (map_one _)

section Identity

variable {R : Set D.I} {U : PinnedData R P} {V : PinnedData R Q}

/-- The identity corrections admit the empty simple word on each side. -/
theorem PinnedData.matched_of_one (hU : U.g = 1) (hV : V.g = 1)
    (hu : RationalKostant.Compatible π ρ U.p U.L) (hv : RationalKostant.Compatible π' ρ V.p V.L)
    (b : U.p.base.support ≃ V.p.base.support) (hi : ∀ a, U.L.index a.val = V.L.index (b a).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    U.Matched V b := by
  apply PinnedData.Matched.of_compatible hu hv hπ hπ' hi
  refine ⟨fun σ _ => by rw [hU, smul_one], fun σ _ => by rw [hV, smul_one], ?_⟩
  intro τ σ σ' _ _
  refine ⟨1, 1, [], ?_, ?_, ?_⟩
  · simp [hU, MonObj.one_comp]
  · simp [hV, MonObj.one_comp]
  intro χ
  refine ⟨1, 1, ?_, ?_, ?_⟩
  · rw [Lie.characterValue, MonObj.one_comp, map_one]
    rfl
  · rw [Lie.characterValue, MonObj.one_comp, map_one]
    rfl
  · exact SameGradedTerm.of_nonzero one_ne_zero (reduce_one_at_zero P) (reduce_one_at_zero Q)

/-- The character action is the action through the unramified quotient. -/
theorem PinnedData.weight_of_one (hU : U.g = 1) (hu : RationalKostant.Compatible π ρ U.p U.L)
    (hπ : B.MatchesQuotient π.proj π₀) {t : Transport R k} (h : U.WeightFormula t)
    (τ : TameOperator k) (χ : D.X) : t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ := by
  obtain ⟨σ, hs⟩ := exists_realizedBy B τ
  have he := h τ σ hs 1 [] (by simp [hU, MonObj.one_comp]) χ
  obtain ⟨s, hr, eq⟩ := hs
  apply U.L.weight.injective
  rw [show simpleWord U.p.toSplitPinning [] = 1 from rfl, one_smul, hu.action, hπ σ τ s hr eq] at he
  exact he

end Identity

namespace TestPinning

variable {C : LocalLevi π ρ S} {E : LocalLevi π' ρ S} (a : TestPinning C) (a' : TestPinning E)

theorem matched (b : a.p.base.support ≃ a'.p.base.support)
    (hi : ∀ j : a.p.base.support, a.L.index j.val = a'.L.index (b j).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    (a.data P).Matched (a'.data Q) b :=
  PinnedData.matched_of_one (U := a.data P) (V := a'.data Q) rfl rfl a.compatible a'.compatible
    b hi hπ hπ'

theorem weight (hπ : B.MatchesQuotient π.proj π₀) {t : Transport (Set.univ : Set D.I) k}
    (h : (a.data P).WeightFormula t) (τ : TameOperator k) (χ : D.X) :
    t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ :=
  PinnedData.weight_of_one (U := a.data P) rfl a.compatible hπ h τ χ

/-- Existence of a single transport at the origin, with specified weights. -/
theorem paired (hI : PinnedInitialStatement.{i,x,y,r,u,u'})
    (hL : TestLatticeStatement.{i,x,y,r,u,g}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (hC : C.Integral)
    (b : a.p.base.support ≃ a'.p.base.support)
    (hi : ∀ j : a.p.base.support, a.L.index j.val = a'.L.index (b j).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    ∃ (w : Words (Set.univ : Set D.I)) (e : (a.data P).Expansion w)
        (e' : (a'.data Q).Expansion w) (t : Transport (Set.univ : Set D.I) k),
      e'.b = e.b.trans b ∧ e.chart.Realizes t ∧ e'.chart.Realizes t ∧ t.Position 0 ∧
        ∀ τ χ, t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ := by
  obtain ⟨w, e, e', t, hb, ht, ht', hf, _⟩ :=
    hI hp hr (a.matched (P := P) (Q := Q) a' b hi hπ hπ')
  exact ⟨w, e, e', t, hb, ht, ht', Transport.position_zero_iff.mpr ((hL hp hr C hC a e).2 t ht),
    a.weight hπ hf⟩

variable {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}

open scoped Classical in
/-- Identification of the compact and constant test for one of the
two reductions, with the original integral model as a special base. -/
def RealizesTest {a : TestPinning C} {e : (a.data P).Expansion w}
    {f : e.chart.Coordinates} {M : Residual t 0} (U : Compact f M) : Prop :=
  (∃ b : e.chart.Base 0, b.model = C.B) ∧ U.K = C.B.integralPoints ∧
  (fun x => if hx : x ∈ f.lattice 0 0 then
    (fun _ : t.grade 0 0 => (1 : ℂ)) (f.reduce 0 0 t (U.range_eq 0).le ⟨x, hx⟩) else 0) =
  (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ))

theorem realizesTest (hL : TestLatticeStatement.{i,x,y,r,u,g})
    (hF : TestFixerStatement.{i,x,y,r,u,g}) (hS : TestSpecialStatement.{i,x,y,r,u,g})
    {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) {e : (a.data P).Expansion w} {f : e.chart.Coordinates}
    {M : Residual t 0} {U : Compact f M} (hu : U.Full) :
    RealizesTest (e := e) U := by
  refine ⟨⟨testBase hF hS hp hr C hC a e, rfl⟩, ?_,
    test_indicator hL hp hr C hC a e f (U.range_eq 0).le⟩
  exact Subgroup.ext fun g => (hu g).trans (hF hp hr C hC a e g).symm

/-- Use the same grade and residual group for the two model tests.
This applies after any further choices of the common word expansion. -/
theorem common (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hL : TestLatticeStatement.{i,x,y,r,u,g}) (hL' : TestLatticeStatement.{i,x,y,r,u',g})
    (hF : TestFixerStatement.{i,x,y,r,u,g}) (hF' : TestFixerStatement.{i,x,y,r,u',g})
    (hS : TestSpecialStatement.{i,x,y,r,u,g}) (hS' : TestSpecialStatement.{i,x,y,r,u',g})
    {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Integral) (hE : E.Integral)
    (e : (a.data P).Expansion w) (e' : (a'.data Q).Expansion w)
    (ht : e.chart.Realizes t) (ht' : e'.chart.Realizes t) :
    t.Position 0 ∧ Finite (t.grade 0 0) ∧
    ∃ (f : e.chart.Coordinates) (f' : e'.chart.Coordinates) (U : CommonModel f f' t 0),
      RealizesTest (e := e) U.left ∧ RealizesTest (e := e') U.right ∧
      ∃ L : U.M.Grading, U.left.NilpotentSupport L ∧ U.right.NilpotentSupport L ∧ L.Split := by
  have hv : t.Position 0 := Transport.position_zero_iff.mpr ((hL hp hr C hC a e).2 t ht)
  obtain ⟨f⟩ := (hD ht).1
  obtain ⟨f'⟩ := (hD' ht').1
  obtain ⟨U⟩ := hM hp hr e.fromWords.normalizedBy e'.fromWords.normalizedBy ht ht' hv f f'
  refine ⟨hv, ((hD ht).2 f 0 0 hv).1, f, f', U,
    a.realizesTest hL hF hS hp hr hC U.full, a'.realizesTest hL' hF' hS' hp hr hE U.full', ?_⟩
  obtain ⟨L, h₁, h₂, hsplit⟩ := U.graded (by simp [(CharP.char_is_prime k (ringChar k)).ne_one])
  obtain ⟨T, htT, s, hs, he, _⟩ := hS hp hr C hC a e
  exact ⟨L, h₁, h₂, hsplit ⟨T, htT, s, hs, he⟩⟩

end TestPinning
end Langlands.Endoscopy.Weighted.Facet
