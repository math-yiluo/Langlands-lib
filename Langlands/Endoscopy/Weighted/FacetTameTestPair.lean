import Langlands.Endoscopy.Weighted.FacetTestPair
import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.FacetTameModel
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

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ}

namespace TestPinning

variable {C : LocalLevi π ρ S} {E : LocalLevi π' ρ S} (a : TestPinning C) (a' : TestPinning E)

variable {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}

/-- Use the same grade and residual group for the two model tests.
This applies after any further choices of the common word expansion. -/
theorem common_of_tame (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hM : TameCommonModelStatement.{i,x,y,r,u,u'})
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
  obtain ⟨U⟩ := hM hp hr e.fromWords.normalizedBy e'.fromWords.normalizedBy ht ht' hv
    (by simp [(CharP.char_is_prime k (ringChar k)).ne_one]) f f'
  refine ⟨hv, ((hD ht).2 f 0 0 hv).1, f, f', U,
    a.realizesTest hL hF hS hp hr hC U.full, a'.realizesTest hL' hF' hS' hp hr hE U.full', ?_⟩
  obtain ⟨L, h₁, h₂, hsplit⟩ := U.graded (by simp [(CharP.char_is_prime k (ringChar k)).ne_one])
  obtain ⟨T, htT, s, hs, he, _⟩ := hS hp hr C hC a e
  exact ⟨L, h₁, h₂, hsplit ⟨T, htT, s, hs, he⟩⟩

end TestPinning
end Langlands.Endoscopy.Weighted.Facet
