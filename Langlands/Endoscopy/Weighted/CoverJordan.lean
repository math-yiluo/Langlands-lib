import Langlands.Endoscopy.Weighted.CoverLevi
import Langlands.Endoscopy.Weighted.PinnedLogarithmProof
import Langlands.Endoscopy.Weighted.TwistedLogDiscriminantProof

/-! # Twisted Jordan coordinates in the rational class charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,e,l} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

/-- A change of twisted coordinates carrying the hyperspecial coset onto the
one in the regular presentation. The image of the origin may vary in that coset. -/
structure TwistChart (U : TwistedUnit B) (V : TwistedUnit Q.R.space) where
  ambient : rationalPoints G ≃ₜ* Q.R.G
  space : X ≃ Q.R.X
  left : ∀ g ξ, space (B.left g ξ) = Q.R.space.left (ambient g) (space ξ)
  right : ∀ ξ g, space (B.right ξ g) = Q.R.space.right (space ξ) (ambient g)
  level : V.K.comap ambient.toMonoidHom = U.K
  origin : ∃ k ∈ V.K, Q.R.space.left k V.origin = space U.origin

namespace TwistChart

variable {V : TwistedUnit Q.R.space} (E : TwistChart U V)

theorem mem (g : rationalPoints G) : E.ambient g ∈ V.K ↔ g ∈ U.K := by
  rw [← E.level]
  rfl

theorem conj (g : rationalPoints G) (ξ : X) :
    E.space (B.conj g ξ) = Q.R.space.conj (E.ambient g) (E.space ξ) := by
  rw [TwistedSpace.conj, TwistedSpace.conj, E.right, E.left, map_inv]

theorem test (ξ : X) : V.test Q.R.space (E.space ξ) = U.test B ξ := by
  classical
  obtain ⟨k, hk, he⟩ := E.origin
  have h : E.space ξ ∈ (fun t => Q.R.space.left t V.origin) '' (V.K : Set Q.R.G) ↔
      ξ ∈ (fun g => B.left g U.origin) '' (U.K : Set (rationalPoints G)) := by
    constructor
    · rintro ⟨t, ht, ht'⟩
      obtain ⟨g, hg⟩ := E.ambient.surjective (t * k⁻¹)
      refine ⟨g, (E.mem g).mp (hg.symm ▸ V.K.mul_mem ht (V.K.inv_mem hk)), E.space.injective ?_⟩
      change E.space (B.left g U.origin) = _
      rw [E.left, ← he, hg, ← Q.R.space.mul_left, inv_mul_cancel_right]
      exact ht'
    · rintro ⟨g, hg, rfl⟩
      refine ⟨E.ambient g * k, V.K.mul_mem ((E.mem g).mpr hg) hk, ?_⟩
      exact (Q.R.space.mul_left _ _ _).trans (by rw [he, E.left])
  simp only [TwistedUnit.test, Set.indicator, h]

end TwistChart

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

/-- The original representative in twisted coordinates, with a logarithm in
its connected centralizer and the same Levi map as in the class refinement. -/
structure JordanPoint (S : SurvivingClasses Q q J) (E : TwistChart U V)
    (R : ClassChart B₀ y x) where
  levi : R.LeviCoordinates
  incl : (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl)).comp R.r = (B₀.R y).incl
  range : S.N y = (B₀.R y).incl.range
  δ : X
  point : E.space δ = S.ϕ ⟨y,x⟩
  unip : rationalPoints G
  jordan : IsTwistedJordan (residueChar F) B j δ P.point unip
  log : IsSubgroupLog P.incl unip R.Y

namespace JordanPoint

variable (D : JordanPoint S E R) (h : HasExponentialDecomposition T i j)

include h in
theorem compare :
    (∀ t, t ∈ stabilizer (rationalPoints P.D) R.Y ↔ rationalPoints.map P.incl t ∈ B.centralizer D.δ) ∧
    HasLogarithmSupport U D.δ D.unip P.incl R.Y := by
  obtain ⟨_, _, _, hh⟩ := (h.2.2.2 _ _ _ D.jordan).2.2 P.D P.incl (h.2.2.1 P)
  obtain ⟨_, _, hc, hs⟩ := hh R.Y D.log
  have hx : rationalPoints.map m₀ P.x ∈ U.K := by
    rw [← Subgroup.mem_comap, T.levelM]
    exact P.integral
  have hu : U.test B P.point ≠ 0 := by
    have hm : P.point ∈ (fun k => B.left k U.origin) '' (U.K : Set (rationalPoints G)) :=
      ⟨_, hx, rfl⟩
    rw [TwistedUnit.test, Set.indicator_of_mem hm]
    exact one_ne_zero
  exact ⟨hc, hs hu⟩

include h D in
theorem support (g : Q.R.G) (hg : V.test Q.R.space (Q.R.space.conj g (S.ϕ ⟨y,x⟩)) ≠ 0) :
    ∃ t : rationalPoints P.D, ∃ κ ∈ V.K, g = E.ambient (rationalPoints.map P.incl t) * κ := by
  obtain ⟨z, rfl⟩ := E.ambient.surjective g
  rw [← D.point, ← E.conj, E.test] at hg
  obtain ⟨t, κ, hk, hz⟩ := (D.compare h).2.2.2.1 z hg
  exact ⟨t, E.ambient κ, (E.mem κ).mpr hk, by rw [hz, map_mul]⟩

include h D in
theorem test (t : rationalPoints P.D) :
    V.test Q.R.space (Q.R.space.conj (E.ambient (rationalPoints.map P.incl t)) (S.ϕ ⟨y,x⟩)) =
      unitTest (lattice C.model) (t⁻¹ • R.Y) := by
  rw [← D.point, ← E.conj, E.test]
  exact ((D.compare h).2.2.2.2 C.model C.reductive C.level).2 t

include h D in
set_option maxHeartbeats 800000 in
theorem moved (A : CentralizerArrangement.{u,v,w,w'} L) :
    S.moved ⟨y,x⟩ = (stabilizer (rationalPoints P.D) R.Y).map
      (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl)) := by
  have he (t : rationalPoints P.D) : t ∈ stabilizer (rationalPoints P.D) R.Y ↔
      E.ambient (rationalPoints.map P.incl t) ∈ Q.R.space.centralizer (S.ϕ ⟨y,x⟩) := by
    rw [(D.compare h).1]
    change B.conj _ _ = _ ↔ Q.R.space.conj _ _ = _
    rw [← D.point, ← E.conj, E.space.injective.eq_iff]
  change Q.R.space.centralizer _ ⊓ S.N y = _
  rw [D.range, ← D.incl]
  ext g
  constructor
  · rintro ⟨hc, z, rfl⟩
    exact ⟨R.r z, (he _).mpr hc, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨z, rfl⟩ := D.levi.le A ht
    exact ⟨(he _).mp ht, z, rfl⟩

/-- The differential at the transported group representative. -/
def action := Lie.targetEquiv (P.adjoint ≪≫ G.innerIso D.unip) F

theorem discriminant : twistedDiscriminantFactor F D.action = lieDiscriminantFactor F R.Y := by
  have : CharZero F := T.charZero
  let β := Aut.of (P.adjoint ≪≫ G.innerIso D.unip)
  have ha (g : rationalPoints G) : rationalPoints.map P.adjoint.hom g = B.ad P.point g := by
    rw [← rationalPoints.mapEquiv_apply, P.mapEquiv_adjoint]
  have hb (g : rationalPoints G) : rationalPoints.map β.asIso.hom g = B.ad D.δ g := by
    have hc : rationalPoints.map β.asIso.hom g = rationalPoints.map (G.innerIso D.unip).hom
        (rationalPoints.map P.adjoint.hom g) := by
      change rationalPoints.map (P.adjoint.hom ≫ (G.innerIso D.unip).hom) g = _
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hc, ha, rationalPoints_map_innerIso, D.jordan.factor, B.ad_left]
    rfl
  have hi : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  exact (twistedLogDiscriminant F G T.isConnectedReductive_ambient T.bound B i j P.realization
    D.δ P.point D.unip D.jordan (Aut.of P.adjoint) β ha hb P.D Cv.isCover.isConnectedReductive
    P.incl hi R.Y D.log).2.2

end JordanPoint
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
