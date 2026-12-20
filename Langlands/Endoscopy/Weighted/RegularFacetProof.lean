import Langlands.Endoscopy.Weighted.RegularFacet
import Langlands.Endoscopy.Weighted.RegularLieComparisonProof
import Langlands.Endoscopy.Weighted.LabelledTorusIndexProof
import Langlands.Endoscopy.Weighted.LabelLatticeActionProof
import Langlands.GroupScheme.Reductive.AbsoluteStarAction

/-! # Ordinary comparisons via common cocharacter lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation
open scoped CategoryTheory.MonObj NNReal

namespace RegularLieTower

variable {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {r : Γ →* A.datum.Aut} {S : Set A.I} {l : ToralLabel A (AlgebraicClosure k)}
  {b : RegularParameter π r S} {c : RegularParameter π' r S}

/-- Transport the tower chart to the given tame representative and recover
its cocharacter coordinates by duality. -/
theorem aligned_exists (D : RegularLieTower b) (hS : IsLevi A r S)
    (x : ToralPoint A P.tame.tameField) (hx : toralOrbit S (P.tame.geometricPoint x) = b.val)
    (hl : HasToralLabel P.grading.graded x l) :
    ∃ Z : LabelledChart P r S l D.T, D.Aligned Z := by
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hx.trans D.orbit.symm)
  let e := w.trans D.e
  have hc : ToralChart S r π.proj (P.tame.geometricPoint x) e := by
    apply ToralChart.align hS hw
    rw [he]
    exact D.chart
  let T := baseChanged F (SeparableClosure F) D.T
  have hs : IsSplitTorus T.toGrp := GaloisPinningData.isSplitTorus_separableClosure D.T D.hT
  have := hs.isPerfPair_latticePairing
  let a := A.datum.flip.toPerfPair.trans (e.symm.dualMap.trans
    (latticePairing T).flip.toPerfPair.symm)
  have ha (u : A.X) (v : A.Y) : latticePairing T (e u) (a v) = A.datum.toLinearMap u v := by
    have h : (latticePairing T).flip.toPerfPair (a v) =
        e.symm.dualMap (A.datum.flip.toPerfPair v) :=
      (latticePairing T).flip.toPerfPair.apply_symm_apply _
    have h' := LinearMap.congr_fun h (e u)
    change latticePairing T (e u) (a v) = A.datum.toLinearMap (e.symm (e u)) v at h'
    rwa [e.symm_apply_apply] at h'
  exact ⟨⟨x, hl, e, hc, a, ha⟩, ⟨w, hw⟩, he, rfl⟩

theorem compactRatio_eq_of_matches (D : RegularLieTower b) (E : RegularLieTower c)
    (hS : IsLevi A r S) (hu : IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k))
    (hm : RegularParameter.Matches P Q b c) : compactRatio D.e D.hT = compactRatio E.e E.hT := by
  have hmass := D.mass_eq E hS hu hm
  obtain ⟨z, hb, hc⟩ := hm
  have hi := (regularChartCompact S r π₀ P.grading π Q.grading π' b c z D.X E.X D.e E.e
    D.hT E.hT hS hu P.matches_quotient Q.matches_quotient hb hc D.orbit E.orbit D.chart E.chart).1
  rw [compactRatio, compactRatio, hi, hmass]

end RegularLieTower

section

-- The universe parameters of `RegularFacetStatement`, in its order.
universe u_1 u_2 u_3 u_4 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20 u_21
  u_5 u_6 u_7 u_8 u_9

theorem regularFacet {A : BasedDatum.{u_5,u_6,u_7}} {Γ : Type u_1} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {k : Type u_2} [Field k] [Finite k]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u_3} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u_4} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {b : RegularParameter π r S} {c : RegularParameter π' r S}
    (D : RegularLieTower.{u_3,u_1,u_8,u_9,u_10,u_11,u_12,u_13,u_14,u_5,u_6,u_7} b)
    (E : RegularLieTower.{u_4,u_1,u_15,u_16,u_17,u_18,u_19,u_20,u_21,u_5,u_6,u_7} c) :
    RegularFacetStatement P Q D E := by
  intro hS hu hm
  have hratio := D.compactRatio_eq_of_matches E hS hu hm
  refine ⟨?_, D.exists_reductionMeasures, E.exists_reductionMeasures, hratio, ?_⟩
  · obtain ⟨l, x, y, hx, hy, hl, hl'⟩ := hm.common_lift
    obtain ⟨Z, hZ⟩ := D.aligned_exists (P := P) hS x hx hl
    obtain ⟨W, hW⟩ := E.aligned_exists (P := Q) hS y hy hl'
    exact ⟨l, Z, W, hZ, hW⟩
  · intro l Z W
    have hp := Z.projection_eq_iff W
      (labelLatticeAction S r P.grading π.proj π₀ Z.point l Z.characters)
      (labelLatticeAction S r Q.grading π'.proj π₀ W.point l W.characters) hu
    refine ⟨hp, ?_⟩
    intro m n R hm hn hroot hmatch hfacets
    refine ⟨m, n, R, hm, hn, hroot, hmatch, ?_⟩
    intro i j hij
    obtain ⟨f, g, count, dim, hf, hg, hcount, ht⟩ := hfacets i j hij
    obtain ⟨e, he⟩ := hf.equiv hg hp
    refine ⟨e, count, dim, fun _ => compactRatio D.e D.hT, Nat.card_pos, hcount,
      fun a => ⟨compactRatio_pos _ _, ?_⟩⟩
    obtain ⟨y, hy, ha⟩ := hf.exists_lift a
    have h := ht a (e a) y hy ha ((he a y).mp ha)
    rwa [← hratio] at h

end

end Langlands.Endoscopy.Weighted
