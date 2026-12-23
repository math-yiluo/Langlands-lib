import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.Maximal
import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.UnipotentAuxiliaryParts

/-! # The identity under geometric matching of semisimple parts -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace Descent

variable {K : Type u} [Field K] {Z : CommGroupScheme (Spec (CommRingCat.of K))}
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {R : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure K)))}

/-- After projection modulo the specified central torus, the conjugacy
class of `x` is represented by `t` in a geometric maximal torus. -/
def RepresentsOnTorus (i : Z.toGrp ⟶ G) (x : rationalPoints G) (t : rationalPoints R.toGrp) :
    Prop :=
  ∃ (Q : GroupScheme (Spec (CommRingCat.of K))) (q : G ⟶ Q)
    (j : R.toGrp ⟶ baseChanged K (AlgebraicClosure K) Q),
    CentralQuotient i q ∧ IsMaximalTorus j ∧
    IsConj (rationalExtend K (AlgebraicClosure K) Q (rationalPoints.map q x))
      (rationalPoints.map j t)

theorem RepresentsOnTorus.mem_range_iff {i : Z.toGrp ⟶ G} {x : rationalPoints G}
    {t : rationalPoints R.toGrp} (h : RepresentsOnTorus i x t) :
    x ∈ (rationalPoints.map i).range ↔ t = 1 := by
  obtain ⟨Q, q, j, hq, hj, hc⟩ := h
  rw [← hq.kernel, MonoidHom.mem_ker]
  constructor
  · intro hx
    rw [hx, map_one, isConj_one_right] at hc
    have := hj.2.1.mono_overHom
    apply (cancel_mono j.hom.hom).mp
    exact hc.trans (map_one (rationalPoints.map j)).symm
  · intro ht
    rw [ht, map_one, isConj_one_left] at hc
    let := hq.target.isAffineHom
    have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
    apply (rationalCoeffEquiv K Q).injective
    apply GaloisPoint.extend_injective K (AlgebraicClosure K) Q
    rw [← baseChangeCoeffEquiv_rationalExtend, hc, map_one, map_one, map_one]

end Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

theorem GlobalCentralTorus.mem_embedAt_range_iff (Z : GlobalCentralTorus G) (x : G.Points V) :
    x.2 ∈ (Z.embedAt V x.1).range ↔
      ∀ v : V, x.2 v ∈ (rationalPoints.map ((Z.localTorus v.val).embed (x.1 v))).range := by
  constructor
  · rintro ⟨z, hz⟩ v
    exact ⟨z v, congrFun hz v⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

namespace AuxiliaryTransfer

open Descent GlobalCentralTorus GlobalCentralTorus.Character

/-- Every image has representatives of the two semisimple parts whose
projections come from the same geometric torus element at each place. -/
def ToralImages (E : AuxiliaryTransfer D) : Prop :=
  ∀ (d : ↥E.basis.Δ) δ, E.image d = some δ →
    ∃ c ∈ d.val.1.val, ∃ b ∈ δ.1.val, ∃ x ∈ c.val, ∃ y ∈ b.val, ∀ v : V,
      ∃ (R : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (AtPlace F v.val)))))
        (t : rationalPoints R.toGrp),
        RepresentsOnTorus ((E.center.localTorus v.val).embed (x.1 v)) (x.2 v) t ∧
        RepresentsOnTorus ((Z.localTorus v.val).embed (y.1 v)) (y.2 v) t

theorem ToralImages.preservesIdentity {E : AuxiliaryTransfer D} (h : E.ToralImages) :
    E.PreservesIdentity := by
  intro d δ hd
  obtain ⟨c, hc, b, hb, x, hx, y, hy, hxy⟩ := h d δ hd
  rw [isUnipotentPart_iff hc, isUnipotentPart_iff hb, isIdentityClass_iff_mem_range hx,
    isIdentityClass_iff_mem_range hy, mem_embedAt_range_iff, mem_embedAt_range_iff]
  apply forall_congr'
  intro v
  obtain ⟨R, t, hu, hw⟩ := hxy v
  exact hu.mem_range_iff.trans hw.mem_range_iff.symm

end AuxiliaryTransfer
end Langlands.Stabilization.Geometric
