import Langlands.Endoscopy.SimultaneousTransfer.LeviForward
import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

section
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Use the central origin on the target to view its pinned torus as an
identity norm chart. -/
def NormChart.targetIdentity (N : NormChart α θ) : NormChart θ θ := by
  let T := N.Q.torus
  let : Smooth T.X.hom := N.Q.isMaximalTorus.1.smooth
  let : IsAffineHom T.X.hom := N.Q.isMaximalTorus.2.1.isAffineHom
  refine {
    P := N.Q
    Q := N.Q
    e := N.e'
    e' := N.e'
    a := SplitPinning.Iso.refl N.Q
    pinned := N.central.symm
    central := N.central
    ξ := 𝟙 T
    onto := ?_
    kernel := ?_ }
  · intro t
    exact ⟨t, by change t ≫ 𝟙 _ = t; rw [Category.comp_id]⟩
  · intro t
    change t ≫ 𝟙 _ = 1 ↔ ∃ s : rationalPoints T.toGrp, t = s * (s ≫ 𝟙 _)⁻¹
    simp

/-- Every semisimple target point has a source representative on the
geometric pinned torus, with no rationality assertion on that representative. -/
theorem NormData.target_parameter (N : NormData α θ) {δ : rationalPoints H}
    (hδ : TwistedSemisimple θ δ) :
    ∃ t, N.chart.Related (up H δ) (N.chart.sourceT t * N.chart.e) := by
  obtain ⟨B, T, i, j, h, b, d, hi, hj⟩ := hδ
  have ha : ((bc).mapIso (adjointAt θ δ)).hom = (adjointAt (geometricTwist θ) (up H δ)).hom := by
    rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    rfl
  rw [ha] at hi hj
  obtain ⟨s, x, hx⟩ := N.chart.targetIdentity.parameter_of_pair _ i j h b d hi hj
  obtain ⟨t, ht⟩ := N.chart.onto s
  refine ⟨t, t, 1, x, twistedSpace_conj_one _ _, ?_⟩
  rw [show N.chart.ξPoints t = s from ht]
  exact hx

end

namespace LeviCoordinates
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  (L : LeviCoordinates α β)

local notation "inclK" => CategoryTheory.Functor.map (bc) (L.levi ≫ L.incl)
local notation "αK" => geometricTwist α
local notation "βK" => geometricTwist β

theorem geometricSquare (y : rationalPoints (geometricGroup M)) :
    (adjointAt (βK) y).hom ≫ (inclK) =
      (inclK) ≫ (adjointAt (αK) (L.geometricInclusion y)).hom := by
  have hz : (βK).hom ≫ (inclK) = (inclK) ≫ (adjointAt (αK) (up G L.z)).hom := by
    rw [geometricTwist, Functor.mapIso_hom, ← Functor.map_comp, L.twist, Functor.map_comp,
      adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Functor.map_comp (bc) α.hom,
      baseChange_innerIso_hom]
    rfl
  rw [geometricInclusion, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, innerIso_hom_comp, ← Category.assoc, hz, innerIso_mul_hom]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rfl

private theorem geometric_fixed_le (y : rationalPoints (geometricGroup M))
    (R : RegularModel (αK) (L.geometricInclusion y)) :
    SubgroupFunctor.range R.i ≤ SubgroupFunctor.range (inclK) := by
  obtain ⟨χ, hc, he⟩ := L.exists_defining
  let κ := Dynamic.baseChangeCocharacter (toAlgebraicClosure F) χ
  have hk : (Dynamic.centralizer κ).IsRepresentedBy (inclK) :=
    Dynamic.isRepresentedBy_centralizer_baseChange _ χ hc
  have hz : κ ≫ (bc).map (adjointAt α L.z).hom = κ := by
    unfold κ Dynamic.baseChangeCocharacter
    rw [Category.assoc, ← Functor.map_comp, he]
  have hs : κ ≫ (adjointAt (αK) (L.geometricInclusion y)).hom = κ := by
    have hi : κ ≫ ((geometricGroup G).innerIso (rationalPoints.map (inclK) y)).hom = κ := by
      rw [← mem_torusCentralizer_base_iff, torusCentralizer_gm_eq_dynamicCentralizer, ← hk.2]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom] at hz
    rw [geometricInclusion, adjointAt, Iso.trans_hom, innerIso_mul_hom,
      ← Category.assoc (αK).hom, ← Category.assoc κ]
    exact (congrArg (fun f => f ≫ ((geometricGroup G).innerIso (rationalPoints.map (inclK) y)).hom) hz).trans hi
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
  have hκ := R.represents.liftOfLE_comp _ hle
  rw [hk.2, ← torusCentralizer_gm_eq_dynamicCentralizer, ← hκ]
  intro S x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro V b t
  let : IsCommMonObj R.Z.X := R.commutative
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
    R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
      ((b ≫ a) ≫ R.i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- Restrict the entire geometric regular model to a semisimple point of the Levi. -/
def geometricRegular (y : rationalPoints (geometricGroup M)) (hy : TwistedSemisimple (βK) y)
    (R : RegularModel (αK) (L.geometricInclusion y)) : RegularModel (βK) y := by
  let χ := L.exists_defining.choose
  have hc := L.exists_defining.choose_spec.1
  have hm := (Dynamic.isRepresentedBy_centralizer_baseChange (toAlgebraicClosure F) χ hc).1
  let i := (inclK)
  have : Mono i.hom.hom := hm
  have rep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have le := L.geometric_fixed_le y R
  let a := rep.liftOfLE _ le
  have ha : a ≫ i = R.i := rep.liftOfLE_comp _ le
  have hmono : Mono (a.hom.hom ≫ i.hom.hom) := by
    rw [← Grp.comp_hom_hom, ha]
    exact R.represents.1
  refine {
    semisimple := hy
    Z := R.Z
    i := a
    commutative := R.commutative
    torus := R.torus
    represents := ⟨mono_of_mono a.hom.hom i.hom.hom, ?_⟩ }
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  have hx : x ≫ i.hom.hom ∈ (SubgroupFunctor.range R.i).carrier T ↔
      x ∈ (endomorphismFixedSubgroup (adjointAt (βK) y).hom).carrier T := by
    rw [R.represents.2, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom, ← L.geometricSquare, Grp.comp_hom_hom,
      ← Category.assoc, cancel_mono]
  rw [← hx, ← ha, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

end LeviCoordinates

namespace LeviMatching.Forward
variable [CharZero F] [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine H.X.left] [IsAffine K.X.left]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
  {L : LeviCoordinates α β} {U : LeviCoordinates θ σ} {N : NormData α θ} {n : NormData β σ}

/-- One geometric Levi representative with both regular models. -/
theorem regular_source (h : Forward L U N n) {δ : rationalPoints K}
    (hs : TwistedSemisimple σ δ) (ha : N.Strong (U.chart.j δ)) :
    ∃ y : Regular (geometricTwist β),
      Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion y.val)) ∧
      n.chart.Related (up K δ) y.val ∧
      N.chart.Related (up H (U.chart.j δ)) (L.geometricInclusion y.val) := by
  obtain ⟨t, ht⟩ := n.target_parameter hs
  have he := h.geometric ht
  rw [U.geometricInclusion_baseChangeBasePoint] at he
  obtain ⟨x, hx, ⟨m⟩⟩ := ha
  obtain ⟨g, hg⟩ := normClass _ _ _ _ N.chart N.weyl _ _ _ hx he
  let y := n.chart.sourceT t * n.chart.e
  have mr : Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion y)) := by
    unfold y
    rw [← hg]
    exact ⟨m.transport ((geometricGroup G).innerIso g) (adjointAt_conj _ _ _)⟩
  exact ⟨⟨y, ⟨L.geometricRegular y (n.chart.semisimple t) mr.some⟩⟩, mr, ht, he⟩

theorem strong (h : Forward L U N n) {δ : rationalPoints K}
    (hs : TwistedSemisimple σ δ) (ha : N.Strong (U.chart.j δ)) : n.Strong δ := by
  obtain ⟨y, _, hy, _⟩ := h.regular_source hs ha
  exact ⟨y.val, hy, y.property⟩

section
variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- At a fixed semisimple target and a regular ambient match, a rational
ambient conjugator puts the source in the matching Levi class. -/
theorem conjugate [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    (h : Forward L U N n) (stable : n.GaloisStable) {δ : rationalPoints K}
    (hs : TwistedSemisimple σ δ) (y : Regular α) (hy : N.Related (U.chart.j δ) y.val) :
    ∃ x : Regular β, n.Related δ x.val ∧ ∃ g, (rationalTwist α).conj g y.val = L.chart.j x.val := by
  obtain ⟨r, hr, hn, hN⟩ := h.regular_source hs (N.strong_of_related (p := y) hy)
  have c := leviClassDescent G M α β L r hr (stable.invariant hn)
  have mem : y.val ∈ rationalFiber α (L.geometricInclusion r.val) :=
    ⟨y.property, normClass _ _ _ _ N.chart N.weyl _ _ _ hN hy⟩
  obtain ⟨x, ⟨hx, v, hv⟩, g, _, hg⟩ := c.covers y.val mem
  refine ⟨⟨x, hx⟩, ?_, g⁻¹, ?_⟩
  · obtain ⟨t, a, b, ha, hb⟩ := hn
    exact ⟨t, a * v, b, by rw [TwistedSpace.conj_mul, ha, hv], hb⟩
  · rw [← hg, ← TwistedSpace.conj_mul, mul_inv_cancel]
    exact ((rationalTwist α).centralizer _).one_mem

theorem conjugate_elliptic {X Y : SourceSpace F} {L' : SourceLevi X Y}
    {N' : NormData X.α θ} {n' : NormData Y.α σ}
    (h : Forward L'.L U N' n') (stable : n'.GaloisStable) {δ : rationalPoints K}
    (hs : TwistedSemisimple σ δ) (q : L'.L.regular) (hell : EllipticAt Y.α q.val.val)
    (hy : N'.Related (U.chart.j δ) (L'.L.ambient q).val) :
    ∃ x : Regular Y.α, n'.Related δ x.val ∧ ∃ g : L'.rationalNormalizer,
      (rationalTwist X.α).conj g.val (L'.L.ambient q).val = L'.L.chart.j x.val := by
  obtain ⟨x, hx, g, hg⟩ := h.conjugate stable hs (L'.L.ambient q) hy
  exact ⟨x, hx, ⟨g, L'.mem_normalizer_of_elliptic q hell x.val g hg⟩, hg⟩

end

variable [IsAffine J.X.left] [IsAffine V.X.left] {E : Auxiliary θ φ} {B : Auxiliary σ ψ}
  {W : AuxiliaryLevi E B}

/-- An auxiliary row regular on both sides is strong downstairs in the Levi
as soon as its ambient row is strong. -/
theorem lower (h : Forward L W.down N n) (δ : W.up.regular)
    (ha : W.up.ambient δ ∈ N.rows E) : δ.val ∈ n.rows B := by
  apply h.strong (twistedSemisimple_project B δ.val.val δ.val.property.some.semisimple)
  rw [← W.project]
  exact ha

end LeviMatching.Forward
end Langlands.Endoscopy.SimultaneousTransfer
