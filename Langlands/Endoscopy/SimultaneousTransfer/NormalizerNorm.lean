import Langlands.Endoscopy.SimultaneousTransfer.ChartNorm
import Langlands.Endoscopy.SimultaneousTransfer.PairAction
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular

/-! # Rational normalizers and the matching rows of a Levi -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F]

namespace SourceLevi

private theorem affineConj {G H : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G} {β : H ≅ H} (i : H ⟶ G) (z g : rationalPoints G) (A : ChartIso β β)
    (ha : A.group.hom ≫ i = i ≫ (G.innerIso g).inv)
    (hz : rationalPoints.map i A.offset * z = (rationalTwist α).conj g z)
    (y : rationalPoints H) : rationalPoints.map i (A.map y) * z =
      (rationalTwist α).conj g (rationalPoints.map i y * z) := by
  have h : rationalPoints.map i (rationalPoints.map A.group.hom y) =
      g⁻¹ * rationalPoints.map i y * g := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, ha, ← innerIso_inv_hom, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self, inv_inv]
    rfl
  rw [ChartIso.map, map_mul, mul_assoc, hz, h]
  change g⁻¹ * rationalPoints.map i y * g * (g⁻¹ * z * rationalPoints.map α.hom g) =
    g⁻¹ * (rationalPoints.map i y * z) * rationalPoints.map α.hom g
  group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X M : SourceSpace F} (L : SourceLevi X M) (n : L.rationalNormalizer)

local notation "inc" => L.L.levi ≫ L.L.incl
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem linearSquare : (L.algebraic n).choose.hom ≫ inc =
    (inc) ≫ (X.G.innerIso n.val⁻¹).inv := by
  rw [← innerIso_inv_hom, inv_inv]
  exact (L.algebraic n).choose_spec

/-- Left conjugation by a rational normalizer element in the twisted Levi chart. -/
def normalizerIso : ChartIso M.α M.α where
  group := (L.algebraic n).choose
  offset := L.twistedMap n⁻¹ 1
  transports := by
    have : Mono (inc) := (Grp.forget _).mono_of_mono_map L.L.leviClosed.mono_overHom
    have h := L.L.leviSquare 1
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id] at h
    apply (cancel_mono (inc)).mp
    rw [Category.assoc, L.linearSquare, ← Category.assoc, h, Category.assoc (L.algebraic n).choose.hom,
      L.L.leviSquare, ← Category.assoc (L.algebraic n).choose.hom, L.linearSquare,
      L.twistedMap_spec, Subgroup.coe_inv]
    apply (cancel_mono (X.G.innerIso n.val⁻¹).hom).mp
    simp only [Category.assoc, adjointAt_conj, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]

private theorem offsetSquare : rationalPoints.map (inc) (L.normalizerIso n).offset * L.L.z =
    (rationalTwist X.α).conj n.val⁻¹ L.L.z := by
  have h := L.twistedMap_spec n⁻¹ 1
  rw [L.L.origin, L.L.points, L.L.origin 1, map_one L.L.chart.i, one_mul, Subgroup.coe_inv] at h
  exact h

theorem normalizerIso_conj (y : rationalPoints M.G) :
    L.L.chart.j ((L.normalizerIso n).map y) =
      (rationalTwist X.α).conj n.val⁻¹ (L.L.chart.j y) := by
  rw [L.L.origin, L.L.origin y, L.L.points, L.L.points]
  exact affineConj (inc) L.L.z n.val⁻¹ (L.normalizerIso n) (L.linearSquare n) (L.offsetSquare n) y

theorem normalizerIso_map (y : rationalPoints M.G) :
    (L.normalizerIso n).map y = L.twistedMap n⁻¹ y := by
  apply L.L.j_injective
  rw [L.normalizerIso_conj, L.twistedMap_spec, Subgroup.coe_inv]

set_option maxHeartbeats 50000

private theorem geometricLinearSquare :
    (L.normalizerIso n).baseChange.group.hom ≫ (bc).map (inc) =
      (bc).map (inc) ≫ ((geometricGroup X.G).innerIso (up X.G n.val⁻¹)).inv := by
  have h := congrArg (bc).map (L.linearSquare n)
  rw [Functor.map_comp, Functor.map_comp _ (inc), ← innerIso_inv_hom,
    baseChange_innerIso_hom] at h
  have h' : up X.G (n.val⁻¹)⁻¹ = (up X.G n.val⁻¹)⁻¹ := by
    have he := map_inv (rationalExtend F (AlgebraicClosure F) X.G) n.val⁻¹
    simp only [rationalExtend_eq_baseChangeBasePoint] at he
    exact he
  rw [h', innerIso_inv_hom] at h
  exact h

private theorem geometricOffsetSquare :
    L.L.geometricInclusion ((L.normalizerIso n).baseChange.offset) =
      (rationalTwist (geometricTwist X.α)).conj (up X.G n.val⁻¹) (up X.G L.L.z) := by
  change L.L.geometricInclusion (rationalExtend F (AlgebraicClosure F) M.G
      (L.normalizerIso n).offset) = _
  rw [rationalExtend_eq_baseChangeBasePoint, L.L.geometricInclusion_baseChangeBasePoint,
    L.L.origin, L.L.points, L.offsetSquare]
  have h := StableRepresentatives.conj_ext X.α n.val⁻¹ L.L.z
  simp only [rationalExtend_eq_baseChangeBasePoint] at h
  exact h

/-- The same conjugation formula holds on all geometric points. -/
theorem normalizerIso_geometric (y : rationalPoints (geometricGroup M.G)) :
    L.L.geometricInclusion ((L.normalizerIso n).baseChange.map y) =
      (rationalTwist (geometricTwist X.α)).conj (up X.G n.val⁻¹) (L.L.geometricInclusion y) := by
  exact affineConj (α := geometricTwist X.α) ((bc).map (inc)) (up X.G L.L.z) (up X.G n.val⁻¹)
    (L.normalizerIso n).baseChange (L.geometricLinearSquare n) (L.geometricOffsetSquare n) y

end SourceLevi

set_option maxHeartbeats 240000

namespace NormChart
variable {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  {N : NormChart α θ} {δ ε : rationalPoints H} {y : rationalPoints G}

private theorem moveSource (hy : N.Related δ y) (g : rationalPoints G) :
    N.Related δ ((rationalTwist α).conj g y) := by
  obtain ⟨t, a, b, ha, hb⟩ := hy
  exact ⟨t, a * g, b, by rw [TwistedSpace.conj_mul, ha], hb⟩

/-- A shared geometric match identifies the entire source fibers. -/
theorem sameFiber [CharZero F] [IsAlgClosed F] (weyl : N.WeylCompatibility)
    (hy : N.Related δ y) (hz : N.Related ε y) (p : rationalPoints G) :
    N.Related δ p ↔ N.Related ε p := by
  constructor
  · intro hp
    obtain ⟨g, rfl⟩ := normClass _ _ _ _ N weyl _ _ _ hy hp
    exact moveSource hz g
  · intro hp
    obtain ⟨g, rfl⟩ := normClass _ _ _ _ N weyl _ _ _ hz hp
    exact moveSource hy g
end NormChart

namespace LeviMatching
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {X M : SourceSpace F} {L : SourceLevi X M} {g : L.rationalNormalizer}
  {H K : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  [IsAffine H.X.left] [IsAffine K.X.left] {θ : H ≅ H} {σ : K ≅ K}
  {U : LeviCoordinates θ σ} {N : NormData X.α θ} {n : NormData M.α σ} {I : ChartIso σ σ}

local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

/-- The two embedded targets have precisely the same geometric matches
in the ambient group, without any regularity or rational matching assumption. -/
theorem Forward.normalizer_related (h : Forward L.L U N n)
    (align : (L.normalizerIso g).Aligns I n n) {δ : rationalPoints K}
    (hs : TwistedSemisimple σ δ) (p : rationalPoints (geometricGroup X.G)) :
    N.chart.Related (up H (U.chart.j δ)) p ↔ N.chart.Related (up H (U.chart.j (I.map δ))) p := by
  obtain ⟨t, ht⟩ := n.target_parameter hs
  have h₁ := h.geometric ht
  have h₂ := h.geometric ((align.geometric _ _).mp ht)
  have he := I.baseChange_map_ext δ
  simp only [rationalExtend_eq_baseChangeBasePoint] at he
  rw [U.geometricInclusion_baseChangeBasePoint] at h₁
  rw [he, U.geometricInclusion_baseChangeBasePoint, L.normalizerIso_geometric] at h₂
  exact NormChart.sameFiber N.weyl (NormChart.moveSource h₁ _) h₂ p

/-- Ambient source regularity is invariant under the induced action on the target. -/
theorem Forward.normalizer_strong (h : Forward L.L U N n)
    (align : (L.normalizerIso g).Aligns I n n) {δ : rationalPoints K} (hs : TwistedSemisimple σ δ) :
    N.Strong (U.chart.j δ) ↔ N.Strong (U.chart.j (I.map δ)) := by
  unfold NormData.Strong NormChart.Strong
  exact exists_congr fun p => and_congr_left' (h.normalizer_related align hs p)

variable {J V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left] [IsAffine V.X.left]
  {φ : J ≅ J} {ψ : V ≅ V} {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {W : AuxiliaryLevi E B}

/-- Once the two lifts are ambient regular, ambient row membership transfers
in both directions. -/
theorem Forward.normalizer_rows (h : Forward L.L W.down N n)
    (align : (L.normalizerIso g).Aligns I n n) {p q : W.up.regular}
    (hp : I.paired B B p.val q.val) : W.up.ambient p ∈ N.rows E ↔ W.up.ambient q ∈ N.rows E := by
  change N.Strong (E.project (W.up.chart.j p.val.val)) ↔
    N.Strong (E.project (W.up.chart.j q.val.val))
  rw [W.project, W.project, ← hp.1]
  exact h.normalizer_strong align (twistedSemisimple_project B _ p.val.property.some.semisimple)

variable [LocallyOfFiniteType K.X.hom]
  {T : Stable B} {a : Factors n M.D T} {C : Transition T T}

local notation "perm" => ChartIso.mapEquiv (L.normalizerIso g)

/-- Construct the action with the permutation and group element determined by
the rational normalizer. Only ambient regularity of the auxiliary lifts and
the relative and absolute factor data remain after alignment and forward matching. -/
theorem pairAction_of_normalizer (h : Forward L.L W.down N n)
    (align : (L.normalizerIso g).Aligns I n n)
    (regular : ∀ p q, I.paired B B p q → q ∈ W.commonRows N n → p ∈ W.up.regular)
    (ratio : ∀ x y, Moves I perm (n := n) (B := B) x y → ∀ r z, Moves I perm r z →
      a.relative.relative y z = C.weight x.val.1.val y.val.1.val *
        (C.weight r.val.1.val z.val.1.val)⁻¹ * a.relative.relative x r)
    (anchor : (∃ x y, Moves I perm (n := n) (B := B) x y) →
      ∃ x y, Moves I perm x y ∧ a.Δ y = C.weight x.val.1.val y.val.1.val *
        (X.D.ω g.val)⁻¹ * a.Δ x) :
    PairAction L.L W (N := N) (D := X.D) a C I g.val perm where
  normalizes := L.normalizerIso_conj g
  common := by
    rintro p q hp ⟨hq, rq, hq'⟩
    have rp := regular p q hp ⟨hq, rq, hq'⟩
    exact ⟨(align.rows hp).mpr hq, rp,
      (h.normalizer_rows align (p := ⟨p, rp⟩) (q := ⟨q, rq⟩) hp).mpr hq'⟩
  locus _ _ hp _ := align.locus hp
  relative := ratio
  anchor := anchor

end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
