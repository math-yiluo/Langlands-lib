import Langlands.Endoscopy.SimultaneousTransfer.LeviMatching
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor
import Langlands.Endoscopy.SimultaneousTransfer.EllipticContainment
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular
import Langlands.Endoscopy.SimultaneousTransfer.NormParameters
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances
open private LeviDescent.jConj from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}
  {N : NormData α θ} {n : NormData β σ}

local notation "Ω" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

/-- Galois stability of the geometric norm relation over rational target points. -/
def NormData.GaloisStable (n : NormData β σ) : Prop :=
  ∀ (δ : rationalPoints K) (y : rationalPoints (geometricGroup M)),
    n.chart.Related (up K δ) y → ∀ τ : Ω ≃ₐ[F] Ω, n.chart.Related (up K δ) (gal M τ y)

theorem NormData.GaloisStable.invariant [CharZero F] (h : n.GaloisStable)
    {δ : rationalPoints K} {y : rationalPoints (geometricGroup M)}
    (hy : n.chart.Related (up K δ) y) : InvariantClass β y := by
  intro τ
  obtain ⟨x, hx⟩ := normClass _ _ _ _ n.chart n.weyl _ _ _ hy (h δ y hy τ)
  have he := congrArg (baseChangeCoeffEquiv F Ω M) hx.symm
  rw [baseChangeCoeffEquiv_rationalConjugate] at he
  exact ⟨x, congrArg (fun v => v.left) he⟩

namespace LeviMatching
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  (L : LeviCoordinates α β) (U : LeviCoordinates θ σ)

/-- Compatibility of the two norm charts on geometric torus parameters, for
one specified embedding of the Levi on each side. -/
def Forward (N : NormData α θ) (n : NormData β σ) : Prop :=
  ∀ t, N.chart.Related (U.geometricInclusion (n.chart.targetT (n.chart.ξPoints t) * n.chart.e'))
    (L.geometricInclusion (n.chart.sourceT t * n.chart.e))

variable {L U}

omit [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom] in
private theorem inclusion_conj (L : LeviCoordinates α β) (x y : rationalPoints (geometricGroup M)) :
    ∃ g, (rationalTwist (geometricTwist α)).conj g (L.geometricInclusion y) =
      L.geometricInclusion ((rationalTwist (geometricTwist β)).conj x y) :=
  ⟨_, LeviDescent.jConj L x y⟩

theorem Forward.geometric (h : Forward L U N n)
    {δ : rationalPoints (geometricGroup K)} {y : rationalPoints (geometricGroup M)}
    (hy : n.chart.Related δ y) :
    N.chart.Related (U.geometricInclusion δ) (L.geometricInclusion y) := by
  obtain ⟨t, x, z, rfl, rfl⟩ := hy
  obtain ⟨s, g, b, hg, hb⟩ := h t
  obtain ⟨v, hv⟩ := inclusion_conj L x (n.chart.sourceT t * n.chart.e)
  obtain ⟨w, hw⟩ := inclusion_conj U z (n.chart.targetT (n.chart.ξPoints t) * n.chart.e')
  exact ⟨s, g * v, b * w, by rw [TwistedSpace.conj_mul, hg, hv],
    by rw [TwistedSpace.conj_mul, hb, hw]⟩

theorem Forward.rational (h : Forward L U N n) {δ : rationalPoints K} {y : rationalPoints M}
    (hy : n.Related δ y) : N.Related (U.chart.j δ) (L.chart.j y) := by
  have he := h.geometric hy
  rw [U.geometricInclusion_baseChangeBasePoint, L.geometricInclusion_baseChangeBasePoint] at he
  exact he

variable {W : AuxiliaryLevi E B}

/-- Inclusion on rational pairs requires regularity after both inclusions. -/
theorem Forward.pair (h : Forward L W.down N n) (δ : W.up.regular) (x : L.regular)
    (hx : x.val.val ∈ n.locus B δ.val) : (L.ambient x).val ∈ N.locus E (W.up.ambient δ) := by
  have hr : N.Related (E.project (W.up.ambient δ).val) (L.ambient x).val := by
    change N.Related (E.project (W.up.chart.j δ.val.val)) (L.chart.j x.val.val)
    rw [W.project]
    exact h.rational hx.2.2
  exact ⟨N.strong_of_related (p := L.ambient x) hr, (L.ambient x).property, hr⟩

/-- Exact domain of pair inclusion for this embedding. -/
theorem Forward.extends_iff (h : Forward L W.down N n) (p : n.Pairs B) :
    (∃ q : N.Pairs E, ExtendsPair L W p q) ↔
      Nonempty (RegularModel φ (W.up.chart.j p.val.1.val)) ∧
      Nonempty (RegularModel α (L.chart.j p.val.2)) := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [hq, hx]
    exact ⟨q.val.1.property, q.property.2.1⟩
  · rintro ⟨hδ, hx⟩
    let δ : W.up.regular := ⟨p.val.1, hδ⟩
    let x : L.regular := ⟨⟨p.val.2, p.property.2.1⟩, hx⟩
    exact ⟨⟨(W.up.ambient δ, (L.ambient x).val), h.pair δ x p.property⟩, rfl, rfl⟩

variable [CharZero F]

/-- In the common strong domain, the ambient regular model follows from
geometric norm uniqueness, even if the Levi class has no rational point. -/
theorem Forward.common (h : Forward L W.down N n) (stable : n.GaloisStable)
    (δ : W.up.regular) (hp : δ.val ∈ n.rows B) (hq : W.up.ambient δ ∈ N.rows E) :
    ∃ y : Regular (geometricTwist β), InvariantClass β y.val ∧
      Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion y.val)) ∧
      n.chart.Related (up K (B.project δ.val.val)) y.val ∧
      N.chart.Related (up H (E.project (W.up.ambient δ).val)) (L.geometricInclusion y.val) := by
  obtain ⟨y, hy, my⟩ := hp
  have he : N.chart.Related (up H (E.project (W.up.ambient δ).val)) (L.geometricInclusion y) := by
    have ht := h.geometric hy
    rw [W.down.geometricInclusion_baseChangeBasePoint, ← W.project] at ht
    exact ht
  obtain ⟨x, hx, ⟨m⟩⟩ := hq
  obtain ⟨g, hg⟩ := normClass _ _ _ _ N.chart N.weyl _ _ _ hx he
  refine ⟨⟨y, my⟩, stable.invariant hy, ?_, hy, he⟩
  change Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion y))
  rw [← hg]
  exact ⟨m.transport ((geometricGroup G).innerIso g) (adjointAt_conj _ _ _)⟩

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]

/-- Compare rational classes for a fixed common row before comparing factors. -/
theorem Forward.classes (h : Forward L W.down N n) (stable : n.GaloisStable)
    (δ : W.up.regular) (hp : δ.val ∈ n.rows B) (hq : W.up.ambient δ ∈ N.rows E) :
    L.Corresponds (n.locus B δ.val) (N.locus E (W.up.ambient δ)) := by
  obtain ⟨y, hy, reg, r, s⟩ := h.common stable δ hp hq
  have left := NormData.locus_eq_fiber normClass n B ⟨δ.val, hp⟩ _ r
  have right := NormData.locus_eq_fiber normClass N E ⟨W.up.ambient δ, hq⟩ _ s
  rw [show n.locus B δ.val = _ from left, show N.locus E (W.up.ambient δ) = _ from right]
  exact leviClassDescent G M α β L y reg hy

/-- With the target lift fixed, conjugate an ambient match back into the
matching Levi class. The conjugator belongs to the ambient rational group. -/
theorem Forward.back (h : Forward L W.down N n) (stable : n.GaloisStable)
    (δ : W.up.regular) (hp : δ.val ∈ n.rows B) {y : rationalPoints G}
    (hy : y ∈ N.locus E (W.up.ambient δ)) :
    ∃ x ∈ n.locus B δ.val, ∃ g, (rationalTwist α).conj g y = L.chart.j x := by
  obtain ⟨x, hx, g, _, hg⟩ := (h.classes stable δ hp hy.1).covers y hy
  refine ⟨x, hx, g⁻¹, ?_⟩
  rw [← hg, ← TwistedSpace.conj_mul, mul_inv_cancel]
  exact ((rationalTwist α).centralizer _).one_mem

variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {D : Source α} {R : Source β} {S : Stable E} {T : Stable B}
  {A : Factors N D S} {a : Factors n R T}

/-- Only pairs already in the common strong domain enter the root, pairing
and normalization conditions for the comparison of constant terms. -/
theorem Forward.compatible (h : Forward L W.down N n) (stable : n.GaloisStable)
    (det : N.det = n.det) (compare : Bifactor.LeviBifactorStatement.{u,u,u})
    (roots : ∀ p q, ExtendsPair L W (n := n) (N := N) p q →
      Bifactor.RootRestriction (a.relative.roots p) (A.relative.roots q))
    (cycles : ∀ p q, ExtendsPair L W (n := n) (N := N) p q →
      ∀ r s, ExtendsPair L W (n := n) (N := N) r s →
        Bifactor.PairingRestriction (a.relative.cycles p r) (A.relative.cycles q s))
    (anchor : (∃ p q, ExtendsPair L W (n := n) (N := N) p q) →
      ∃ p q, ExtendsPair L W (n := n) (N := N) p q ∧ a.Δ p = A.Δ q) :
    Compatible L W A a where
  det := det
  geometric := h.common stable
  relative := (compare a.relative A.relative (ExtendsPair L W) roots cycles).1
  normalization := anchor

section
variable {X Y : SourceSpace F} {L' : SourceLevi X Y}
  {N' : NormData X.α θ} {n' : NormData Y.α σ}

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom] in
/-- Ellipticity in the Levi upgrades the rational conjugator to a rational
normalizer when the given ambient match is already in the twisted Levi. -/
theorem Forward.back_elliptic (h : Forward L'.L W.down N' n') (stable : n'.GaloisStable)
    (δ : W.up.regular) (hp : δ.val ∈ n'.rows B)
    (q : L'.L.regular) (ell : EllipticAt Y.α q.val.val)
    (hq : (L'.L.ambient q).val ∈ N'.locus E (W.up.ambient δ)) :
    ∃ x ∈ n'.locus B δ.val, ∃ g : L'.rationalNormalizer,
      (rationalTwist X.α).conj g.val (L'.L.ambient q).val = L'.L.chart.j x := by
  obtain ⟨x, hx, g, hg⟩ := h.back stable δ hp hq
  exact ⟨x, hx, ⟨g, L'.mem_normalizer_of_elliptic q ell x g hg⟩, hg⟩

end
end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
