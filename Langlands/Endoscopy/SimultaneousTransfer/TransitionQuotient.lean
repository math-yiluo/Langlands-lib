import Langlands.Endoscopy.SimultaneousTransfer.TransitionAction
import Langlands.Endoscopy.SimultaneousTransfer.StableSupport
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Descent of normalized auxiliary transitions through inner changes -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped PointInstances
open private TransitionAction.weight from Langlands.Endoscopy.SimultaneousTransfer.TransitionAction

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  {R : Type w} [Group R] {A : LocalMatching X Y}

namespace TransitionAction
variable (D : TransitionAction R A) (matched : Nonempty (A.N.Pairs Y.E)) (laws : DescentLaws.{u})

/-- The stable representation of the group of chart changes. -/
def stableAction : R →* (Y.tests.Q ≃ₗ[ℂ] Y.tests.Q) where
  toFun g := (D.symmetry g).action laws
  map_one' := by
    ext x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    exact ((D.symmetry 1).onTests laws f).trans (congrArg Y.tests.classOf (D.tests_one matched f))
  map_mul' g h := by
    ext x
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    change (D.symmetry (g * h)).action laws (Y.tests.classOf f) =
      (D.symmetry g).action laws ((D.symmetry h).action laws (Y.tests.classOf f))
    rw [Symmetry.onTests, Symmetry.onTests, Symmetry.onTests, D.tests_mul matched]

theorem stableAction_range : (D.stableAction matched laws).range =
    (D.symmetries matched).group laws := by
  ext e
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩

local notation "Fb" => AlgebraicClosure F
local notation "BC" => CategoryTheory.Functor.map (GroupScheme.baseChange (baseMap F Fb))
local notation "ext" => rationalExtend F Fb
local notation "gal" => rationalConjugate F Fb
local notation "tw" => StableRepresentatives.twistK
local notation "Jbar" => rationalPoints (baseChanged F Fb Y.J)

/-- An inner representative change, including the normalizations on the source
and on the ordinary graph of the geometric conjugation upstairs. -/
def Inner (g : R) : Prop :=
  ∃ (b : rationalPoints X.G) (k : Jbar),
    (∀ x, (D.source g).map x = (rationalTwist X.α).conj b x) ∧ D.scalar g = X.D.ω b ∧
    (∀ y, (tw Y.θ).conj (rationalPoints.map (BC Y.E.π) k) (ext Y.H y) =
      ext Y.H ((D.chart g).map y)) ∧
    ∀ z : (D.chart g).fiberGroup Y.E Y.E,
      k⁻¹ * ext Y.J z.val.1 * k = ext Y.J z.val.2 → (D.character g).χ z = 1

/-- Above a strong point the geometric conjugator produces a rational lift of
its chart image, even when the conjugator itself is not rational. -/
theorem exists_conjugate {g : R} {k : Jbar}
    (down : ∀ y, (tw Y.θ).conj (rationalPoints.map (BC Y.E.π) k) (ext Y.H y) =
      ext Y.H ((D.chart g).map y)) (p : Regular Y.φ) (hp : A.N.Strong (Y.E.project p.val)) :
    ∃ q : Regular Y.φ, (D.chart g).paired Y.E Y.E p q ∧
      (tw Y.φ).conj k (ext Y.J p.val) = ext Y.J q.val := by
  have : IsAffineHom Y.J.X.hom := Y.E.upstairs.isConnectedReductive.isAffineHom
  have : IsAffineHom Y.H.X.hom := Y.E.downstairs.isConnectedReductive.isAffineHom
  obtain ⟨m⟩ := A.N.target_regular Y.E.downstairs.isConnectedReductive hp
  have := m.commutative
  have hdown := down (Y.E.project p.val)
  have hgal : ∀ τ : Fb ≃ₐ[F] Fb, gal Y.J τ ((tw Y.φ).conj k (ext Y.J p.val)) =
      (tw Y.φ).conj k (ext Y.J p.val) := by
    intro τ
    apply gal_fix_of
    apply Y.E.fixes_of_project_fixes p.val p.property.some.semisimple m.i m.represents
    rw [map_mul, map_inv, map_gal]
    exact StableRepresentatives.conj_mul_inv_gal Y.θ hdown τ
  obtain ⟨q, hq⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Fb _ hgal
  have he : (D.chart g).map (Y.E.project p.val) = Y.E.project q := by
    apply StableRepresentatives.ext_injective
    rw [GaloisPointComparison.rationalExtend_map F Fb Y.E.π q, hq, Y.E.projBar_conj, hdown]
  have hs : A.N.Strong (Y.E.project q) := he ▸ ((D.align g).strong _).mp hp
  exact ⟨⟨q, Y.E.regular_of_strong A.N hs⟩, ⟨he, ⟨m⟩⟩, hq.symm⟩

omit [CharZero F] in
private theorem graph {k : Jbar} {p q r s : rationalPoints Y.J}
    (hpq : (tw Y.φ).conj k (ext Y.J p) = ext Y.J q)
    (hrs : (tw Y.φ).conj k (ext Y.J r) = ext Y.J s) :
    k⁻¹ * ext Y.J (p * r⁻¹) * k = ext Y.J (q * s⁻¹) := by
  rw [map_mul, map_inv, map_mul, map_inv, ← hpq, ← hrs,
    StableRepresentatives.twistK_conj, StableRepresentatives.twistK_conj]
  group

omit [CharZero F] in
private theorem translate_one {p q : Regular Y.φ} {k : Jbar}
    (h : (tw Y.φ).conj k (ext Y.J p.val) = ext Y.J q.val) :
    geometricConjugate Y.φ (Y.E.includeCenter 1 * p.val) q.val := by
  rw [map_one, one_mul, StableRepresentatives.geometricConjugate_iff]
  exact ⟨k, h⟩

include matched in
/-- The normalized transition has unit weight on the twisted graph. Only one
matching pair is needed, independently of the point at which we evaluate. -/
theorem weight_one {g : R} {b : rationalPoints X.G} {k : Jbar}
    (src : ∀ x, (D.source g).map x = (rationalTwist X.α).conj b x)
    (scalar : D.scalar g = X.D.ω b)
    (down : ∀ y, (tw Y.θ).conj (rationalPoints.map (BC Y.E.π) k) (ext Y.H y) =
      ext Y.H ((D.chart g).map y))
    (trivial : ∀ z : (D.chart g).fiberGroup Y.E Y.E,
      k⁻¹ * ext Y.J z.val.1 * k = ext Y.J z.val.2 → (D.character g).χ z = 1)
    {p q : rationalPoints Y.J} (h : (tw Y.φ).conj k (ext Y.J p) = ext Y.J q) :
    (D.symmetry g).C.weight p q = 1 := by
  obtain ⟨x⟩ := matched
  obtain ⟨r, hr, hk⟩ := D.exists_conjugate down x.val.1 x.property.1
  let y : A.N.Pairs Y.E := ⟨(r, (D.source g).map x.val.2),
    ((D.align g).locus hr _).mp x.property⟩
  have xy : D.Moves g x y := ⟨hr, rfl⟩
  have eval (z : A.N.Pairs Y.E) :
      A.N.extend Y.E A.A.Δ z.val.1 z.val.2 = (A.A.Δ z : ℂ) := by
    rw [NormData.extend, dite_eq_left z.property]
  have Δy : A.A.Δ y = D.scalar g * A.A.Δ x := by
    have e := A.A.law x.val.1 r 1 (translate_one hk) b x.val.2
    rw [map_one, inv_one, Units.val_one, one_mul, ← src, ← scalar, eval x] at e
    exact Units.ext ((eval y).symm.trans e)
  have anchor := mul_right_cancel ((D.factor xy).symm.trans Δy)
  have h1 : (D.symmetry g).C.weight x.val.1.val y.val.1.val = 1 :=
    mul_right_cancel (anchor.trans (one_mul (D.scalar g)).symm)
  have hpq : (p, q) ∈ (D.chart g).fiber Y.E Y.E := by
    change (D.chart g).map (Y.E.project p) = Y.E.project q
    apply StableRepresentatives.ext_injective
    rw [GaloisPointComparison.rationalExtend_map F Fb Y.E.π q, ← h, Y.E.projBar_conj, down]
  have ht : (D.character g).χ (ChartIso.displacement hpq xy.lift) = 1 := by
    apply trivial
    change k⁻¹ * ext Y.J (p * x.val.1.val⁻¹) * k = ext Y.J (q * r.val⁻¹)
    exact graph h hk
  rw [TransitionAction.weight D hpq xy.lift, ht, h1, one_mul]

/-- Inner changes act trivially on stable classes. -/
theorem stableAction_inner {g : R} (hg : D.Inner g) : D.stableAction matched laws g = 1 := by
  obtain ⟨b, k, src, scalar, down, trivial⟩ := hg
  apply LinearEquiv.ext
  intro x
  change (D.symmetry g).action laws x = x
  apply (A.determines laws).eq_of_eval_eq
  intro p
  obtain ⟨q, hpq, hq⟩ := D.exists_conjugate down p.val p.property
  have cov := Stable.eval_covariance Y.s laws.covariance Y.coherent p.val q 1
    (translate_one hq) ((D.symmetry g).action laws x)
  rw [map_one, inv_one, Units.val_one, one_mul] at cov
  refine cov.symm.trans (((D.symmetry g).eval laws p.val q hpq x).trans ?_)
  rw [D.weight_one matched src scalar down trivial hq, Units.val_one, one_mul]

variable (N : Subgroup R) [N.Normal] (inner : ∀ g ∈ N, D.Inner g)

/-- Stable action modulo a normal subgroup of inner representative changes. -/
def quotientAction : R ⧸ N →* (Y.tests.Q ≃ₗ[ℂ] Y.tests.Q) :=
  QuotientGroup.lift N (D.stableAction matched laws)
    (fun g hg => D.stableAction_inner matched laws (inner g hg))

theorem quotientAction_mk (g : R) : D.quotientAction matched laws N inner (QuotientGroup.mk g) =
    (D.symmetry g).action laws := rfl

theorem quotientAction_range : (D.quotientAction matched laws N inner).range =
    (D.symmetries matched).group laws := by
  rw [← D.stableAction_range matched laws]
  ext e
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

end TransitionAction
end Langlands.Endoscopy.SimultaneousTransfer
