import Langlands.Stabilization.Descent.AdjointClasses
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Stable conjugacy for geometric conjugators with central discrepancy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme StableCorrespondence TwistedElliptic Endoscopy
open Endoscopy.SimultaneousTransfer GroupScheme.GaloisPointComparison

namespace AdjointConjugate

variable {k : Type} [Field k] {B : Space k}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure k)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure k) B.group
local notation "tw" => rationalTwist (Functor.mapIso (bc) B.twist)
local notation "coeff" => baseChangeCoeffEquiv k (AlgebraicClosure k) B.group

private theorem adjoint_map (p : rationalPoints B.group) :
    (adjointAt ((bc).mapIso B.twist) (up p)).hom = (bc).map (adjointAt B.twist p).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
    baseChange_innerIso_hom]
  rfl

set_option maxHeartbeats 600000 in
private theorem semisimple_of_conj {p q : rationalPoints B.group} {g : Bar B}
    (hp : TwistedSemisimple B.twist p) (h : (tw).conj g (up p) = up q) :
    TwistedSemisimple B.twist q := by
  obtain ⟨H, T, i, j, ⟨hi, hj, f, hf⟩, e, d, he, hd⟩ := hp
  let c := ((bc).obj B.group).innerIso g
  have hc : (bc).map (adjointAt B.twist q).hom ≫ c.hom =
      c.hom ≫ (bc).map (adjointAt B.twist p).hom := by
    rw [← adjoint_map, ← adjoint_map, ← h]
    exact adjointAt_conj ((bc).mapIso B.twist) g (up p)
  refine ⟨H, T, i ≫ c.inv, j ≫ c.inv,
    ⟨hi.comp_iso c.symm, hj.comp_iso c.symm, f, by rw [← Category.assoc, hf]⟩,
    e, d, ?_, ?_⟩
  · apply (cancel_mono c.hom).mp
    simp only [Functor.mapIso_hom, Category.assoc, hc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact he
  · apply (cancel_mono c.hom).mp
    simp only [Functor.mapIso_hom, Category.assoc, hc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact hd

private theorem extend_eq (p : rationalPoints B.group) : coeff (up p) = geometricPoint p := by
  rw [← rationalExtend_eq_baseChangeBasePoint, baseChangeCoeffEquiv_rationalExtend]
  rfl

private theorem endpoint_eq {p q : rationalPoints B.group} {g : Bar B}
    (h : (tw).conj g (up p) = up q) : endpoint B.twist p (coeff g) = geometricPoint q := by
  have hh := congrArg coeff h
  change coeff (g⁻¹ * up p * rationalPoints.map ((bc).map B.twist.hom) g) = _ at hh
  rw [map_mul, map_mul, map_inv, extend_eq, extend_eq,
    baseChangeCoeffEquiv_map k (AlgebraicClosure k) B.twist.hom] at hh
  exact hh

private theorem fixed_boundary {G : Type*} [Group G] (a : G →* G) (p q x y : G)
    (hx : x⁻¹ * p * a x = q) (hy : y⁻¹ * p * a y = q)
    (hz : Commute (x * y⁻¹) p) : a (x * y⁻¹) = x * y⁻¹ := by
  have h : ∀ t, t⁻¹ * p * a t = q → a t = p⁻¹ * t * q := by
    intro t ht
    rw [← ht]
    group
  rw [map_mul, map_inv, h x hx, h y hy]
  calc
    _ = p⁻¹ * (x * y⁻¹) * p := by group
    _ = _ := by rw [mul_assoc, hz.eq, inv_mul_cancel_left]

variable [CharZero k]

set_option maxHeartbeats 600000 in
theorem stable {p q : rationalPoints B.group} {g : Bar B}
    (hg : ∀ σ, g * (conjugate B σ g)⁻¹ ∈ Subgroup.center (Bar B))
    (h : (tw).conj g (up p) = up q) : StablyConjugate B.reductive B.twist p q := by
  have hx := endpoint_eq h
  refine ⟨coeff g, hx, ?_⟩
  intro σ
  let x := coeff g
  have hp : σ • geometricPoint p = geometricPoint p := GaloisPoint.conjugate_extend _ _ _ σ _
  have hq : σ • geometricPoint q = geometricPoint q := GaloisPoint.conjugate_extend _ _ _ σ _
  have hy : endpoint B.twist p (σ • x) = geometricPoint q := by
    refine Eq.trans ?_ ((congrArg (fun a => σ • a) hx).trans hq)
    rw [endpoint, endpoint, smul_mul', smul_mul', smul_inv', hp]
    exact congrArg (fun z => (σ • x)⁻¹ * geometricPoint p * z)
      (DFunLike.congr_fun (B.group.affinePointsTarget_naturality B.twist.hom
        (CommAlgCat.ofHom σ.toAlgHom)) x).symm
  have hz : ∀ y, Commute (x * (σ • x)⁻¹) y := by
    intro y
    obtain ⟨b, rfl⟩ := (coeff).surjective y
    have hc := congrArg coeff (Subgroup.mem_center_iff.mp (hg σ) b).symm
    simp only [conjugate, map_mul, map_inv, baseChangeCoeffEquiv_rationalConjugate] at hc
    exact hc
  apply Centralizer.twistedCenter_le_stable B.reductive B.twist p _
  refine ⟨InnerFormCochain.isCentralPoint_of_commute B.reductive hz, ?_⟩
  exact fixed_boundary (B.group.affinePointsTarget B.twist.hom _) (geometricPoint p)
    (geometricPoint q) x (σ • x) hx hy (hz _)

private theorem same_class {p q : B.Point} {g : Bar B}
    (hg : ∀ σ, g * (conjugate B σ g)⁻¹ ∈ Subgroup.center (Bar B))
    (h : (tw).conj g (up p.val) = up q.val) :
    (⟨_, Set.mem_range_self p⟩ : B.Class) = ⟨_, Set.mem_range_self q⟩ := by
  have e := (stableConjugacy B.reductive B.twist).1
  have hs := stable hg h
  exact Subtype.ext (Set.ext fun _ => ⟨fun ht => e.trans (e.symm hs) ht,
    fun ht => e.trans hs ht⟩)

theorem classes_eq {U W : Set (rationalPoints B.group)} (h : AdjointConjugate B U W) :
    classesMeeting B U = classesMeeting B W := by
  obtain ⟨g, hg, he⟩ := h
  ext O
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hq : (tw).conj g (up p.val) ∈ (up) '' W := by
      rw [← he]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hp)
    obtain ⟨q, hq, heq⟩ := hq
    let a : B.Point := ⟨q, semisimple_of_conj p.property heq.symm⟩
    exact ⟨a, hq, (same_class (p := p) (q := a) hg heq.symm).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hp : up q.val ∈ (tw).conj g '' ((up) '' U) := by
      rw [he]
      exact Set.mem_image_of_mem _ hq
    obtain ⟨_, ⟨p, hp, rfl⟩, heq⟩ := hp
    have hinv : (tw).conj g⁻¹ (up q.val) = up p := by
      rw [← heq, ← TwistedSpace.conj_mul, mul_inv_cancel]
      exact ((tw).centralizer _).one_mem
    let a : B.Point := ⟨p, semisimple_of_conj q.property hinv⟩
    exact ⟨a, hp, same_class (p := a) (q := q) hg heq⟩

end AdjointConjugate

theorem adjointClasses : AdjointClassesStatement := by
  refine ⟨fun _ _ _ _ _ _ h => AdjointConjugate.classes_eq h, ?_⟩
  intro F _ _ V A P R x U h
  apply and_congr_right
  intro _
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hc := AdjointConjugate.classes_eq (h v hv)
  constructor
  · rintro ⟨a, ha, hχ⟩
    have hmem : (⟨_, Set.mem_range_self a⟩ : (atCompletion A.X.space (.inr v)).Class) ∈
        classesMeeting _ (U v hv) := hc ▸ (show _ ∈ classesMeeting _ (A.levelSet v hv) from
          ⟨a, ha, rfl⟩)
    obtain ⟨b, hb, he⟩ := hmem
    exact ⟨b, hb, (congrArg (R.chi v) he).trans hχ⟩
  · rintro ⟨a, ha, hχ⟩
    have hmem : (⟨_, Set.mem_range_self a⟩ : (atCompletion A.X.space (.inr v)).Class) ∈
        classesMeeting _ (A.levelSet v hv) := hc.symm ▸ (show _ ∈ classesMeeting _ (U v hv) from
          ⟨a, ha, rfl⟩)
    obtain ⟨b, hb, he⟩ := hmem
    exact ⟨b, hb, (congrArg (R.chi v) he).trans hχ⟩

end Langlands.Stabilization.Descent.GeometricCoefficients
