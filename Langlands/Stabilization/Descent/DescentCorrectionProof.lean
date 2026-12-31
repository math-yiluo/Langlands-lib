import Langlands.Stabilization.Descent.DescentCorrection
import Langlands.Stabilization.Descent.DescentIndividualProof

/-! # Sum of component corrections and evaluation of the residual -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentMarking DescentRefinement DescentAssembly
open DescentIndividual DescentComparison DescentFinal Filter
open scoped Classical

universe u v w z s

namespace DescentCorrection

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

omit [NumberField F] in
private lemma same_coordinates {A C : Coordinates F} {p : Pair A} {q : Pair C}
    {H : Chambers A} {K : Chambers C} (e : A = C) (hp : HEq p q) (hc : HEq H K) :
    cast (congrArg Stab e) p.classOf = q.classOf ∧
    Nat.card (A.central p.mu) = Nat.card (C.central q.mu) ∧
    Nat.card (H.fix p) = Nat.card (K.fix q) := by
  subst C
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hc
  exact ⟨rfl, rfl, rfl⟩

private lemma empty_sum {P : DescentPlaces F} [Fintype (P.Profile V)]
    {R : Finset P.D.Y} (Y : Family P V R) (hr : IsEmpty ↥R) (hy : Y.Comparisons) :
    (∑ h, Y.localSum h) = 0 := by
  apply Finset.sum_eq_zero
  intro h _
  unfold Family.localSum
  suffices ht : ∀ x : Y.Profiles h, (Y.row h x).transfer = 0 by simp [ht]
  intro x
  have : IsEmpty (Lift P V R x.val) := ⟨fun d => hr.false d.val⟩
  obtain ⟨W, he⟩ := (hy h x).1.exists
  simpa [descentAverage] using he

variable {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}

private lemma evaluate (hr : DescentRepresentativesStatement) (hu : DescentUniformStatement.{v,0,0})
    (ha : DescentAssemblyStatement.{v,w}) (hi : DescentIdentityStatement.{z})
    (he : DescentEliminationStatement.{v,w,z}) (hc : DescentCoverStatement.{v,w,z})
    (hcomp : DescentComponentsStatement) (hfix : DescentFixedStatement)
    (hcon : DescentConjugacyStatement) (hf : DescentFinalStatement.{v,w,z})
    (B : Data.{u,v,w,z} L p) (f : (E.S.input E.i).ordinary.Q)
    (hg : B.Geometry) (hv : Arithmetic B f) :
    (Nat.card (E.C.central p.mu) : ℂ)⁻¹ * (Nat.card ((E.H E.i).fix p) : ℂ)⁻¹ *
      (∑ h, B.Y.localSum h) = (E.P.data E.i).invariant p.classOf f := by
  obtain ⟨hor, hl, hd, hx, hlev, hs, hch, hj⟩ := hg
  obtain ⟨hgood, hcmp, ht, hm, hform⟩ := hv
  obtain ⟨hparam, hw, hk⟩ := same_coordinates B.coord B.pair B.chambers
  have h := hf hcomp hfix hcon B.Y B.Z (E.P.data E.i) B.coord f B.classes
  rw [DescentFinal.parameter, hparam] at h
  specialize h (fun h => (hor h).2) hl hd hx hlev hs hch hj hform
  by_cases hreal : p.classOf ∈ Set.range (E.P.data E.i).chi
  · obtain ⟨⟨X, act, a, hsub, hfin, hcover⟩, hrep⟩ := hor hreal
    let _ := act
    have hsum := (ha hr hu B.P V X a hsub hfin hcover).2 B.R hrep B.Y hgood hcmp
    have hend := h.2.2.2 ((hc hi he B.Y B.Z hsum ht hm).mono fun _ hW => hW.2.2)
    unfold Family.Cover.Weyl at hend
    rw [hw, hk] at hend
    exact hend
  · obtain ⟨hempty, hz⟩ := h.2.1 hreal
    rw [empty_sum B.Y hempty hcmp, hz, mul_zero, LinearMap.zero_apply]

variable (B : Data.{u,v,w,z} L p) (f : (E.S.input E.i).ordinary.Q)

set_option maxHeartbeats 1200000 in
private lemma single (hc : DescentComponentsStatement) (hf : DescentFixedStatement)
    (hx : DescentXiStatement.{u}) (hl : DescentXiLiftStatement)
    (hs : DescentScalarStatement.{u,v,w,s}) (hn : Nonstandard.NonstandardSubstitutionStatement.{s})
    (M : Nonstandard.Presentations.{s}) (hbelow : M.Below (E.S.input E.i).X.dimSC)
    (ha : Local B f M) (h : B.Y.H) (t : L.J p B.Y B.π h) :
    ((order L p t.val : ℂ)^2)⁻¹ * L.contribution p t.val f =
      B.Y.C * (B.Y.o h).factor * ∑ x : B.Y.Profiles h,
        (B.Y.c x.val : ℂ) * ((B.Y.row h x).δ (B.rows h x t) : ℂ) *
          (B.Y.o h).unipotent (B.Y.row h x).f := by
  obtain ⟨r, A, hb, hcov, hlaw⟩ := ha h t
  obtain ⟨hreg, ht, hw, ⟨vol, hC, hval⟩, I, G, gI, gG, aI, aG, U, C, ⟨diagram⟩, ⟨proj⟩⟩ := hcov
  have hcon := (hs.2 hc hf hx hl E L p t.val f B.Y h r vol hreg ht hC hw hval C diagram proj).2.2.2.1
  have he := (hn.2 M _ hbelow F V Unit (fun _ => r) (fun _ => 1) (fun _ => hb)).1 ()
  have hne : (order L p t.val : ℂ) ≠ 0 := by
    have : Nonempty ((E.H (E.child (L.q t.val.1)).val).fix t.val.2.val) :=
      ⟨⟨1, by simp [Chambers.fix, Chambers.Aligned, Chambers.Carries, Intertwines]⟩⟩
    unfold order
    apply Nat.cast_ne_zero.mpr
    exact Nat.card_pos.ne'
  rw [hcon, show Nat.card ((E.H (E.child (L.q t.val.1)).val).fix t.val.2.val) =
    order L p t.val from rfl]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hne), he, germ_sum A (fun x => B.rows h x t) hlaw,
    Occurrence.factor]
  ring

variable [∀ t, Fintype (L.admissible p t)]

private lemma scale_sum (h : B.Y.H)
    (he : ∀ t : L.J p B.Y B.π h, ((order L p t.val : ℂ)^2)⁻¹ * L.contribution p t.val f =
      B.Y.C * (B.Y.o h).factor * ∑ x : B.Y.Profiles h,
        (B.Y.c x.val : ℂ) * ((B.Y.row h x).δ (B.rows h x t) : ℂ) *
          (B.Y.o h).unipotent (B.Y.row h x).f) :
    (∑ t : L.J p B.Y B.π h, ((order L p t.val : ℂ)^2)⁻¹ * L.contribution p t.val f) =
      B.Y.localSum h := by
  rw [Family.localSum]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [DescentUniform.Row.transfer, map_smul, smul_eq_mul,
    ← Equiv.sum_comp (B.rows h x) (fun j => ((B.Y.row h x).δ j : ℂ))]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

private lemma subtract (hdecomp : L.refined p = ∑ h, L.partialSum p B.Y B.π h)
    (he : ∀ h, (∑ t : L.J p B.Y B.π h,
      ((order L p t.val : ℂ)^2)⁻¹ * L.contribution p t.val f) = B.Y.localSum h) :
    L.refined p f - excess L p f = (Nat.card (E.C.central p.mu) : ℂ)⁻¹ *
      (Nat.card ((E.H E.i).fix p) : ℂ)⁻¹ * ∑ h, B.Y.localSum h := by
  rw [hdecomp, excess, finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise B.π,
    Finset.smul_sum, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Expansion.Torus.partialSum, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_sub, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
    weight, mul_inv, ← he h]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [LinearMap.smul_apply, smul_eq_mul, sub_mul, one_mul, sub_sub_cancel]

private lemma finite_sum {α N : Type} [AddCommMonoid N] {S : Set α}
    (h : S.Finite) (a : α → N) : ∑ᶠ p ∈ S, a p = ∑ p ∈ h.toFinset, a p :=
  finsum_mem_eq_sum_of_subset _ (by rw [h.coe_toFinset]; exact Set.inter_subset_left)
    (by rw [h.coe_toFinset])

private lemma average {α N : Type} [AddCommGroup N] [Module ℂ N] {S : Set α}
    (h : S.Finite) (hne : S.Nonempty) (a d : α → N) (y : N) (he : ∀ p ∈ S, a p = y + d p) :
    (Nat.card S : ℂ)⁻¹ • (∑ᶠ p ∈ S, a p) = y + (Nat.card S : ℂ)⁻¹ • (∑ᶠ p ∈ S, d p) ∧
    (y = (Nat.card S : ℂ)⁻¹ • (∑ᶠ p ∈ S, a p) ↔ (∑ᶠ p ∈ S, d p) = 0) := by
  have hcard : Nat.card S = h.toFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, h.coe_toFinset]
  have hc : (Nat.card S : ℂ) ≠ 0 := by
    rw [hcard]
    obtain ⟨p, hp⟩ := hne
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨p, h.mem_toFinset.mpr hp⟩).ne'
  rw [finite_sum h, finite_sum h]
  have hs : (∑ p ∈ h.toFinset, a p) = ∑ p ∈ h.toFinset, (y + d p) :=
    Finset.sum_congr rfl fun p hp => he p (h.mem_toFinset.mp hp)
  rw [hs, Finset.sum_add_distrib, Finset.sum_const, ← hcard, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_add, inv_smul_smul₀ hc]
  refine ⟨rfl, ?_⟩
  rw [eq_comm, add_eq_left, smul_eq_zero]
  exact or_iff_right (inv_ne_zero hc)

end DescentCorrection

open DescentCorrection

set_option maxHeartbeats 1200000 in
theorem descentCorrection : DescentCorrectionStatement := by
  intro hp hc hm href ht hr hu ha hi he hcover hcomp hfix hcon hf hx hl hs hn F _ _ V
    E L x hw hfin hdata S A d
  have hall := ht hp hc hm E L x hw hfin
  have hpair : ∀ p ∈ S, L.refined p = A + excess L p := by
    intro p hpx
    apply LinearMap.ext
    intro f
    obtain ⟨B, M, hbelow, hg, har, hlocal⟩ := hdata p hpx f
    have hadm := hall.2 p hpx
    let _ : ∀ t, Fintype (L.admissible p t) := fun t => (hadm.1 t).fintype
    have hrow := single B f hcomp hfix hx hl hs hn M hbelow hlocal
    have hsub := subtract B f (hadm.2 B.Y B.π).1 (fun h => scale_sum B f h (hrow h))
    have hv := DescentCorrection.evaluate hr hu ha hi he hcover hcomp hfix hcon hf B f hg har
    rw [hpx.2] at hv
    exact sub_eq_iff_eq_add.mp (hsub.trans hv)
  obtain ⟨q, hq, hqx⟩ := (hp F E.C (E.H E.i)).2.2.1 x
  have hS : S.Finite := by
    unfold S
    rw [← hqx]
    exact ((hc F E.C (E.H E.i) q hq).2.2 (hw _)).1
  have havg := (href hp hc hm E L x hw hall.1).2.2.1
  refine ⟨hpair, ?_⟩
  rw [havg]
  exact average hS ⟨q, hq, hqx⟩ (L.refined) (excess L) A hpair

end Langlands.Stabilization.Descent
