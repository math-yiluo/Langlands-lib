import Langlands.Ngo.Counting.CompletedTorusKernel
import Langlands.Ngo.Counting.CompletedCocycleProof
import Langlands.Ngo.Counting.CompletedTorusComparisonProof
import Langlands.Ngo.Counting.PeriodicTransportProof
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Frobenius coboundaries and the kernel of change of coefficients -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy BaseChange.Unitary
open Endoscopy.LocalDuality Endoscopy.StableOrbit

universe u v w r

section

variable {R : Type u} [CommGroup R] {P : Type v} [CommGroup P]
  {H : Type w} [Group H]

private lemma changeRepresentative (ρ : R ≃* R) (s : P ≃* P) (φ : R →* P)
    (hs : Function.Surjective φ) (he : ∀ x, φ (ρ x) = s (φ x))
    (hl : ∀ k, φ k = 1 → ∃ b, k * ρ b = b)
    {x z : R} (h : twistClass s (φ x) = twistClass s (φ z)) :
    ∃ d, d⁻¹ * x * ρ d = z := by
  obtain ⟨p, hp⟩ := (twistClass_eq_one_iff s (φ x * (φ z)⁻¹)).mp (by
    rw [map_mul, map_inv, h, mul_inv_cancel])
  obtain ⟨d, rfl⟩ := hs p
  let k := d⁻¹ * (x * z⁻¹) * ρ d
  have hk : φ k = 1 := by
    unfold k
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, he, ← hp]
    group
  obtain ⟨b, hb⟩ := hl k hk
  refine ⟨d * b, ?_⟩
  calc
    _ = b⁻¹ * (k * ρ b) * z := by
      unfold k
      rw [map_mul, mul_inv_rev]
      simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left]
    _ = z := by rw [hb, inv_mul_cancel, one_mul]

private lemma sameCoboundary (ρ : R ≃* R) (σ : H ≃* H) (t : R →* H)
    (he : ∀ x, t (ρ x) = σ (t x)) {x z : R} (hd : ∃ d, d⁻¹ * x * ρ d = z) :
    (∃ g, g⁻¹ * σ g = t x) ↔ ∃ g, g⁻¹ * σ g = t z := by
  obtain ⟨d, rfl⟩ := hd
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, frobeniusCoboundary_mul_right he hg d⟩
  · rintro ⟨g, hg⟩
    refine ⟨_, (frobeniusCoboundary_mul_right he hg d⁻¹).trans (congrArg t ?_)⟩
    rw [map_inv]
    group

private lemma integralCriterion (σ : H ≃* H) (U : Subgroup H)
    (hl : ∀ a ∈ U, ∃ b, a * σ b = b) (z : H) :
    (∃ g, g⁻¹ * σ g = z) ↔ ∃ g, g⁻¹ * z * σ g ∈ U := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv, map_inv, mul_inv_cancel_left, mul_inv_cancel]
    exact U.one_mem
  · rintro ⟨g, hg⟩
    obtain ⟨b, hb⟩ := hl _ hg
    refine ⟨(g * b)⁻¹, ?_⟩
    rw [inv_inv, map_inv, map_mul, mul_inv_eq_iff_eq_mul]
    calc
      g * b = g * (g⁻¹ * z * σ g * σ b) := congrArg (g * ·) hb.symm
      _ = _ := by group

end

section

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {A : Type v} [CommGroup A]
  [MulDistribMulAction Γ A] {B : Type w} [Group B] [MulDistribMulAction Γ B]

private lemma inertiaRepresentative (I : Subgroup Γ) [I.Normal] (D : Γ)
    (hD : IsFrobeniusLift I D) (ha : ∀ a : A, IsLocallyConstant (fun v : Γ => v • a))
    [IsTopologicalGroup Γ] [CompactSpace Γ] (hv : TrivialOnInertia I A)
    (c : LocallyConstantH1 Γ A) :
    ∃ (w : Cocycle Γ A) (hw : IsLocallyConstant w.val), (∀ i : I, w.val i.val = 1) ∧
      lcClass w hw = c ∧ ∃ a : fixedGroup I A, a.val = w.val D := by
  obtain ⟨z, hz, hc⟩ := c.property
  obtain ⟨b, hb⟩ := hv z hz
  let w : Cocycle Γ A := ⟨fun v => b⁻¹ * z.val v * (v • b), fun v k => by
    dsimp only
    rw [z.property, mul_smul, smul_mul', smul_mul', smul_inv']
    group⟩
  have hw : IsLocallyConstant w.val := ((IsLocallyConstant.const b⁻¹).mul hz).mul (ha b)
  have hi (i : I) : w.val i.val = 1 := by
    change b⁻¹ * z.val i.val * (i.val • b) = 1
    rw [hb]
    group
  refine ⟨w, hw, hi, Subtype.ext ?_, ⟨_, ((cyclicCocycle Γ I D hD A ha).1 w hw hi).1⟩, rfl⟩
  exact Eq.trans (Eq.symm (Quotient.sound ⟨b, fun _ => rfl⟩)) hc

private def unitCocycle (Γ : Type u) [Group Γ] (B : Type v) [Group B]
    [MulDistribMulAction Γ B] : Cocycle Γ B := ⟨fun _ => 1, fun _ _ => by simp⟩

private lemma mapNeutral (I : Subgroup Γ) (D : Γ) (i : A →* B)
    (hi : ∀ (v : Γ) a, i (v • a) = v • i a)
    (w : Cocycle Γ A) (hw : IsLocallyConstant w.val)
    (b : fixedGroup I B) (hb : i (w.val D) = b.val)
    {H : Type r} [Group H] (J : fixedGroup I B →* H) (σ : H ≃* H)
    (h : ∃ p q : fixedGroup I B, p.val = (unitCocycle Γ B).val D ∧
      q.val = (mapCocycle i hi w).val D ∧
      (Quotient.mk (cohomologySetoid Γ B) (unitCocycle Γ B) =
        Quotient.mk _ (mapCocycle i hi w) ↔ ∃ g, J q = g⁻¹ * J p * σ g)) :
    mapH1 i hi (lcClass w hw).val = neutral Γ B ↔ ∃ g, g⁻¹ * σ g = J b := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  have hp' : p = 1 := Subtype.ext hp
  have hq' : q = b := Subtype.ext (hq.trans hb)
  rw [hp', hq', map_one] at h
  rw [eq_comm]
  exact h.trans (exists_congr fun g => by rw [mul_one, eq_comm])

private lemma abstractKernel [IsTopologicalGroup Γ] [CompactSpace Γ]
    (I : Subgroup Γ) [I.Normal] (D : Γ) (hD : IsFrobeniusLift I D)
    (ha' : ∀ a : A, IsLocallyConstant (fun v : Γ => v • a)) (hv : TrivialOnInertia I A)
    {R P H : Type r} [CommGroup R] [CommGroup P] [Group H]
    (j : fixedGroup I A →* R) (ρ : R ≃* R) (s : P ≃* P) (φ : R →* P)
    (hsur : Function.Surjective φ) (hφ : ∀ x, φ (ρ x) = s (φ x))
    (hl : ∀ k, φ k = 1 → ∃ b, k * ρ b = b)
    (e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s))
    (he : IsFrobeniusComparison I D j s φ e)
    (i : A →* B) (hi : ∀ (v : Γ) a, i (v • a) = v • i a)
    (J : fixedGroup I B →* H) (σ : H ≃* H) (t : R →* H)
    (ht : ∀ x, t (ρ x) = σ (t x))
    (hs : ∀ a, ∃ b, i a.val = b.val ∧ t (j a) = J b)
    (hc : ∀ (z w : Cocycle Γ B), IsLocallyConstant z.val → IsLocallyConstant w.val →
      (∀ i : I, z.val i.val = 1) → (∀ i : I, w.val i.val = 1) →
      ∃ p q : fixedGroup I B, p.val = z.val D ∧ q.val = w.val D ∧
        (Quotient.mk (cohomologySetoid Γ B) z = Quotient.mk _ w ↔
          ∃ g, J q = g⁻¹ * J p * σ g) ∧
        ∀ g, J q = g⁻¹ * J p * σ g → ∃! u : fixedGroup I B, J u = g ∧
          ∀ v : Γ, w.val v = u.val⁻¹ * z.val v * (v • u.val))
    (c : LocallyConstantH1 Γ A) (z : R) (hz : (e c).val = twistClass s (φ z)) :
    mapH1 i hi c.val = neutral Γ B ↔ ∃ g, g⁻¹ * σ g = t z := by
  obtain ⟨w, hw, hwi, hwc, a, ha⟩ :=
    inertiaRepresentative I D hD ha' hv c
  have htw : twistClass s (φ (j a)) = twistClass s (φ z) := by
    rw [← hwc] at hz
    exact (he w hw 1 (fun v => by rw [hwi, smul_one, inv_one, mul_one]) a
      (by rw [ha, smul_one, inv_one, one_mul, mul_one])).symm.trans hz
  obtain ⟨b, hb, hbj⟩ := hs a
  have hm (v : I) : (mapCocycle i hi w).val v.val = 1 := by
    change i (w.val v.val) = 1
    rw [hwi, map_one]
  obtain ⟨p, q, hp, hq, hpq, _⟩ := hc (unitCocycle Γ B) (mapCocycle i hi w)
    (IsLocallyConstant.const 1) (hw.comp i) (fun _ => rfl) hm
  have h₁ : mapH1 i hi c.val = neutral Γ B ↔ ∃ g, g⁻¹ * σ g = t (j a) := by
    rw [← hwc, hbj]
    exact mapNeutral I D i hi w hw b ((congrArg i ha.symm).trans hb) J σ
      ⟨p, q, hp, hq, hpq⟩
  have hd := changeRepresentative ρ s φ hsur hφ hl htw
  exact h₁.trans (sameCoboundary ρ σ t ht hd)

end

set_option maxHeartbeats 1950000 in
/-- Passing the torus twist to the target and testing its class there. -/
theorem completedTorusKernel : CompletedTorusKernelStatement.{u} := by
  intro F _ _ _ _ Fr hFr K I L τ
  have joint := completedTorusComparison F Fr hFr
  let hτ := joint.choose
  refine ⟨hτ, ?_⟩
  intro T hT M _ hM A s φ
  have : IsAffine T.X.left := hT.isMultiplicativeType.isAffine
  have : LocallyOfFiniteType T.X.hom := hT.isMultiplicativeType.locallyOfFiniteType
  have : Smooth M.group.X.hom := hM
  have : ConnectedSpace (integralSpecialFibre F M.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected M.group (IntegralModel.residueBaseMap ↥𝒪[F])
  have cmp := joint.choose_spec T hT M hM
  have hv : TrivialOnInertia I A := cmp.1
  let j := cmp.2.choose
  have spec := cmp.2.choose_spec.choose_spec.choose_spec
  have hj : IsCompletedPointMap F T.toGrp j := by with_reducible exact spec.1
  have hu : ∃! e, IsFrobeniusComparison I Fr j s φ e := by with_reducible exact spec.2.2.1
  let e := hu.exists.choose
  have he : IsFrobeniusComparison I Fr j s φ e := hu.exists.choose_spec
  refine ⟨j, e, ?_, ?_, ?_⟩
  · with_reducible exact hj
  · with_reducible exact he
  intro G _ _ f i t σ
  let ρ := rationalConjugate F L T.toGrp τ
  have hi (v : Gal(K/F)) (a : A) : i (v • a) = v • i a :=
    (DFunLike.congr_fun (affinePointsTarget_naturality T.toGrp f
      (CommAlgCat.ofHom v.toAlgHom)) a).symm
  have ht (x) : t (ρ x) = σ (t x) := (rationalConjugate_naturality F L f τ x).symm
  have exJ := (completedPointDescent F G).1.exists
  let J := exJ.choose
  have hJ := exJ.choose_spec
  have hs := ((completedPointDescent F T.toGrp).2 j hj).2.2 G f J hJ
  have hs₁ := hs.1
  have hc := (completedCocycle F G).2 Fr hFr J hJ
  refine ⟨hi, ?_⟩
  intro c z hz h
  have hl (k) (hk : φ k = 1) : ∃ b, k * ρ b = b := by
    obtain ⟨b, _, hb⟩ := (completedLang F Fr hFr).2 M 1 Nat.one_pos k
      ((picardClass_eq_one M L k).mp hk)
    exact ⟨b, hb⟩
  have h₂ : h ↔ ∃ g, g⁻¹ * σ g = t z := by
    exact abstractKernel I Fr ((completedPoints F).2 Fr hFr).1
      (completedCocycle F T.toGrp).1 hv j ρ s φ (picardClass_surjective M L)
      (fun x => (picardAut_class M L τ hτ x).symm) hl e he i hi J σ t ht
      (by with_reducible exact hs₁) (by with_reducible exact hc) c z hz
  refine ⟨h₂, ?_⟩
  intro N _ hN
  have : Smooth N.group.X.hom := hN
  have : ConnectedSpace (integralSpecialFibre F N.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected N.group (IntegralModel.residueBaseMap ↥𝒪[F])
  refine h₂.trans (integralCriterion σ (N.baseChangeValued L).integralPoints ?_ (t z))
  intro k hk
  obtain ⟨d, _, hd⟩ := (completedLang F Fr hFr).2 N 1 Nat.one_pos k hk
  exact ⟨d, hd⟩

end Langlands.Ngo.Counting
