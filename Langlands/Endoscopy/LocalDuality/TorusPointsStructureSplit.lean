import Langlands.Endoscopy.LocalDuality.TorusPointsStructureSplitStatement
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Mathlib.GroupTheory.Index

/-! # Maximal tori on coefficient points from geometric structure -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LocalDuality
open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false

namespace TorusPoints

open Subgroup

/-- Transfer the Weyl index and impose membership in the identity component. -/
theorem finite_index {A B : Type*} [Group A] [Group B] (e : A ≃* B) (R I : Subgroup A)
    (hi : Finite (A ⧸ I))
    (hw : Finite (normalizer (R : Set A) ⧸ (centralizer (R : Set A)).subgroupOf
      (normalizer (R : Set A)))) :
    Finite (normalizer (R.map e.toMonoidHom : Set B) ⧸
      (centralizer (R.map e.toMonoidHom : Set B) ⊓ I.map e.toMonoidHom).subgroupOf
        (normalizer (R.map e.toMonoidHom : Set B))) := by
  rw [← finiteIndex_iff_finite_quotient, ← isFiniteRelIndex_iff_finiteIndex] at hw ⊢
  have hm := hw.map e.toMonoidHom
  rw [map_normalizer_eq_of_bijective R e.bijective] at hm
  have : I.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hi
  have : (I.map e.toMonoidHom).FiniteIndex := FiniteIndex.map_of_surjective I e.surjective
  apply IsFiniteRelIndex.inf
  · exact isFiniteRelIndex_of_le_left _ (map_centralizer_le_centralizer_image (R : Set A)
      e.toMonoidHom)
  · exact isFiniteRelIndex_iff_finiteIndex.mpr (by infer_instance)

/-- Transport the positive power maps on the unipotent factor. -/
theorem power_map {A B : Type*} [Group A] [Group B] (e : A ≃* B) (V : Subgroup A)
    (h : ∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : V => v ^ n) :
    ∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : V.map e.toMonoidHom => v ^ n := by
  intro n hn
  let f := V.equivMapOfInjective e.toMonoidHom e.injective
  have he : (fun v : V.map e.toMonoidHom => v ^ n) = f ∘ (fun x => x ^ n) ∘ f.symm := by
    funext v
    simp only [Function.comp_apply, map_pow, MulEquiv.apply_symm_apply]
  rw [he]
  exact f.bijective.comp ((h n hn).comp f.symm.bijective)

end TorusPoints

set_option maxHeartbeats 1200000 in
theorem torusPointsStructureSplit : TorusPointsStructureSplitStatement.{u} := by
  intro conj cartan weyl div F K _ _ _ _ _ G _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Smooth G.X.hom := affineCartierSmooth F G inferInstance inferInstance
  let H := baseChanged F K G
  let e := baseChangeCoeffEquiv F K G
  let I := rationalIdentitySubgroup H
  let G0 := I.map e.toMonoidHom
  have hI : I.Normal := normal_rationalIdentitySubgroup H
  refine ⟨G0, hI.map e.toMonoidHom e.surjective, ?_, ?_⟩
  · rintro σ _ ⟨x, hx, rfl⟩
    exact ⟨rationalConjugate F K G σ x,
      rationalConjugate_mem_rationalIdentitySubgroup F K G σ hx,
      baseChangeCoeffEquiv_rationalConjugate F K G σ x⟩
  intro S j T hj ht
  let R := (rationalPoints.map j).range
  have ht' (x : rationalPoints H) : e x ∈ T ↔ x ∈ R := by
    rw [ht]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩
  have he : T = R.map e.toMonoidHom := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (ht' x).trans (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm
  have hjI : R ≤ I := (conj K H S S j j hj hj).1
  refine ⟨he.symm ▸ Subgroup.map_mono hjI, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨s,rfl⟩ := (ht x).mp hx
    obtain ⟨t,rfl⟩ := (ht y).mp hy
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm s t]
  · intro S' j' T' hj' ht₂
    obtain ⟨g, hg, hc⟩ := (conj K H S S' j j' hj hj').2
    refine ⟨e g, ⟨g, hg, rfl⟩, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_inv, ← map_mul, ← map_mul, ht', ht₂]
    refine Iff.trans ?_ (hc x)
    exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩
  obtain ⟨V, hv, hf, hd, hn, hp⟩ := cartan K H S j hj
  refine ⟨V.map e.toMonoidHom, ?_, ?_, ?_, ?_,
    (Group.isNilpotent_congr (V.equivMapOfInjective e.toMonoidHom e.injective)).mp hn,
    TorusPoints.power_map e V hp, ?_, ?_⟩
  · rintro _ ⟨v, h, rfl⟩
    refine ⟨⟨v, (hv v h).1, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (map_mul e x v).symm.trans ((congrArg e ((hv v h).2 x ((ht' x).mp hy))).trans
      (map_mul e v x))
  · rintro _ ⟨x, hx, rfl⟩ hc
    have h (t) (ht₁ : t ∈ R) : t * x = x * t := by
      apply e.injective
      rw [map_mul, map_mul]
      exact hc (e t) ((ht' t).mpr ht₁)
    obtain ⟨t,ht₁,v,hv₁,hx₁⟩ := hf x hx h
    exact ⟨e t, (ht' t).mpr ht₁, e v, ⟨v,hv₁,rfl⟩, (congrArg e hx₁).trans (map_mul e t v)⟩
  · rintro _ h ⟨v, hv₁, rfl⟩
    exact (congrArg e (hd v ((ht' v).mp h) hv₁)).trans (map_one e)
  · rw [he]
    exact TorusPoints.finite_index e R I (finite_rationalComponentQuotient H) (weyl K H S j hj)
  · intro n hn t ht₁
    obtain ⟨s,rfl⟩ := (ht t).mp ht₁
    obtain ⟨r,hr⟩ := (div K S hj.1 n hn).1 s
    refine ⟨e (rationalPoints.map j r), (ht _).mpr ⟨r,rfl⟩, ?_⟩
    change r ^ n = s at hr
    rw [← map_pow, ← map_pow, hr]
  · intro n hn
    have : IsClosedImmersion j.hom.hom.left := hj.2.1
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    let b := e.toMonoidHom.comp (rationalPoints.map j)
    have hb : Function.Injective b := fun _ _ h => (cancel_mono j.hom.hom).mp (e.injective h)
    apply (((div K S hj.1 n hn).2).image b).subset
    rintro y ⟨hy, hy'⟩
    obtain ⟨s,rfl⟩ := (ht y).mp hy
    refine ⟨s, hb ?_, rfl⟩
    rw [map_pow, map_one]
    exact hy'

end Langlands.Endoscopy.LocalDuality
