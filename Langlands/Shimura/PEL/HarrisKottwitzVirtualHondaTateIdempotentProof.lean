import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateIdempotent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateTwistImageProof
import Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple

/-! # Constructing virtual summands -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.GaloisRepresentation
open Langlands.GaloisRepresentation Langlands.Cohomology.EtaleSmoothProperInertia

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

private theorem rational_split {k : Type} [Field k] {A B : AbelianScheme (Spec (.of k))}
    (q : A ⟶ B) (j : B ⟶ A) (hq : Surjective (hom q)) (hj : IsClosedImmersion (hom j))
    (x : End0 A) (hx : IsIdempotentElem x) (a : ℚ) (ha : a ≠ 0)
    (he : Rationalization.inclusion.map (q ≫ j) = a • x.asHom) :
    ∃ Q : Rationalization.of A ⟶ Rationalization.of B,
      Q ≫ Rationalization.inclusion.map j = x.asHom ∧ Rationalization.inclusion.map j ≫ Q = 𝟙 _ := by
  let G := Rationalization.inclusion (C := AbelianScheme (Spec (.of k)))
  let Q := a⁻¹ • G.map q
  have hQ : Q ≫ G.map j = x.asHom := by
    unfold Q
    erw [Linear.smul_comp, ← G.map_comp, he, inv_smul_smul₀ ha]
  obtain ⟨s, m, hm, hs⟩ := surjectiveHomQuasiSection k A B q hq
  obtain ⟨t, n, hn, ht⟩ := exists_quasiRetraction_of_isClosedImmersion j
  have hs' : ((a * (m : ℚ)⁻¹) • G.map s) ≫ Q = 𝟙 _ := by
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold Q
    rw [Linear.smul_comp, Linear.comp_smul, ← G.map_comp, hs, G.map_nsmul, G.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, show a * (m : ℚ)⁻¹ * a⁻¹ * m = 1 by
        field_simp, one_smul]
  have ht' : G.map j ≫ ((n : ℚ)⁻¹ • G.map t) = 𝟙 _ := by
    rw [Linear.comp_smul, ← G.map_comp, ht, G.map_nsmul, G.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by exact_mod_cast hn.ne')]
  have hi : (Q ≫ G.map j) ≫ Q ≫ G.map j = Q ≫ G.map j := by
    rw [hQ]
    exact congrArg End.asHom hx
  have hl := congrArg (fun y => ((a * (m : ℚ)⁻¹) • G.map s) ≫ y) hi
  simp only [← Category.assoc, hs', Category.id_comp] at hl
  refine ⟨Q, hQ, ?_⟩
  have hr := congrArg (fun y => y ≫ ((n : ℚ)⁻¹ • G.map t)) hl
  simp only [Category.assoc, ht', Category.comp_id] at hr
  exact hr

theorem virtualIdempotent {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (x : End0 X.abelian) : VirtualIdempotentStatement X x := by
  intro hx hc
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple x.asHom
  have hf' : endToEnd0 X.abelian (End.of f) = (a : ℚ) • x := by
    apply End.ext
    rw [End.smul_asHom, Int.cast_smul_eq_zsmul]
    exact hf
  obtain ⟨B, q, j, hq, hj, hfac⟩ := schematicImageFactorization f
  obtain ⟨Q, hQ, hjQ⟩ := rational_split q j hq hj x hx a (by exact_mod_cast ha) (by
    rw [hfac, Int.cast_smul_eq_zsmul]; exact hf)
  obtain ⟨w, hw⟩ := virtualTwistImage p r X.φ (FixedTuple.traitGeometricSpectrumChar (v := v))
    X.arithmetic q j X.twist hq hj (by
      rw [hfac, hf']
      rw [← X.rational_frobeniusP] at hc
      exact hc.smul_right _)
  let Y : VirtualTwist v r := ⟨X.period_pos, B, X.φ, X.arithmetic, w⟩
  let J := Rationalization.inclusion.map j
  have hJ : J ≫ X.frobenius.asHom = Y.frobenius.asHom ≫ J := by
    rw [← X.rational_frobeniusP, ← Y.rational_frobeniusP]
    have he := congrArg (homPToHom0 p B X.abelian) hw
    rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP] at he
    exact he.symm
  refine ⟨Y, Q, J, hQ, hjQ, hJ, ?_⟩
  have H : x.asHom ≫ X.frobenius.asHom = X.frobenius.asHom ≫ x.asHom := congrArg End.asHom hc.eq
  rw [← hQ, Category.assoc, hJ] at H
  have ht := congrArg (fun y => y ≫ Q) H
  change (Q ≫ Y.frobenius.asHom ≫ J) ≫ Q = (X.frobenius.asHom ≫ Q ≫ J) ≫ Q at ht
  have hjQ' : J ≫ Q = 𝟙 (Rationalization.of Y.abelian) := hjQ
  simp only [Category.assoc, hjQ', Category.comp_id] at ht
  erw [Category.comp_id Q] at ht
  exact ht.symm

end Langlands.Shimura.PEL.KottwitzPointCount
