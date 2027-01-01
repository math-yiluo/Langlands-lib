import Langlands.Representation.RealReductive.GenericStabilizerStatement
import Langlands.Representation.RealReductive.PrincipalBracketPairingProof
import Langlands.Representation.RealReductive.AdjointCoefficientAlgebra
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.CartanSegmentCutoff
import Langlands.Representation.Archimedean.CoverOppositeParameterGrowth
import Langlands.Representation.RealReductive.ParabolicCartanRho
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detecting an intersection by a generic nilradical character -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private principal_represent from Langlands.Representation.RealReductive.PrincipalBracketPairingProof
open private regularTrace_eq_zero_of_isNilpotent from Langlands.Representation.RealReductive.LieAlgebraJordan
open private pow_finrank_eq_zero_of_mem_contractionSpace from Langlands.Representation.Archimedean.CoverOppositeParameterGrowth
open private dagger_mem_contractionSpace_inv from Langlands.Representation.Archimedean.CoverOppositeCell

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem contract_products {Z Y : A} (hz : Z ∈ P.parabolicSubalgebra)
    (hy : Y ∈ contractionSpace P.regularUnit) :
    Z * Y ∈ contractionSpace P.regularUnit ∧ Y * Z ∈ contractionSpace P.regularUnit := by
  rw [P.parabolicSubalgebra_eq] at hz
  obtain ⟨L, hl, N, hn, rfl⟩ := Submodule.mem_sup.mp hz
  have hc := P.commute_regularUnit_of_mem_leviLie hl
  have hn' := P.nilradical_le_contractionSpace hn
  rw [add_mul, mul_add]
  exact ⟨Submodule.add_mem _ (mul_mem_contractionSpace_of_commute hy hc)
    (mul_mem_contractionSpace hn' hy), Submodule.add_mem _ (mem_contractionSpace_mul_of_commute hy hc)
    (mul_mem_contractionSpace hy hn')⟩

/-- The regular trace annihilator of the nilradical inside the Lie algebra. -/
theorem mem_parabolicSubalgebra_iff_traceForm_nilradical {Z : A} (hz : Z ∈ R.lieAlgebra) :
    Z ∈ P.parabolicSubalgebra ↔ ∀ Y ∈ P.nilradical, traceForm Z Y = 0 := by
  have hf {X : A} (hx : X ∈ P.parabolicSubalgebra) {Y : A} (hy : Y ∈ P.nilradical) :
      traceForm X Y = 0 := by
    have hm := (P.contract_products hx (P.nilradical_le_contractionSpace hy)).1
    exact regularTrace_eq_zero_of_isNilpotent ⟨_, pow_finrank_eq_zero_of_mem_contractionSpace hm⟩
  refine ⟨fun h Y hy => hf h hy, fun h => ?_⟩
  have hs : Z ∈ P.oppositePair.nilradical ⊔ P.parabolicSubalgebra := by
    rw [P.oppositeNilradical_sup_parabolicSubalgebra.1]
    exact hz
  obtain ⟨V, hv, X, hx, rfl⟩ := Submodule.mem_sup.mp hs
  have hd : R.dagger V ∈ P.nilradical := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    rw [P.oppositePair.nilradical_eq_lieAlgebra_inf_contractionSpace] at hv
    refine ⟨R.dagger_mem_lieAlgebra hv.1, ?_⟩
    change R.dagger V ∈ contractionSpace P.regularUnit
    simpa only [P.regularUnit_oppositePair, inv_inv] using
      dagger_mem_contractionSpace_inv P.oppositePair.dagger_units_regularUnit hv.2
  have he := h _ hd
  rw [traceForm_add_left, hf hx hd, add_zero, traceForm_comm] at he
  have hv0 : V = 0 := by
    by_contra hne
    exact (traceForm_dagger_self_pos (R := R) hne).ne' he
  rwa [hv0, zero_add]

/-- A minimal parabolic has no nilpotent directions in its Levi quotient. -/
theorem mem_nilradical_of_isMinimal_of_isNilpotent (hp : P.IsMinimal) {X : A}
    (hx : X ∈ P.parabolicSubalgebra) (hn : IsNilpotent X) : X ∈ P.nilradical := by
  have hxp := hx
  rw [P.parabolicSubalgebra_eq] at hx
  obtain ⟨L, hl, N, hN, rfl⟩ := Submodule.mem_sup.mp hx
  have hc := P.commute_regularUnit_of_mem_leviLie hl
  have hd (m : ℕ) : (L + N) ^ m - L ^ m ∈ contractionSpace P.regularUnit := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', show (L + N) * (L + N) ^ m - L * L ^ m =
          (L + N) * ((L + N) ^ m - L ^ m) + N * L ^ m by noncomm_ring]
      exact Submodule.add_mem _ (P.contract_products hxp ih).1
        (mem_contractionSpace_mul_of_commute (P.nilradical_le_contractionSpace hN) (hc.pow_right m))
  have hnil : IsNilpotent L := by
    obtain ⟨m, hm⟩ := hn
    have he := P.leviProjection_of_mem_contractionSpace (hd m)
    rw [hm, map_sub, map_zero, P.leviProjection_of_commute (hc.pow_right m), zero_sub, neg_eq_zero] at he
    exact ⟨m, he⟩
  have hs : L + R.dagger L ∈ P.splitPart := by
    have h := P.mem_leviLie.mp (P.leviLie.add_mem hl (P.dagger_mem_leviLie hl))
    exact hp _ h.1 (by rw [R.dagger.apply_add, R.dagger.apply_apply, add_comm])
      fun H hH => (h.2 H hH).symm
  have he := ((P.mem_leviLie.mp hl).2 _ hs).eq
  rw [mul_add, add_mul, add_right_inj] at he
  have h0 := R.eq_zero_of_mem_normalCone L he.symm hnil
  rwa [h0, zero_add]

/-- Nilpotence holds in the ambient algebra, even after conjugation. -/
theorem isNilpotent_of_ad_mem_nilradical (g : G) {X : A} (hx : R.ad g⁻¹ X ∈ P.nilradical) :
    IsNilpotent X := by
  have he (Y : A) (m : ℕ) : R.ad g (Y ^ m) = (R.ad g Y) ^ m := by
    induction m with
    | zero => simp [R.ad_apply]
    | succ m ih => rw [pow_succ, R.ad_map_mul, ih, pow_succ]
  have hn := pow_finrank_eq_zero_of_mem_contractionSpace (P.nilradical_le_contractionSpace hx)
  exact ⟨finrank ℝ A, by simpa only [he, R.ad_ad_inv, map_zero] using congrArg (R.ad g) hn⟩

private theorem generic_bracket_mem (X Y : R.lieAlgebra) (hx : (X : A) ∈ P.parabolicSubalgebra)
    (hy : (Y : A) ∈ P.nilradical) : (⁅X,Y⁆ : R.lieAlgebra).val ∈ P.nilradical := by
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
  have h := P.contract_products hx (P.nilradical_le_contractionSpace hy)
  exact ⟨(⁅X,Y⁆ : R.lieAlgebra).property, (contractionSpace P.regularUnit).sub_mem h.1 h.2⟩

variable (B : ParabolicPair R)

private theorem generic_extension (g : G) (f : Dual ℝ R.lieAlgebra)
    (h : ∀ X : R.lieAlgebra, (X : A) ∈ B.nilradical → R.ad g⁻¹ X ∈ P.nilradical → f X = 0) :
    ∃ Z : R.lieAlgebra, R.ad g⁻¹ Z ∈ P.parabolicSubalgebra ∧
      ∀ X : R.lieAlgebra, (X : A) ∈ B.nilradical → f X = traceForm (Z : A) X := by
  let V := P.nilradical.comap (R.ad g⁻¹)
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := R.lieAlgebra.toSubmodule) f
  have he (X : R.lieAlgebra) : F (X : A) = f X := LinearMap.congr_fun hF X
  have hh : F ∈ (B.nilradical ⊓ V).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro X hx
    exact (he ⟨X, nilradical_le_lieAlgebra (P := B) hx.1⟩).trans (h _ hx.1 hx.2)
  rw [Subspace.dualAnnihilator_inf_eq] at hh
  obtain ⟨H, hH, K, hk, rfl⟩ := Submodule.mem_sup.mp hh
  rw [Submodule.mem_dualAnnihilator] at hH hk
  obtain ⟨W, hw, hW⟩ := principal_represent R R.lieAlgebra.toSubmodule K
  have hz := R.dagger_mem_lieAlgebra hw
  refine ⟨⟨R.dagger W, hz⟩, ?_, ?_⟩
  · apply (P.mem_parabolicSubalgebra_iff_traceForm_nilradical (R.ad_mem_lieAlgebra_of_mem g⁻¹ hz)).mpr
    intro Y hy
    have hm : R.ad g Y ∈ V := by
      change R.ad g⁻¹ (R.ad g Y) ∈ P.nilradical
      rwa [← R.ad_mul, inv_mul_cancel, R.ad_one]
    change traceForm (R.ad g⁻¹ (R.dagger W)) Y = 0
    rw [R.traceForm_ad, inv_inv, ← hW _ (R.ad_mem_lieAlgebra_of_mem g (nilradical_le_lieAlgebra (P := P) hy)), hk _ hm]
  · intro X hx
    rw [← he, LinearMap.add_apply, hH _ hx, zero_add]
    exact hW X X.property

private theorem generic_stable (g : G) (hp : B.IsMinimal) (f : Dual ℝ R.lieAlgebra)
    (hb : ∀ X Y : R.lieAlgebra, (X : A) ∈ B.nilradical → (Y : A) ∈ B.nilradical → f ⁅X,Y⁆ = 0)
    (Z : R.lieAlgebra) (hz : R.ad g⁻¹ Z ∈ P.parabolicSubalgebra)
    (he : ∀ X : R.lieAlgebra, (X : A) ∈ B.nilradical → f X = traceForm (Z : A) X)
    (X : R.lieAlgebra) (hx : (X : A) ∈ B.nilradical) (hx' : R.ad g⁻¹ X ∈ P.nilradical) :
    (⁅Z,X⁆ : R.lieAlgebra).val ∈ B.nilradical ∧ R.ad g⁻¹ (⁅Z,X⁆ : R.lieAlgebra).val ∈ P.nilradical := by
  have hP : R.ad g⁻¹ (⁅Z,X⁆ : R.lieAlgebra).val ∈ P.nilradical := by
    change R.ad g⁻¹ ((Z : A) * X - (X : A) * Z) ∈ P.nilradical
    rw [map_sub, R.ad_map_mul, R.ad_map_mul]
    exact P.generic_bracket_mem ⟨_, R.ad_mem_lieAlgebra_of_mem g⁻¹ Z.property⟩
      ⟨_, R.ad_mem_lieAlgebra_of_mem g⁻¹ X.property⟩ hz hx'
  refine ⟨B.mem_nilradical_of_isMinimal_of_isNilpotent hp ?_ (P.isNilpotent_of_ad_mem_nilradical g hP), hP⟩
  apply (B.mem_parabolicSubalgebra_iff_traceForm_nilradical (⁅Z,X⁆ : R.lieAlgebra).property).mpr
  intro Y hy
  let Y' : R.lieAlgebra := ⟨Y, nilradical_le_lieAlgebra (P := B) hy⟩
  change traceForm ((Z : A) * X - (X : A) * Z) Y = 0
  rw [traceForm_commutator_left]
  exact (he ⁅X,Y'⁆ (B.generic_bracket_mem X Y' (B.nilradical_le_parabolicSubalgebra hx) hy)).symm.trans
    (hb X Y' hx hy)

/-! ## The decreasing filtration by integral degree -/

private def degreeTail (D : R.lieAlgebra) (k : ℤ) : Submodule ℝ R.lieAlgebra :=
  ⨆ j : ℤ, ⨆ (_ : k ≤ j), (LieAlgebra.ad ℝ R.lieAlgebra D).eigenspace (j : ℝ)

private theorem degreeTail_step (D : R.lieAlgebra) (k : ℤ) :
    degreeTail D k ≤ (LieAlgebra.ad ℝ R.lieAlgebra D).eigenspace (k : ℝ) ⊔ degreeTail D (k+1) := by
  refine iSup₂_le fun j hj => ?_
  rcases eq_or_lt_of_le hj with rfl | h
  · exact le_sup_left
  · apply le_sup_of_le_right
    exact le_iSup_of_le j (le_iSup (fun _ : k + 1 ≤ j =>
      (LieAlgebra.ad ℝ R.lieAlgebra D).eigenspace (j : ℝ)) h)

private theorem degreeTail_zero (D : R.lieAlgebra) : ∃ k : ℤ, 0 < k ∧ degreeTail D k ≤ ⊥ := by
  obtain ⟨b, hb⟩ := (End.finite_hasEigenvalue (LieAlgebra.ad ℝ R.lieAlgebra D)).bddAbove
  obtain ⟨k, hk⟩ := exists_int_gt (max 0 b)
  rw [max_lt_iff] at hk
  refine ⟨k, by exact_mod_cast hk.1, iSup₂_le fun j hj X hx => ?_⟩
  rw [Submodule.mem_bot]
  by_contra hn
  have hl : (j : ℝ) ≤ b := hb (End.hasEigenvalue_of_hasEigenvector ⟨hx, hn⟩)
  exact hl.not_gt (hk.2.trans_le (by exact_mod_cast hj))

private theorem mem_degreeTail_one (D : B.splitPart) (hd : ∀ i : B.simpleRestrictedRoots, i.val D = 1)
    {Z : R.lieAlgebra} (hz : (Z : A) ∈ B.nilradical) :
    Z ∈ degreeTail (⟨D, B.splitPart_le D.property⟩ : R.lieAlgebra) 1 := by
  let d : R.lieAlgebra := ⟨D, B.splitPart_le D.property⟩
  have hD : D ∈ B.openPositiveChamber :=
    B.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr fun i => by rw [hd]; norm_num
  have hsub : B.nilradical ≤ (degreeTail d 1).map R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun α ha X hx => ?_
    obtain ⟨n, hn⟩ := B.exists_sum_simpleRestrictedRoots ha
    let k : ℤ := ↑(∑ i, n i)
    have he : α D = (k : ℝ) := by
      rw [hn]
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        hd, smul_eq_mul, mul_one, k, Int.cast_natCast, Nat.cast_sum, Int.cast_sum]
    have hk := hD α ha
    rw [he] at hk
    have hk' : 0 < k := by exact_mod_cast hk
    obtain ⟨hl, hX⟩ := B.mem_rootSpace.mp hx
    refine ⟨⟨X, hl⟩, ?_, rfl⟩
    have hle : (LieAlgebra.ad ℝ R.lieAlgebra d).eigenspace (k : ℝ) ≤ degreeTail d 1 :=
      le_iSup_of_le k (le_iSup (fun _ : 1 ≤ k =>
        (LieAlgebra.ad ℝ R.lieAlgebra d).eigenspace (k : ℝ)) hk')
    apply hle
    rw [End.mem_eigenspace_iff, ← he]
    exact Subtype.ext (hX D)
  obtain ⟨X, hx, he⟩ := hsub hz
  exact (show X = Z from Subtype.ext he) ▸ hx

private def traceAgainst (Y : R.lieAlgebra) : Dual ℝ R.lieAlgebra where
  toFun X := traceForm (X : A) Y
  map_add' _ _ := traceForm_add_left _ _ _
  map_smul' _ _ := traceForm_smul_left _ _ _

private theorem traceAgainst_lie (X Y Z : R.lieAlgebra) :
    traceAgainst Z ⁅X,Y⁆ = traceForm (X : A) (⁅Y,Z⁆ : R.lieAlgebra).val :=
  traceForm_commutator_left (X : A) Y Z

private theorem degreeTail_orthogonal {D Y : R.lieAlgebra} {k : ℤ}
    (hy : ⁅D,Y⁆ = ((1 - k : ℤ) : ℝ) • Y) : degreeTail D k ≤ LinearMap.ker (traceAgainst Y) := by
  refine iSup₂_le fun j hj X hx => ?_
  rw [End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx
  have he : traceAgainst Y ⁅X,D⁆ = traceAgainst ⁅D,Y⁆ X := traceAgainst_lie X D Y
  rw [← lie_skew X D, hx, map_neg, map_smul, hy] at he
  change -((j : ℝ) * traceForm (X : A) Y) = traceForm (X : A) (((1-k : ℤ) : ℝ) • Y.val) at he
  rw [traceForm_smul_right] at he
  have hpos : 0 < (j : ℝ) + ((1 - k : ℤ) : ℝ) := by
    rw [← Int.cast_add]
    exact_mod_cast (show 0 < j + (1 - k) by omega)
  apply LinearMap.mem_ker.mpr
  exact (mul_eq_zero.mp (show ((j : ℝ) + ((1 - k : ℤ) : ℝ)) * traceForm (X : A) Y = 0 by
    rw [add_mul]; linarith only [he])).resolve_left hpos.ne'

private theorem degreeTail_higher {D Z Y : R.lieAlgebra} {k : ℤ} (f : Dual ℝ R.lieAlgebra)
    (he : ∀ X : R.lieAlgebra, (X : A) ∈ B.nilradical → f X = traceForm (Z : A) X)
    (hp : ∀ j : ℤ, 0 < j → ∀ X : R.lieAlgebra, ⁅D,X⁆ = (j : ℝ) • X → (X : A) ∈ B.nilradical)
    (hh : ∀ j : ℤ, 1 < j → ∀ X : R.lieAlgebra, ⁅D,X⁆ = (j : ℝ) • X → f X = 0)
    (hy : ⁅D,Y⁆ = ((1 - k : ℤ) : ℝ) • Y) :
    degreeTail D (k+1) ≤ LinearMap.ker ((traceAgainst Y).comp (LieAlgebra.ad ℝ R.lieAlgebra Z)) := by
  refine iSup₂_le fun j hj X hx => ?_
  rw [End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx
  have hdeg : ⁅D,⁅X,Y⁆⁆ = ((j + (1 - k) : ℤ) : ℝ) • ⁅X,Y⁆ := by
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LieAlgebra.ad_apply, traceAgainst_lie,
    ← he _ (hp _ (by omega) _ hdeg)]
  exact hh _ (by omega) _ hdeg

/-- The intersection cannot be both nonzero and annihilated by the generic character. -/
theorem genericStabilizer : GenericStabilizer.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R B P g hp f hf hb hn
  by_contra! h
  obtain ⟨Z, hz, he⟩ := P.generic_extension B g f h
  obtain ⟨d, hd⟩ := (B.simpleRootCoordinates hp).surjective (fun _ => 1)
  have hd' (i : B.simpleRestrictedRoots) : i.val d.val = 1 := congrFun hd i
  let D : R.lieAlgebra := ⟨d.val, B.splitPart_le d.val.property⟩
  obtain ⟨hpos, hhi, hpair⟩ := principalBracketPairing B hp f hf hb d hd'
  have hall (k : ℤ) (hk : 1 ≤ k) : ∀ X : R.lieAlgebra,
      (X : A) ∈ B.nilradical → R.ad g⁻¹ X ∈ P.nilradical → X ∈ degreeTail D k := by
    induction k, hk using Int.leInduction with
    | base => exact fun _ hx _ => B.mem_degreeTail_one d.val hd' hx
    | succ k hk ih =>
      intro X hx hx'
      obtain ⟨hw, hw'⟩ := P.generic_stable B g hp f hb Z hz he X hx hx'
      obtain ⟨U, hu, V, hv, huv⟩ := Submodule.mem_sup.mp (degreeTail_step D k (ih X hx hx'))
      by_cases hu0 : U = 0
      · rw [hu0, zero_add] at huv
        exact huv ▸ hv
      rw [End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hu
      obtain ⟨Y, hy, hne⟩ := hpair k hk U hu hu0
      have hw0 := LinearMap.mem_ker.mp (degreeTail_orthogonal hy (ih ⁅Z,X⁆ hw hw'))
      have hv0 := LinearMap.mem_ker.mp (B.degreeTail_higher f he hpos hhi hy hv)
      rw [LinearMap.comp_apply, LieAlgebra.ad_apply] at hv0
      rw [← huv, lie_add, map_add, hv0, add_zero, traceAgainst_lie] at hw0
      have h1 : ⁅D,⁅U,Y⁆⁆ = ((1 : ℤ) : ℝ) • ⁅U,Y⁆ := by
        rw [leibniz_lie, hu, hy, smul_lie, lie_smul, ← add_smul, ← Int.cast_add,
          show k + (1 - k) = 1 by omega]
      exact (hne ((he _ (hpos 1 (by decide) _ h1)).trans hw0)).elim
  obtain ⟨k, hk, hzero⟩ := degreeTail_zero D
  obtain ⟨X, hx, hx', hne⟩ := hn
  exact hne (congrArg Subtype.val ((Submodule.mem_bot ℝ).mp
    (hzero (hall k hk ⟨X, nilradical_le_lieAlgebra (P := B) hx⟩ hx hx'))))

end Langlands.RealReductive.ParabolicPair
