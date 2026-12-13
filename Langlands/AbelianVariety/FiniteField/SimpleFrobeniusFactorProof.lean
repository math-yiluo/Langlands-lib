import Langlands.AbelianVariety.FiniteField.SimpleFrobeniusFactorStatement
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.AlgebraicGeometry.Picard.SectionCutDimensionProof

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial IsAbelianVariety
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.AbelianScheme.SimpleFactor

open Langlands.AbelianVariety.FrobeniusWeil

variable {k : Type} [Field k] (A : AbelianScheme (Spec (.of k)))

private instance : IsAbelianVariety A.X :=
  (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩

private theorem full_dim {Y : Scheme} (f : Y ⟶ A.X.left) [IsClosedImmersion f]
    (h : (dim A.X : WithBot ℕ∞) ≤ topologicalKrullDim Y) : IsIso f := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have hdim : topologicalKrullDim Y ≤ topologicalKrullDim (Set.range f) :=
    (f.isClosedEmbedding.isInducing.codRestrict
      (fun x => (show f x ∈ Set.range f from ⟨x, rfl⟩))).topologicalKrullDim_le
  have : Surjective f := by
    constructor
    apply Set.range_eq_univ.mp
    by_contra hne
    have hdrop := Langlands.AlgebraicGeometry.Picard.topologicalKrullDim_add_one_le_of_isClosed
      (Set.range f) f.isClosedEmbedding.isClosed_range hne
    rw [IsAbelianVariety.topologicalKrullDim_eq A.X] at hdrop
    exact (not_lt_of_ge (h.trans hdim)) (ENat.WithBot.add_one_le_natCast_iff.mp hdrop)
  exact isIso_of_isClosedImmersion_of_surjective f

private theorem positive_iff : 0 < dim A.X ↔ Nontrivial (End0 A) := by
  let e : Spec (.of k) ⟶ A.X.left := η[A.X].left
  have he : e ≫ A.X.hom = 𝟙 _ := Over.w η[A.X]
  have he₀ : hom (0 : A ⟶ A) = A.X.hom ≫ e := rfl
  constructor
  · intro h
    apply nontrivial_of_ne (1 : End0 A) 0
    intro hzero
    have hi : Rationalization.ofHom (𝟙 A) = Rationalization.ofHom (0 : A ⟶ A) := by
      rw [map_zero]
      exact congrArg CategoryTheory.End.asHom hzero
    obtain ⟨n, hn, hmul⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq _ _).mp hi
    let := (homFiniteFreeField k A A).1
    have hid : 𝟙 A = 0 := smul_right_injective (A ⟶ A) hn hmul
    have he' : A.X.hom ≫ e = 𝟙 _ := he₀.symm.trans (congrArg hom hid.symm)
    have : Subsingleton A.X.left := by
      constructor
      intro x y
      have hx (z : A.X.left) : e (A.X.hom z) = z := by
        rw [← Scheme.Hom.comp_apply, he']
        rfl
      exact (hx x).symm.trans ((congrArg e (Subsingleton.elim _ _)).trans (hx y))
    have hdim := topologicalKrullDim_zero_of_discreteTopology A.X.left
    rw [IsAbelianVariety.topologicalKrullDim_eq A.X] at hdim
    exact (not_le_of_gt h) (by exact_mod_cast hdim)
  · intro h
    by_contra! hzero
    have : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ he
    have : IsIso e := full_dim A e (by
      rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero]
      let x : Spec (.of k) := default
      have : Nonempty (TopologicalSpace.IrreducibleCloseds (Spec (.of k))) :=
        ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg)
    have hid : 𝟙 A = 0 := by
      apply Additive.toMul.injective
      apply Grp.hom_ext
      apply Over.OverMorphism.ext
      change hom (𝟙 A) = hom (0 : A ⟶ A)
      rw [hom_id, he₀]
      exact (cancel_epi e).mp (by simp [← Category.assoc, he])
    exact one_ne_zero (show (1 : End0 A) = 0 from CategoryTheory.End.ext
      (show Rationalization.ofHom (𝟙 A) = 0 by rw [hid, map_zero]))

variable [Finite k] {A} {B : AbelianScheme (Spec (.of k))}

private abbrev F (A : AbelianScheme (Spec (.of k))) := endToEnd0 A (fieldFrobenius A)

private theorem minpoly_F (A : AbelianScheme (Spec (.of k))) :
    minpoly ℚ (F A) = minpoly ℚ (AbelianVariety.frobenius0 A.X) := by
  rw [← minpoly.algHom_eq (end0ToAbelianScheme A.X) (end0ToAbelianScheme_injective A.X),
    end0ToAbelianScheme_frobenius0]
  rfl

private theorem naturality (j : B ⟶ A) (P : ℚ[X]) :
    (aeval (F B) P).asHom ≫ Rationalization.inclusion.map j =
      Rationalization.inclusion.map j ≫ (aeval (F A) P).asHom := by
  have h : (F B).asHom ≫ Rationalization.inclusion.map j =
      Rationalization.inclusion.map j ≫ (F A).asHom := by
    change Rationalization.inclusion.map (fieldFrobenius B).asHom ≫ _ =
      _ ≫ Rationalization.inclusion.map (fieldFrobenius A).asHom
    rw [← Functor.map_comp, ← Functor.map_comp, fieldFrobenius_naturality]
  induction P using Polynomial.induction_on with
  | C a =>
    erw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      CategoryTheory.End.smul_asHom, CategoryTheory.End.smul_asHom, Linear.smul_comp,
      Linear.comp_smul, CategoryTheory.End.one_asHom, CategoryTheory.End.one_asHom,
      Category.id_comp]
  | add p q hp hq =>
    simp only [map_add, CategoryTheory.End.add_asHom, Preadditive.add_comp,
      Preadditive.comp_add, hp, hq]
  | monomial n a ih =>
    erw [pow_succ, ← mul_assoc, map_mul (aeval (F B)), map_mul (aeval (F A)), aeval_X, aeval_X,
      CategoryTheory.End.mul_asHom, CategoryTheory.End.mul_asHom, Category.assoc, ih,
      ← Category.assoc, h, Category.assoc]

private theorem restrict (j : B ⟶ A) [IsClosedImmersion (hom j)] (P : ℚ[X])
    (h : Rationalization.inclusion.map j ≫ (aeval (F A) P).asHom = 0) :
    aeval (F B) P = 0 := by
  obtain ⟨r, n, hn, hr⟩ := exists_quasiRetraction_of_isClosedImmersion j
  rw [← naturality] at h
  have hz := congrArg (fun t => t ≫ Rationalization.inclusion.map r) h
  erw [Category.assoc, ← Functor.map_comp, hr, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    Preadditive.comp_nsmul, Category.comp_id, Limits.zero_comp] at hz
  apply CategoryTheory.End.ext
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne')

private theorem exists_annihilated (P : ℚ[X]) (x : End0 A) (hx : x ≠ 0)
    (h : aeval (F A) P * x = 0) :
    ∃ B : AbelianScheme (Spec (.of k)), 0 < dim B.X ∧ aeval (F B) P = 0 := by
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple x.asHom
  have hf' : Rationalization.inclusion.map f = (a : ℚ) • x.asHom := by
    rw [Int.cast_smul_eq_zsmul]
    exact hf
  obtain ⟨I, p, j, hp, hj, hfac⟩ := schematicImageFactorization f
  have hfac' : Rationalization.inclusion.map p ≫ Rationalization.inclusion.map j =
      (a : ℚ) • x.asHom := by rw [← Functor.map_comp, hfac, hf']
  refine ⟨I, (positive_iff I).mpr ?_, restrict j P ?_⟩
  · apply nontrivial_of_ne (1 : End0 I) 0
    intro hzero
    have hi : 𝟙 (Rationalization.inclusion.obj I) = 0 :=
      congrArg CategoryTheory.End.asHom hzero
    have hz : (a : ℚ) • x.asHom = 0 := by
      erw [← hfac', ← Category.id_comp (Rationalization.inclusion.map j), hi,
        Limits.zero_comp, Limits.comp_zero]
    exact hx (CategoryTheory.End.ext ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast ha)))
  · obtain ⟨s, m, hm, hs⟩ := surjectiveHomQuasiSection k A I p hp
    have hz : (Rationalization.inclusion.map p ≫ Rationalization.inclusion.map j) ≫
        (aeval (F A) P).asHom = 0 := by
      erw [hfac', Linear.smul_comp, ← CategoryTheory.End.mul_asHom, h,
        CategoryTheory.End.zero_asHom, smul_zero]
    have ht := congrArg (fun t => Rationalization.inclusion.map s ≫ t) hz
    erw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hs, Functor.map_nsmul,
      CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp, Preadditive.nsmul_comp,
      Limits.comp_zero, ← Nat.cast_smul_eq_nsmul ℚ] at ht
    exact (smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hm.ne')

private theorem extract (P : ℚ[X])
    (hex : ∃ B : AbelianScheme (Spec (.of k)), 0 < dim B.X ∧ aeval (F B) P = 0) :
    ∃ B : AbelianScheme (Spec (.of k)), AbelianVariety.IsSimple B.X ∧ aeval (F B) P = 0 := by
  classical
  let Q (n : ℕ) := ∃ B : AbelianScheme (Spec (.of k)),
    dim B.X = n ∧ 0 < dim B.X ∧ aeval (F B) P = 0
  have hQ : ∃ n, Q n := by
    obtain ⟨B, hB⟩ := hex
    exact ⟨_, B, rfl, hB⟩
  obtain ⟨B, hdim, hpos, hB⟩ := Nat.find_spec hQ
  refine ⟨B, ⟨hpos, ?_⟩, hB⟩
  intro C _ _ i hi
  by_cases hc : dim C = 0
  · exact Or.inl hc
  right
  let D := AbelianVariety.toAbelianScheme C
  let j : D ⟶ B := i
  have hj : IsClosedImmersion (hom j) := hi
  have hD : aeval (F D) P = 0 := restrict j P (by rw [hB, CategoryTheory.End.zero_asHom,
    Limits.comp_zero])
  have hle : dim B.X ≤ dim D.X := by
    rw [hdim]
    exact Nat.find_min' hQ ⟨D, rfl, Nat.pos_of_ne_zero hc, hD⟩
  apply full_dim B (hom j)
  rw [IsAbelianVariety.topologicalKrullDim_eq D.X]
  exact_mod_cast hle

private theorem complement {E : Type*} [Ring E] [Algebra ℚ E] {y : E} (hy : IsIntegral ℚ y)
    {α : ℂ} (hα : IsIntegral ℚ α) (h : aeval α (minpoly ℚ y) = 0) :
    ∃ x : E, x ≠ 0 ∧ aeval y (minpoly ℚ α) * x = 0 := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ α h
  have hn : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ minpoly.ne_zero hy : minpoly ℚ α * Q ≠ 0)
  refine ⟨aeval y Q, ?_, by rw [← map_mul, ← hQ, minpoly.aeval]⟩
  intro hz
  have hle := natDegree_le_of_dvd (minpoly.dvd ℚ y hz) hn
  rw [hQ, natDegree_mul (minpoly.ne_zero hα) hn] at hle
  have := minpoly.natDegree_pos hα
  omega

end Langlands.AbelianScheme.SimpleFactor

namespace Langlands.AbelianVariety

open Langlands.AbelianScheme.SimpleFactor

/-- A complex Frobenius root occurs on a simple abelian variety over the same field. -/
theorem simpleFrobeniusFactor : SimpleFrobeniusFactorStatement := by
  intro k _ _ A _ _ α h
  have hα := (abelianVarietyFrobeniusWeil k A α h).2.1
  let U := toAbelianScheme A
  have h' : aeval α (minpoly ℚ (F U)) = 0 := by rw [minpoly_F]; exact h
  have hU : IsIntegral ℚ (F U) :=
    FrobeniusWeil.isIntegral_rat_of_int (FrobeniusWeil.isIntegral_frobenius A)
  obtain ⟨x, hx, hx'⟩ := complement hU hα h'
  obtain ⟨B, hs, hB⟩ := extract _ (exists_annihilated _ x hx hx')
  let : Nontrivial (AbelianScheme.End0 B) := (positive_iff B).mp hs.1
  refine ⟨B.X, inferInstance, inferInstance, hs, ?_⟩
  rw [← minpoly_F B]
  exact ((minpoly.eq_iff_aeval_minpoly_eq_zero hα).mpr hB).symm

end Langlands.AbelianVariety
