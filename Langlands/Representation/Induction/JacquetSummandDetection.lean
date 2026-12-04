import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.Subquotients
import Mathlib.LinearAlgebra.DFinsupp

/-! # Detecting a non-scalar normalized Jacquet action in a simple summand -/

noncomputable section

namespace Langlands.ClosedSemidirect.Character

open CategoryTheory SmoothRep

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {T : Triple G} (θ : Character T)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Suppose a section of the normalized induction of a semisimple datum has all
its values in the parabolic orbit of one coefficient vector or at zero. If its
normalized Jacquet class detects a non-scalar Levi action, the same discrepancy
occurs for the induction of one irreducible summand of the datum. -/
theorem exists_irreducible_summand_of_nonscalar_localization
    (A : SmoothRep.{0, uG, uV} ℂ T.M) (hA : A.representation.IsSemisimpleRepresentation)
    (z : T.M) (c : ℂ) (v : A) (f : θ.normalizedInductionFunctor.obj A)
    (hf : ∀ x : G, θ.eval T.halfModulus A.representation f x = 0 ∨
      ∃ p : T.P, θ.eval T.halfModulus A.representation f x = θ.inducingRepresentation A.representation p v)
    (hnon :
      let I := θ.normalizedInductionFunctor.obj A
      let J := θ.normalizedLocalizationFunctor.obj I
      let y : J := Jacquet.Localization.mk I.representation T.U θ.theta f
      J.representation z y ≠ c • y) :
    ∃ B : SmoothRep.{0, uG, uV} ℂ T.M, B.IsIrreducible ∧
      (∃ i : B ⟶ A, Function.Injective (hom i)) ∧
      (∃ q : A ⟶ B, Function.Surjective (hom q)) ∧
      let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj B)
      ∃ y : J, J.representation z y ≠ c • y := by
  classical
  let R := MonoidAlgebra ℂ T.M
  let : IsSemisimpleModule R A.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule A.representation).mp hA
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R A.representation.asModule
  let S (i : s) := Subrepresentation.ofSubmodule' i.val
  let B (i : s) := subrepresentation A (S i)
  let E (i : s) : (B i).representation.asModule ≃ₗ[R] i.val :=
    LinearEquiv.ofBijective
      ((Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (subtype A (S i)))).codRestrict
        i.val (fun v => v.property))
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
        fun v => ⟨⟨v.val, v.property⟩, rfl⟩⟩
  have hB (i : s) : (B i).IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr ((E i).isSimpleModule_iff.mpr (hs i))
  let q (i : s) : A ⟶ B i := ofHom <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((E i).symm.toLinearMap.comp ((DFinsupp.lapply i).comp e.toLinearMap))
  let j (i : s) : B i ⟶ A := ofHom <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      (e.symm.toLinearMap.comp ((DFinsupp.lsingle i).comp (E i).toLinearMap))
  have hqj (i : s) (x : B i) : hom (q i) (hom (j i) x) = x := by
    change (E i).symm (e (e.symm (DFinsupp.single i (E i x))) i) = x
    rw [e.apply_symm_apply, DFinsupp.single_eq_same, (E i).symm_apply_apply]
  have hqin (i : s) : Function.Injective (hom (j i)) :=
    fun _ _ he => (hqj i _).symm.trans ((congrArg (hom (q i)) he).trans (hqj i _))
  have hqsur (i : s) : Function.Surjective (hom (q i)) := fun x => ⟨hom (j i) x, hqj i x⟩
  let l := (e v).support
  have hv : ∑ i ∈ l, hom (j i) (hom (q i) v) = v := by
    change ∑ i ∈ l, e.symm (DFinsupp.single i (E i ((E i).symm (e v i)))) = v
    simp_rw [LinearEquiv.apply_symm_apply]
    rw [← map_sum]
    change e.symm ((e v).sum DFinsupp.single) = v
    rw [DFinsupp.sum_single, e.symm_apply_apply]
  let I := θ.normalizedInductionFunctor
  let J := θ.normalizedLocalizationFunctor
  let fᵢ (i : s) : I.obj (B i) := hom (I.map (q i)) f
  let f' (i : s) : I.obj A := hom (I.map (j i)) (fᵢ i)
  have hsum : ∑ i ∈ l, f' i = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    let ev : I.obj A →ₗ[ℂ] A :=
      { toFun := fun g => θ.eval T.halfModulus A.representation g x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (∑ i ∈ l, f' i) = ev f
    rw [map_sum]
    have he (i : s) : ev (f' i) = hom (j i) (hom (q i) (ev f)) := rfl
    simp only [he]
    rcases hf x with h | ⟨p, hp⟩
    · change ev f = 0 at h
      simp [h]
    · change ev f = θ.inducingRepresentation A.representation p v at hp
      rw [hp]
      calc
        _ = ∑ i ∈ l, θ.inducingRepresentation A.representation p (hom (j i) (hom (q i) v)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have heq : (hom (q i)) (θ.inducingRepresentation A.representation p v) =
              θ.inducingRepresentation (B i).representation p (hom (q i) v) :=
            (θ.covarianceMap T.halfModulus (hom (q i))).isIntertwining _ _ p v
          have hej := (θ.covarianceMap T.halfModulus (hom (j i))).isIntertwining _ _ p (hom (q i) v)
          exact (congrArg (hom (j i)) heq).trans hej
        _ = _ := by rw [← map_sum, hv]
  let mkA := Jacquet.Localization.mk (I.obj A).representation T.U θ.theta
  let mkB (i : s) := Jacquet.Localization.mk (I.obj (B i)).representation T.U θ.theta
  let jJ (i : s) := hom (J.map (I.map (j i)))
  have hjJ (i : s) : jJ i (mkB i (fᵢ i)) = mkA (f' i) := rfl
  have hn : ∃ i : s, (J.obj (I.obj (B i))).representation z (mkB i (fᵢ i)) ≠
      c • mkB i (fᵢ i) := by
    by_contra! h
    apply hnon
    change (J.obj (I.obj A)).representation z (mkA f) = c • mkA f
    rw [← hsum]
    simp only [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hjJ i, ← (jJ i).isIntertwining, h i, map_smul]
  obtain ⟨i, hi⟩ := hn
  exact ⟨B i, hB i, ⟨j i, hqin i⟩, ⟨q i, hqsur i⟩, ⟨mkB i (fᵢ i), hi⟩⟩

end Langlands.ClosedSemidirect.Character
