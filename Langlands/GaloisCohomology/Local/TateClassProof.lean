import Langlands.GaloisCohomology.Local.TateClass
import Langlands.ClassFieldTheory.Local.ClassFormationTateIsomorphismsProof
import Langlands.ClassFieldTheory.Local.RelativeH1Proof

/-! # The finite local fundamental class on every subgroup -/

namespace Langlands.GaloisCohomology.Local

open CategoryTheory ClassFieldTheory.Local

universe u

/-- In cyclic coordinates the class with invariant `1/n` maps to `1`. -/
private theorem order_and_generation {A : Type u} [AddCommGroup A] (n : ℕ) (hn : 0 < n)
    (φ : A →+ RationalModIntegers) (hinj : Function.Injective φ)
    (htor : ∀ x, n • φ x = 0) (a : A) (ha : φ a = rationalClass (1 / (n : ℚ))) :
    addOrderOf a = n ∧ ∀ x, ∃ k : ℤ, x = k • a := by
  let f := φ.codRestrict (denominatorSubgroup n) htor
  let e := denominatorEquiv n hn
  let g := e.symm.toAddMonoidHom.comp f
  have hg : Function.Injective g :=
    e.symm.injective.comp (fun _ _ h => hinj (congrArg Subtype.val h))
  have hga : g a = 1 := by
    change e.symm (f a) = 1
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    change φ a = (denominatorEquiv n hn 1 : RationalModIntegers)
    rw [denominatorEquiv_one, reciprocalClass, ha, one_div]
  constructor
  · rw [← addOrderOf_injective g hg a, hga, ZMod.addOrderOf_one]
  · intro x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (g x)
    refine ⟨k, hg ?_⟩
    rw [map_zsmul, hga, zsmul_eq_mul, mul_one, hk]

/-- Over each intermediate field the restricted class generates relative `H²`
and has order equal to the remaining degree. -/
private theorem restricted_fundamental_class (h : FiniteInvariantStatement.{u})
    (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] (a : relativeCohomology F E 2)
    (ha : IsFiniteFundamentalClass F E K a) (L : IntermediateField F E) :
    addOrderOf (relativeRestriction F L E 2 a) = Module.finrank L E ∧
      ∀ x, ∃ k : ℤ, x = k • relativeRestriction F L E 2 a := by
  let := LocalField.FiniteExtension.normedField F L
  let := LocalField.FiniteExtension.valuativeRel F L
  let := LocalField.FiniteExtension.isLocalField F L
  have : ValuativeExtension F L := spectralFiniteExtension_valuativeExtension F L
  have : IsSepClosure L K :=
    ⟨IsSepClosure.sep_closed F, Algebra.isSeparable_tower_top_of_isSeparable F L K⟩
  obtain ⟨hinj, hrange, -⟩ := h L E K
  refine order_and_generation _ Module.finrank_pos (finiteInvariant L E K) hinj
    (fun x => (hrange _).mp ⟨x, rfl⟩) _ ?_
  have hres := (h F E K).2.2.2 L (spectralFiniteExtension_algebraMap_continuous F L) a
  unfold IsFiniteFundamentalClass at ha
  rw [hres, ha, ← Module.finrank_mul_finrank F L E, ← map_nsmul, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  have hFL : (Module.finrank F L : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

/-- Every subgroup satisfies the Tate conditions for a finite fundamental class. -/
theorem localTateClass : LocalTateClassStatement.{u} := by
  intro h F E K _ _ _ _ _ _ _ _ _ _ _ _ _ _ a ha S
  let L := IntermediateField.fixedField S
  have hS : relativeGaloisSubgroup F L E = S :=
    (relativeGaloisSubgroup_intermediateField F E L).trans
      (IntermediateField.fixingSubgroup_fixedField S)
  obtain ⟨hord, hgen⟩ := restricted_fundamental_class h F E K a ha L
  rw [← hS, ← relativeRestriction_comp_subgroupCohomologyIso]
  let e := (relativeSubgroupCohomologyIso F L E 2).toLinearEquiv
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr ?_, ?_, ?_⟩
  · have : Subsingleton (relativeCohomology L E 1) := finiteRelativeH1Vanishing L E
    exact (relativeSubgroupCohomologyIso F L E 1).toLinearEquiv.symm.injective.subsingleton
  · calc
      _ = addOrderOf (relativeRestriction F L E 2 a) := e.toAddEquiv.addOrderOf_eq _
      _ = Module.finrank L E := hord
      _ = Nat.card Gal(E/L) := (IsGalois.card_aut_eq_finrank L E).symm
      _ = Nat.card (relativeGaloisSubgroup F L E) :=
        Nat.card_congr (relativeGaloisSubgroupEquiv F L E).toEquiv
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := hgen x
    exact ⟨k, map_zsmul e k _⟩

end Langlands.GaloisCohomology.Local
