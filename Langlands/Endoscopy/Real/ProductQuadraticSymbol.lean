import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.Global.HeckeCharacterNormKernel
import Langlands.KTheory.NumberFieldIdelicHilbertArtin
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-! # The quadratic symbol on idèle classes and discriminants -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global KTheory ClassFieldTheory.Global.Artin GlobalClassFieldTheory.Reciprocity

universe u v
variable {K : Type u} [Field K] [NumberField K]

namespace QuadraticSymbol

theorem roots (K : Type u) [Field K] [NumberField K] : (primitiveRoots 2 K).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

variable (K) in
/-- The two roots of unity viewed as complex signs. -/
def sign : rootsOfUnity 2 K →* ℂˣ :=
  (Units.map (Classical.choice (inferInstance : Nonempty (K →+* ℂ))).toMonoidHom).comp
    (rootsOfUnity 2 K).subtype

theorem sign_apply (z : rootsOfUnity 2 K) :
    (sign K z : ℂ) = if z = 1 then 1 else -1 := by
  split
  · rename_i h
    rw [h, map_one, Units.val_one]
  · rename_i h
    have hs : ((z : Kˣ) : K) ^ 2 = 1 := congrArg Units.val z.property
    have hm := (sq_eq_one_iff.mp hs).resolve_left (fun he => h (Subtype.ext (Units.ext he)))
    let f := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
    change f ((z : Kˣ) : K) = _
    rw [hm, map_neg, map_one]

variable (K) in
def onIdeles : IdeleGroup K →* Kˣ →* ℂˣ :=
  MonoidHom.mk' (fun a => (sign K).comp ((ideleHilbertPairing (roots K) a).comp
    (IdeleGroup.principalIdele K))) (fun a b => MonoidHom.ext fun c => by
      simp only [MonoidHom.comp_apply, map_mul, MonoidHom.mul_apply])

private theorem principal_le_ker : IdeleGroup.principalSubgroup K ≤ (onIdeles K).ker := by
  rintro _ ⟨a, rfl⟩
  apply MonoidHom.ext
  intro b
  change sign K (ideleHilbertPairing (roots K) (IdeleGroup.principalIdele K a)
    (IdeleGroup.principalIdele K b)) = 1
  rw [ideleHilbertPairing_principalIdele, map_one]

end QuadraticSymbol

open QuadraticSymbol

variable (K) in
/-- Arithmetic quadratic Hilbert pairing with a principal second argument. -/
def quadraticSymbol : IdeleClasses K →* Kˣ →* ℂˣ :=
  (QuotientGroup.lift (IdeleGroup.principalSubgroup K) (onIdeles K) principal_le_ker).comp
    (nyllIdeleClassEquiv K).symm.toMulEquiv.toMonoidHom

theorem quadraticSymbol_mk (a : IdeleGroup K) (b : Kˣ) :
    quadraticSymbol K (nyllIdeleClassEquiv K (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)) b =
    sign K (ideleHilbertPairing (roots K) a (IdeleGroup.principalIdele K b)) := by
  unfold quadraticSymbol
  rw [MonoidHom.comp_apply]
  change QuotientGroup.lift _ (onIdeles K) principal_le_ker
    ((nyllIdeleClassEquiv K).symm (nyllIdeleClassEquiv K (QuotientGroup.mk' _ a))) b = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem quadraticSymbol_single (v : KTheory.NumberFieldPlace K) (x : (placeCompletion K v)ˣ) (b : Kˣ) :
    quadraticSymbol K (nyllIdeleClassEquiv K
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (singlePlaceIdele v x))) b =
    sign K (placeSteinbergSymbol (roots K) v x
      (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom b)) := by
  rw [quadraticSymbol_mk, ideleHilbertPairing_swap, ideleHilbertPairing_singlePlaceIdele,
    idelePlaceComponent_principalIdele, ← (placeSteinbergSymbol (roots K) v).swap]

theorem quadraticSymbol_finite (v : FinitePlace K) (x : (FiniteCompletion K v)ˣ) (b : Kˣ) :
    quadraticSymbol K (finiteClassInclusion K v x) b =
    sign K (finitePlaceSteinbergSymbol v (roots K) (finitePlaceLocalArtinInput v x)
      (finitePlaceLocalArtinInput v
        (Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom b))) := by
  rw [finitePlaceLocalArtinInput_units_map_algebraMap, ← nyllIdeleClassEquiv_finitePlaceIdeleClass]
  have h := quadraticSymbol_single (K := K) (.inl v) (finitePlaceLocalArtinInput v x) b
  change quadraticSymbol K (nyllIdeleClassEquiv K (IdeleGroup.finitePlaceIdeleClass v
    (finitePlaceCompletionUnitsContinuousMulEquiv v
      ((finitePlaceCompletionUnitsContinuousMulEquiv v).symm x)))) b = _ at h
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact h

section Artin

variable {E : Type v} [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsAbelianGalois K E]

theorem quadraticSymbol_artin (x : IdeleClasses K) {b : Kˣ} {β : E}
    (hβ : β ^ 2 = algebraMap K E (b : K)) :
    (quadraticSymbol K x b : ℂ) = if arithmeticFiniteArtin K E x β = β then 1 else -1 := by
  obtain ⟨y, rfl⟩ := (nyllIdeleClassEquiv K).surjective x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup K) y
  rw [quadraticSymbol_mk, QuadraticSymbol.sign_apply,
    ideleHilbertPairing_principalIdele_eq_kummerCharacter (roots K) a hβ,
    arithmeticFiniteArtin_apply, ContinuousMulEquiv.symm_apply_apply,
    arithmeticGlobalNormResidueMonoidHom_apply,
    ← globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom,
    globalIdeleClassArtinMonoidHom_mk]
  let σ := (globalArtinMonoidHom (L := E) a)⁻¹
  have hn : β ≠ 0 := (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (hβ ▸
    (map_ne_zero (algebraMap K E)).mpr b.ne_zero)
  have he := algebraMap_kummerCharacter (roots K) hβ σ
  have h : kummerCharacter (roots K) hβ σ = 1 ↔ σ β = β := by
    rw [← div_eq_one_iff_eq hn, ← he, ← map_one (algebraMap K E)]
    exact ⟨by rintro h; rw [h]; rfl, fun h => Subtype.ext (Units.ext ((algebraMap K E).injective h))⟩
  exact if_congr h rfl rfl

theorem quadraticSymbol_continuous_of_root {b : Kˣ} {β : E}
    (hβ : β ^ 2 = algebraMap K E (b : K)) :
    Continuous (fun x => quadraticSymbol K x b) := by
  let : TopologicalSpace (E ≃ₐ[K] E) := ⊥
  let f (σ : E ≃ₐ[K] E) : ℂˣ := if σ β = β then 1 else -1
  have h : (fun x => quadraticSymbol K x b) = f ∘ arithmeticFiniteArtin K E := by
    funext x
    apply Units.ext
    rw [quadraticSymbol_artin x hβ, Function.comp_apply]
    unfold f
    split <;> rfl
  rw [h]
  exact (continuous_of_discreteTopology (f := f)).comp (arithmeticFiniteArtin_continuous_bot K E)

end Artin

theorem quadraticSymbol_sq (x : IdeleClasses K) (b : Kˣ) :
    quadraticSymbol K x b ^ 2 = 1 := by
  obtain ⟨y, rfl⟩ := (nyllIdeleClassEquiv K).surjective x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup K) y
  rw [quadraticSymbol_mk, ← map_pow]
  have ht (z : rootsOfUnity 2 K) : z ^ 2 = 1 := Subtype.ext z.property
  rw [ht, map_one]

theorem quadraticSymbol_of_square (x : IdeleClasses K) {b : Kˣ} (hb : IsSquare (b : K)) :
    quadraticSymbol K x b = 1 := by
  obtain ⟨t, ht⟩ := hb
  have hn : t ≠ 0 := fun h => b.ne_zero (ht.trans (by rw [h, zero_mul]))
  have he : b = (Units.mk0 t hn) ^ 2 := Units.ext (ht.trans (sq t).symm)
  rw [he, map_pow, quadraticSymbol_sq]

open QuadraticAlgebra

theorem quadraticSymbol_continuous (b : Kˣ) :
    Continuous (fun x => quadraticSymbol K x b) := by
  by_cases hb : IsSquare (b : K)
  · simp only [fun x => quadraticSymbol_of_square x hb]
    exact continuous_const
  let : Fact (¬ IsSquare (b : K)) := ⟨hb⟩
  let L := QuadraticAlgebra K (b : K) 0
  let : NumberField L := NumberField.of_module_finite K L
  let : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  apply quadraticSymbol_continuous_of_root (β := (ω : L))
  rw [sq, omega_mul_omega_eq_add]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The Hecke character of a discriminant, including the split case. -/
def quadraticCharacter (b : Kˣ) : HeckeCharacter K where
  toMonoidHom := (quadraticSymbol K).flip b
  continuous_toFun := quadraticSymbol_continuous b

theorem quadraticCharacter_apply (b : Kˣ) (x : IdeleClasses K) :
    quadraticCharacter b x = quadraticSymbol K x b := rfl

theorem quadraticCharacter_normKernel {E : Type v} [Field E] [NumberField E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] {b : Kˣ} (hb : ¬ IsSquare (b : K)) {β : E}
    (hβ : β ^ 2 = algebraMap K E (b : K)) :
    (quadraticCharacter b).HasNormKernel E := by
  let : IsAbelianGalois K E := IsAbelianGalois.of_isCyclic K E
  let : IsSimpleOrder (IntermediateField K E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime K E (by
      rw [Algebra.IsQuadraticExtension.finrank_eq_two]
      decide)
  have hgen : IntermediateField.adjoin K ({β} : Set E) = ⊤ := by
    apply (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
    intro h
    have hm := IntermediateField.subset_adjoin K ({β} : Set E) (Set.mem_singleton β)
    rw [h] at hm
    obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp hm
    apply hb
    exact ⟨t, (algebraMap K E).injective (by rw [map_mul, ht, ← sq, hβ])⟩
  intro x
  change _ ↔ x ∈ (AdelicFunctoriality.ideleClassNorm (K := K) (L := E)).range
  rw [quadraticCharacter_apply, ← Units.val_inj, Units.val_one, quadraticSymbol_artin x hβ,
    ← arithmeticFiniteArtin_ker_ideleClassNorm, MonoidHom.mem_ker]
  split
  · rename_i hx
    have hfix : ∀ z ∈ IntermediateField.adjoin K ({β} : Set E),
        arithmeticFiniteArtin K E x • z = z :=
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K _).mpr
        (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst z; exact hx)
    rw [hgen] at hfix
    exact iff_of_true rfl (AlgEquiv.ext fun z => hfix z (by trivial))
  · rename_i hx
    exact iff_of_false (by norm_num) fun h => hx (by rw [h]; rfl)

theorem quadraticCharacter_eq_one_iff (b : Kˣ) :
    quadraticCharacter b = 1 ↔ IsSquare (b : K) := by
  refine ⟨fun h => ?_, fun hb => ContinuousMonoidHom.ext fun x => quadraticSymbol_of_square x hb⟩
  by_contra hb
  let : Fact (¬ IsSquare (b : K)) := ⟨hb⟩
  let L := QuadraticAlgebra K (b : K) 0
  let : NumberField L := NumberField.of_module_finite K L
  let : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  have hw : (ω : L) ^ 2 = algebraMap K L (b : K) := by
    rw [sq, omega_mul_omega_eq_add]
    simp [Algebra.algebraMap_eq_smul_one]
  have hc : Nat.card (L ≃ₐ[K] L) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => ?_⟩
    obtain ⟨x, rfl⟩ := arithmeticFiniteArtin_surjective K L σ
    rw [← MonoidHom.mem_ker, arithmeticFiniteArtin_ker_ideleClassNorm]
    exact (quadraticCharacter_normKernel hb hw x).mp (by rw [h]; rfl)
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at hc
  contradiction

theorem quadraticCharacter_eq_iff (a b : Kˣ) :
    quadraticCharacter a = quadraticCharacter b ↔ IsSquare ((a / b : Kˣ) : K) := by
  rw [← quadraticCharacter_eq_one_iff, ← div_eq_one]
  have he : quadraticCharacter a / quadraticCharacter b = quadraticCharacter (a / b) := by
    apply ContinuousMonoidHom.ext
    intro x
    exact (map_div (quadraticSymbol K x) a b).symm
  rw [he]

end Langlands.Endoscopy.Real.ProductGlobalization
