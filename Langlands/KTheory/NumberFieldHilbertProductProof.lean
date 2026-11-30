import Langlands.KTheory.NumberFieldHilbertProductStatement
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility

/-!
# Proof of Hilbert reciprocity over a number field

This file proves `Langlands.KTheory.NumberFieldHilbertProductStatement` as the theorem
`Langlands.KTheory.numberFieldHilbertProduct`. For units `a b` of a number field `K`
containing a primitive `n`-th root of unity, it adjoins an `n`-th root `β` of `b` and
writes every local Hilbert symbol of `a` and `b` as the Kummer character of `β`
evaluated at the inverse of the local Artin factor of the principal idèle of `a`.
The global Artin product formula for principal idèles
(`chosenLocalArtin_product_principalIdele`) then gives the product formula.
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open AlgebraicNumberTheory.Valuations HilbertRamification
open Langlands.ClassFieldTheory.Local.Artin
open Polynomial Langlands.ClassFieldTheory.Local.KummerNorm
open scoped BigOperators NumberField IsMulCommutative

universe u v

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

private theorem localArtinInput_principal (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    finitePlaceLocalArtinInput v (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)) =
      Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a := by
  rw [← finitePlaceLocalArtinInput_units_map_algebraMap v a]
  congr 1

private theorem finiteHilbert_eq_kummerCharacter {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (a : Kˣ) {b : Kˣ} {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    finiteHilbertSymbol hζ v a b =
      kummerCharacter hζ hβ
        ((chosenFinitePlaceArtinMonoidHom (L := L) v
          (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)))⁻¹) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let : IsAbelianGalois C E := finitePlaceLocalArtinIsAbelianGalois v w inferInstance
  let j : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  have hj (x : K) : j (algebraMap K L x) = algebraMap C E (algebraMap K C x) :=
    AbsoluteValue.toAlgebraicLocalization_algebraMap vK w.1 w.2 x
  let bC : Cˣ := Units.map (algebraMap K C).toMonoidHom b
  have hβE : (j β) ^ n = algebraMap C E (bC : C) := by
    rw [← map_pow, hβ, hj]
    rfl
  let eD : absoluteValueDecompositionGroup K w.1 ≃* Gal(E / C) :=
    decompositionGroupEquivAlgebraicLocalizationAut vK (RayClass.adicAbv_isNontrivial v) w
  let τ := geometricFiniteArtin C E (Units.map (algebraMap K C).toMonoidHom a)
  let σ := eD.symm τ
  have hσ : chosenFinitePlaceArtinMonoidHom (L := L) v
      (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)) =
      (σ : Gal(L / K)) := by
    rw [chosenFinitePlaceArtinMonoidHom, finitePlaceArtinMonoidHomOfExtension_apply_normalized_universe,
      localArtinInput_principal]
    rfl
  have haction : τ⁻¹ (j β) = j (((σ : Gal(L / K))⁻¹) β) := by
    have he : eD σ⁻¹ = τ⁻¹ := by rw [map_inv, eD.apply_symm_apply]
    rw [← he]
    exact localizationRamificationGroups_decompositionGroupEquiv_toLocalization
      vK (RayClass.adicAbv_isNontrivial v) w σ⁻¹ β
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K C).injective
  apply (algebraMap C E).injective
  rw [hσ, ← hj (kummerCharacter hζ hβ ((σ : Gal(L / K))⁻¹) : Kˣ)]
  rw [algebraMap_finiteHilbertSymbol]
  rw [algebraMap_hilbertNormResidue _ _ hβE, arithmeticFiniteArtin_eq_inv,
    algebraMap_kummerCharacter, map_div₀]
  exact congrArg (fun x : E => x / j β) haction

private theorem realCompletion_principal (v : InfinitePlace K) (hv : v.IsReal) (a : Kˣ) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
        (IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a) : v.Completion) =
      InfinitePlace.embedding_of_isReal hv (a : K) := by
  rw [IdeleGroup.infiniteComponent_principalIdele,
    InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
    ((WithAbs.equiv v.1).symm (a : K)) = _
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]

private theorem star_of_square_eq_real {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ)) :
    star z = if r < 0 then -z else z := by
  have hre : z.re * z.re - z.im * z.im = r := by
    simpa only [pow_two, Complex.mul_re, Complex.ofReal_re] using congrArg Complex.re h
  have him : z.re * z.im + z.im * z.re = 0 := by
    simpa only [pow_two, Complex.mul_im, Complex.ofReal_im] using congrArg Complex.im h
  have hprod : z.re * z.im = 0 := by linarith only [him, mul_comm z.im z.re]
  split_ifs with hr
  · have hz : z.re = 0 := (mul_eq_zero.mp hprod).resolve_right (fun hi => by
      rw [hi, mul_zero, sub_zero] at hre
      exact (not_lt_of_ge (hre ▸ mul_self_nonneg z.re)) hr)
    apply Complex.ext <;> simp [hz]
  · have hz : z.im = 0 := by
      rcases mul_eq_zero.mp hprod with hzero | hzero
      · by_contra hi
        rw [hzero, zero_mul, zero_sub] at hre
        exact (not_lt_of_ge (le_of_not_gt hr)) (by nlinarith only [hre, sq_pos_of_ne_zero hi])
      · exact hzero
    apply Complex.ext <;> simp [hz]

section Infinite

variable {L : Type v} [Field L] [Algebra K L] [IsGalois K L]

open scoped Classical in
private theorem infiniteArtin_inv_action (v : InfinitePlace K) (hv : v.IsReal)
    (a : Kˣ) (β : L) :
    let w := chosenInfinitePlaceAbove (L := L) v
    let σ := chosenInfinitePlaceArtinMonoidHom (L := L) v
      (IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a))
    w.embedding (σ⁻¹ β) =
      if w.IsRamified K ∧ InfinitePlace.embedding_of_isReal hv (a : K) < 0 then
        star (w.embedding β) else w.embedding β := by
  classical
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw := chosenInfinitePlaceAbove_comap (L := L) v
  let A := chosenInfinitePlaceArtinMonoidHom (L := L) v
  let x := IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a)
  change w.embedding ((A x)⁻¹ β) = _
  by_cases hR : w.IsRamified K
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    have hA (y : v.Completionˣ) :
        A y = if 0 < e (y : v.Completion) then 1
          else ramifiedInfinitePlaceConjugation w hR := by
      rw [show A = infinitePlaceArtinMonoidHomOfPlace v w hw from rfl,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hR hv]
      simp only [← MonoidHom.mem_ker, LocalClassFieldTheory.mem_realUnitsSign_ker_iff]
      rfl
    by_cases ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0
    · have hAx : A x = A (-1) := by
        rw [hA, hA, show e (x : v.Completion) = _ from realCompletion_principal v hv a]
        simp [e, not_lt_of_ge ha.le]
      rw [hAx, ite_eq_left (And.intro hR ha)]
      exact (chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified v hR).symm.eq β
    · have ha' : 0 < InfinitePlace.embedding_of_isReal hv (a : K) :=
        lt_of_le_of_ne (le_of_not_gt ha)
          ((_root_.map_ne_zero (InfinitePlace.embedding_of_isReal hv)).2 a.ne_zero).symm
      rw [hA, show e (x : v.Completion) = _ from realCompletion_principal v hv a,
        ite_eq_left ha', ite_eq_right (fun h => ha h.2), inv_one, AlgEquiv.one_apply]
  · have hA : A = 1 := infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw
      (not_not.mp hR)
    rw [hA, MonoidHom.one_apply, inv_one, AlgEquiv.one_apply, ite_eq_right (fun h => hR h.1)]

private theorem infiniteHilbert_eq_kummerCharacter
    (hζ : (primitiveRoots n K).Nonempty) (v : InfinitePlace K)
    (a : Kˣ) {b : Kˣ} {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    infiniteHilbertSymbol hζ v a b =
      kummerCharacter hζ hβ
        ((chosenInfinitePlaceArtinMonoidHom (L := L) v
          (IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a)))⁻¹) := by
  classical
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw := chosenInfinitePlaceAbove_comap (L := L) v
  let A := chosenInfinitePlaceArtinMonoidHom (L := L) v
  let x := IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a)
  change infiniteHilbertSymbol hζ v a b = kummerCharacter hζ hβ (A x)⁻¹
  by_cases hv : v.IsReal
  · let f := InfinitePlace.embedding_of_isReal hv
    have hn : n = 1 ∨ n = 2 := by
      obtain ⟨ζ, hprim⟩ := hζ
      exact (exists_isPrimitiveRoot_real_iff n (NeZero.pos n)).mp
        ⟨f ζ, ((mem_primitiveRoots (NeZero.pos n)).mp hprim).map_of_injective f.injective⟩
    rcases hn with hn | hn
    · subst n
      have : Subsingleton (rootsOfUnity 1 K) := by rw [rootsOfUnity_one]; infer_instance
      exact Subsingleton.elim _ _
    · subst n
      have hbaseReal : (w.comap (algebraMap K L)).IsReal := hw ▸ hv
      have hj (c : K) : w.embedding (algebraMap K L c) = (f c : ℂ) := by
        rw [InfinitePlace.embedding_of_isReal_apply]
        exact (RingHom.congr_fun
          ((congrArg InfinitePlace.embedding hw).symm.trans
            (InfinitePlace.comap_embedding_of_isReal _ hbaseReal)) c).symm
      have hsq : (w.embedding β) ^ 2 = (f (b : K) : ℂ) := by rw [← map_pow, hβ, hj]
      have hb₀ : f (b : K) ≠ 0 := (_root_.map_ne_zero f).2 b.ne_zero
      have hβ₀ : w.embedding β ≠ 0 := by
        intro h
        rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
        exact hb₀ (Complex.ofReal_injective (hsq.symm.trans Complex.ofReal_zero.symm))
      have hR (hb : f (b : K) < 0) : w.IsRamified K := by
        refine InfinitePlace.isRamified_iff.mpr ⟨?_, hbaseReal⟩
        rw [← InfinitePlace.not_isReal_iff_isComplex]
        intro hwr
        have hr : (InfinitePlace.embedding_of_isReal hwr β) ^ 2 = f (b : K) := by
          apply Complex.ofReal_injective
          rw [Complex.ofReal_pow, InfinitePlace.embedding_of_isReal_apply, hsq]
        exact (not_lt_of_ge (hr ▸ sq_nonneg _)) hb
      apply Subtype.ext
      apply Units.ext
      apply f.injective
      apply Complex.ofReal_injective
      rw [coe_infiniteHilbertSymbol_of_isReal hζ hv a b,
        ← hj (kummerCharacter hζ hβ (A x)⁻¹ : Kˣ), algebraMap_kummerCharacter, map_div₀,
        infiniteArtin_inv_action v hv a β, star_of_square_eq_real hsq, apply_ite f, map_neg,
        map_one]
      change (↑(if 2 = 2 ∧ f (a : K) < 0 ∧ f (b : K) < 0 then (-1 : ℝ) else 1) : ℂ) =
        (if w.IsRamified K ∧ f (a : K) < 0 then
          (if f (b : K) < 0 then -w.embedding β else w.embedding β) else w.embedding β) /
          w.embedding β
      by_cases hb : f (b : K) < 0
      · by_cases ha : f (a : K) < 0 <;> simp [ha, hb, hR hb, hβ₀]
      · simp [hb, hβ₀]
  · have hu : w.IsUnramified K := InfinitePlace.isUnramified_iff.mpr
      (.inr (hw ▸ InfinitePlace.not_isReal_iff_isComplex.mp hv))
    have hA : A = 1 :=
      infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hu
    rw [infiniteHilbertSymbol_of_isComplex hζ
      (InfinitePlace.not_isReal_iff_isComplex.mp hv), hA, MonoidHom.one_apply, inv_one, map_one]

end Infinite

/-- Hilbert reciprocity for the local Hilbert symbols of a number field. The Kummer
character of an `n`-th root of `b`, composed with inversion, carries the local Artin
factors of the principal idèle of `a` to the local Hilbert symbols of `a` and `b`, and
the product of these Artin factors is one. -/
theorem numberFieldHilbertProduct :
    NumberFieldHilbertProductStatement.{u} := @fun K _ _ n _ hζ a b => by
  classical
  let L := radicalField K n (b : K)
  let : NumberField L := {
    to_charZero := inferInstance
    to_finiteDimensional := FiniteDimensional.trans ℚ K L }
  let : IsAbelianGalois K L := isAbelianGalois_radicalField hζ b
  let β := rootOfSplitsXPowSubC (NeZero.pos n) (b : K) L
  have hβ : β ^ n = algebraMap K L (b : K) := rootOfSplitsXPowSubC_pow (b : K) L
  let χ : Gal(L / K) →* rootsOfUnity n K :=
    (kummerCharacter hζ hβ).comp (MulEquiv.inv (Gal(L / K))).toMonoidHom
  let x := IdeleGroup.principalIdele K a
  let finite (v : HeightOneSpectrum (𝓞 K)) :=
    chosenFinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.finiteComponent v x)
  let infinite (v : InfinitePlace K) :=
    chosenInfinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.infiniteComponent v x)
  have hs := finitePlaceArtinFactors_hasFiniteMulSupport (L := L) x
  have hfinite : (fun v => finiteHilbertSymbol hζ v a b) = χ ∘ finite := by
    funext v
    change _ = kummerCharacter hζ hβ (finite v)⁻¹
    exact finiteHilbert_eq_kummerCharacter (L := L) hζ v a hβ
  have hinfinite : (fun v => infiniteHilbertSymbol hζ v a b) = χ ∘ infinite := by
    funext v
    change _ = kummerCharacter hζ hβ (infinite v)⁻¹
    exact infiniteHilbert_eq_kummerCharacter (L := L) hζ v a hβ
  rw [hfinite, hinfinite]
  refine ⟨hs.fun_comp (map_one χ), ?_⟩
  change (∏ v, χ (infinite v)) * (∏ᶠ v, χ (finite v)) = 1
  rw [← map_prod, ← χ.map_finprod hs, ← map_mul]
  rw [show (∏ v, infinite v) * (∏ᶠ v, finite v) = 1 from
    chosenLocalArtin_product_principalIdele (L := L) a, map_one]

end Langlands.KTheory
