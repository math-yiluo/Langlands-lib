import Langlands.KTheory.NumberFieldIdelicHilbert
import Langlands.ClassFieldTheory.Global.Artin.CharacterProduct

/-!
# The idelic Hilbert pairing and the Artin action on radicals

For an arbitrary idèle and a principal idèle, the arithmetic Hilbert pairing is
the Kummer character of a radical of the second argument, evaluated at the
inverse of the geometric global Artin symbol of the first argument.
-/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Langlands.ClassFieldTheory.Global.Artin (finiteFactors_support character_product)
open AlgebraicNumberTheory.Valuations HilbertRamification
open Langlands.ClassFieldTheory.Local.Artin
open Polynomial Langlands.ClassFieldTheory.Local.KummerNorm
open scoped BigOperators NumberField IsMulCommutative

universe u v

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

private theorem finitePlaceSteinbergSymbol_eq_kummerCharacter
    {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) {b : Kˣ} {β : L}
    (hβ : β ^ n = algebraMap K L (b : K)) :
    finitePlaceSteinbergSymbol v hζ (finitePlaceLocalArtinInput v x)
        (Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom b) =
      kummerCharacter hζ hβ ((chosenFinitePlaceArtinMonoidHom (L := L) v x)⁻¹) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let C := vK.Completion
  let E := LocalizedCompletion vK w
  let : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let : IsAbelianGalois C E := finitePlaceLocalArtinIsAbelianGalois v w inferInstance
  let j : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  have hj (a : K) : j (algebraMap K L a) = algebraMap C E (algebraMap K C a) :=
    AbsoluteValue.toAlgebraicLocalization_algebraMap vK w.1 w.2 a
  let bC : Cˣ := Units.map (algebraMap K C).toMonoidHom b
  have hβE : (j β) ^ n = algebraMap C E (bC : C) := by
    rw [← map_pow, hβ, hj]
    rfl
  let eD : absoluteValueDecompositionGroup K w.1 ≃* Gal(E / C) :=
    decompositionGroupEquivAlgebraicLocalizationAut vK (RayClass.adicAbv_isNontrivial v) w
  let τ := geometricFiniteArtin C E (finitePlaceLocalArtinInput v x)
  let σ := eD.symm τ
  have hσ : chosenFinitePlaceArtinMonoidHom (L := L) v x = (σ : Gal(L / K)) := by
    rw [chosenFinitePlaceArtinMonoidHom,
      finitePlaceArtinMonoidHomOfExtension_apply_normalized_universe]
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
  change algebraMap C E
    (algebraMap K C
      (((rootsOfUnityEquivOfRingHom (algebraMap K C) hζ).symm
        (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
          (finitePlaceLocalArtinInput v x) bC) : rootsOfUnity n K) : Kˣ)) = _
  rw [rootsOfUnityEquivOfRingHom_symm_apply, algebraMap_hilbertNormResidue _ _ hβE,
    arithmeticFiniteArtin_eq_inv, algebraMap_kummerCharacter, map_div₀]
  exact congrArg (fun y : E => y / j β) haction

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

omit [NumberField K] in
open scoped Classical in
private theorem infiniteArtin_inv_action (v : InfinitePlace K) (hv : v.IsReal)
    (x : v.Completionˣ) (β : L) :
    let w := chosenInfinitePlaceAbove (L := L) v
    let σ := chosenInfinitePlaceArtinMonoidHom (L := L) v x
    w.embedding (σ⁻¹ β) =
      if w.IsRamified K ∧ InfinitePlace.Completion.ringEquivRealOfIsReal hv (x : v.Completion) < 0
      then star (w.embedding β) else w.embedding β := by
  classical
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw := chosenInfinitePlaceAbove_comap (L := L) v
  let A := chosenInfinitePlaceArtinMonoidHom (L := L) v
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  change w.embedding ((A x)⁻¹ β) =
    if w.IsRamified K ∧ e (x : v.Completion) < 0 then star (w.embedding β) else w.embedding β
  by_cases hR : w.IsRamified K
  · have hA (y : v.Completionˣ) :
        A y = if 0 < e (y : v.Completion) then 1
          else ramifiedInfinitePlaceConjugation w hR := by
      rw [show A = infinitePlaceArtinMonoidHomOfPlace v w hw from rfl,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hR hv]
      simp only [← MonoidHom.mem_ker, LocalClassFieldTheory.mem_realUnitsSign_ker_iff]
      rfl
    by_cases hx : e (x : v.Completion) < 0
    · have hAx : A x = A (-1) := by
        rw [hA, hA]
        simp [not_lt_of_ge hx.le]
      rw [hAx, ite_eq_left (And.intro hR hx)]
      exact (chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified v hR).symm.eq β
    · have hx' : 0 < e (x : v.Completion) :=
        lt_of_le_of_ne (le_of_not_gt hx) ((_root_.map_ne_zero e).2 x.ne_zero).symm
      rw [hA, ite_eq_left hx', ite_eq_right (fun h => hx h.2), inv_one, AlgEquiv.one_apply]
  · have hA : A = 1 := infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw
      (not_not.mp hR)
    rw [hA, MonoidHom.one_apply, inv_one, AlgEquiv.one_apply, ite_eq_right (fun h => hR h.1)]

omit [NumberField K] in
private theorem infinitePlaceSteinbergSymbol_eq_kummerCharacter
    (hζ : (primitiveRoots n K).Nonempty) (v : InfinitePlace K)
    (x : v.Completionˣ) {b : Kˣ} {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    infinitePlaceSteinbergSymbol hζ v x
        (Units.map (algebraMap K v.Completion).toMonoidHom b) =
      kummerCharacter hζ hβ ((chosenInfinitePlaceArtinMonoidHom (L := L) v x)⁻¹) := by
  classical
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw := chosenInfinitePlaceAbove_comap (L := L) v
  let A := chosenInfinitePlaceArtinMonoidHom (L := L) v
  change _ = kummerCharacter hζ hβ (A x)⁻¹
  by_cases hv : v.IsReal
  · let f := InfinitePlace.embedding_of_isReal hv
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    rcases eq_one_or_eq_two_of_isReal hζ hv with hn | hn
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
      have hbMap : e (algebraMap K v.Completion (b : K)) = f (b : K) := by
        rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
        change InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
          ((WithAbs.equiv v.1).symm (b : K)) = _
        rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
      rw [infinitePlaceSteinbergSymbol, dite_eq_left hv]
      apply Subtype.ext
      apply Units.ext
      apply f.injective
      apply Complex.ofReal_injective
      let toReal := Units.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv).toMonoidHom
      change (↑(f (((rootsOfUnityEquivOfRingHom f hζ).symm
        (realHilbertSymbol 2 (eq_one_or_eq_two_of_isReal hζ hv) (toReal x)
          (toReal (Units.map (algebraMap K v.Completion).toMonoidHom b)))) : Kˣ)) : ℂ) = _
      rw [rootsOfUnityEquivOfRingHom_symm_apply, realHilbertSymbol_coe,
        ← hj (kummerCharacter hζ hβ (A x)⁻¹ : Kˣ),
        algebraMap_kummerCharacter, map_div₀, infiniteArtin_inv_action v hv x β,
        star_of_square_eq_real hsq]
      change (↑(if 2 = 2 ∧ e (x : v.Completion) < 0 ∧
        e (algebraMap K v.Completion (b : K)) < 0 then (-1 : ℝ) else 1) : ℂ) =
        (if w.IsRamified K ∧ e (x : v.Completion) < 0 then
          (if f (b : K) < 0 then -w.embedding β else w.embedding β) else w.embedding β) /
          w.embedding β
      simp only [hbMap]
      by_cases hb : f (b : K) < 0
      · by_cases hx : e (x : v.Completion) < 0 <;> simp [hx, hb, hR hb, hβ₀]
      · simp [hb, hβ₀]
  · have hu : w.IsUnramified K := InfinitePlace.isUnramified_iff.mpr
      (.inr (hw ▸ InfinitePlace.not_isReal_iff_isComplex.mp hv))
    have hA : A = 1 :=
      infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hu
    rw [infinitePlaceSteinbergSymbol, dite_eq_right hv, hA, MonoidHom.one_apply, inv_one, map_one]
    rfl

end Infinite

/-- The Hilbert pairing with a principal second argument computes the action of inverse
global Artin on any radical of that argument in a finite abelian extension. -/
theorem ideleHilbertPairing_principalIdele_eq_kummerCharacter
    {L : Type v} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hζ : (primitiveRoots n K).Nonempty) (a : IdeleGroup K) {b : Kˣ} {β : L}
    (hβ : β ^ n = algebraMap K L (b : K)) :
    ideleHilbertPairing hζ a (IdeleGroup.principalIdele K b) =
      kummerCharacter hζ hβ ((globalArtinMonoidHom (L := L) a)⁻¹) := by
  classical
  let χ : Gal(L / K) →* rootsOfUnity n K :=
    (kummerCharacter hζ hβ).comp (MulEquiv.inv (Gal(L / K))).toMonoidHom
  let finite (v : HeightOneSpectrum (𝓞 K)) :=
    chosenFinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.finiteComponent v a)
  let infinite (v : InfinitePlace K) :=
    chosenInfinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.infiniteComponent v a)
  have hs : (Function.mulSupport finite).Finite := finiteFactors_support (L := L) a
  have hfactor : ideleHilbertFactor hζ a (IdeleGroup.principalIdele K b) =
      Sum.elim (χ ∘ finite) (χ ∘ infinite) := by
    funext v
    rw [ideleHilbertFactor, idelePlaceComponent_principalIdele]
    rcases v with v | v
    · exact finitePlaceSteinbergSymbol_eq_kummerCharacter hζ v (IdeleGroup.finiteComponent v a) hβ
    · exact infinitePlaceSteinbergSymbol_eq_kummerCharacter hζ v
        (IdeleGroup.infiniteComponent v a) hβ
  have hsub : Function.mulSupport (Sum.elim (χ ∘ finite) (χ ∘ infinite)) ⊆
      ↑(hs.toFinset.disjSum (Finset.univ : Finset (InfinitePlace K))) := by
    rintro (v | v) hv
    · refine Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr (hs.mem_toFinset.mpr ?_))
      exact fun he => hv (show χ (finite v) = 1 by rw [he, map_one])
    · exact Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ v))
  rw [ideleHilbertPairing_apply, hfactor, finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  change _ = χ (globalArtinMonoidHom a)
  have hχ : Function.mulSupport (fun v => χ (finite v)) ⊆ ↑hs.toFinset := by
    intro v hv
    exact hs.mem_toFinset.mpr fun he => hv (show χ (finite v) = 1 by rw [he, map_one])
  rw [mul_comm, ← finprod_eq_prod_of_mulSupport_subset _ hχ]
  exact character_product χ a

end Langlands.KTheory
