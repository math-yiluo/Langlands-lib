import Langlands.Global.Arithmetic.HarrisProposition48MackeyData
import Langlands.Global.Arithmetic.HarrisDatumArchimedean
import Langlands.Global.HeckeCharacterTransport
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Global.AdelicFunctoriality.MixedWeakApproximation

/-! # Algebraicity of the composite of a Hecke character with the norm

If `χ` is a Hecke character of a totally complex field `A` which is algebraic after the
twist by `‖·‖^{b/2}`, then so is `χ ∘ N_{C/A}` for every totally complex extension `C` of
`A`; in particular `χ ∘ N_{C/A}` is algebraic when `χ` is. The infinity type of
`χ ∘ N_{C/A}` at an embedding `σ` of `C` is that of `χ` at `σ` restricted to `A`. -/

noncomputable section

namespace Langlands.Global.Harris

open NumberField InfinitePlace.Completion AdelicFunctoriality
open scoped NumberField.LiesOver InfiniteExtension

section Infinite

variable {K L M : Type*} [Field K] [Field L] [Field M]

private def completedMap (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L)
    (h : w.comap f = v) : v.Completion →+* w.Completion := by
  subst v
  exact infiniteCompletionMap f w

private theorem completedMap_coe (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L)
    (h : w.comap f = v) (x : K) :
    completedMap f v w h (algebraMap K v.Completion x) =
      algebraMap L w.Completion (f x) := by
  subst v
  exact infiniteCompletionMap_coe f w x

private theorem continuous_completedMap (f : K →+* L) (v : InfinitePlace K)
    (w : InfinitePlace L) (h : w.comap f = v) : Continuous (completedMap f v w h) := by
  subst v
  exact continuous_infiniteCompletionMap f w

private theorem eq_onCompletion {v : InfinitePlace K} {T : Type*}
    [TopologicalSpace T] [T2Space T] {f g : v.Completion → T}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K v.Completion x) = g (algebraMap K v.Completion x)) :
    f = g :=
  (denseRange_coe v).equalizer hf hg (funext fun x => h (WithAbs.equiv v.1 x))

private theorem completedMap_comp {f : K →+* L} {g : L →+* M} {h : K →+* M}
    (hh : g.comp f = h) (v : InfinitePlace K) (w : InfinitePlace L) (z : InfinitePlace M)
    (hv : w.comap f = v) (hw : z.comap g = w) (hz : z.comap h = v) :
    (completedMap g w z hw).comp (completedMap f v w hv) = completedMap h v z hz := by
  apply DFunLike.ext'
  refine eq_onCompletion (f := completedMap g w z hw ∘ completedMap f v w hv)
    (g := completedMap h v z hz) ((continuous_completedMap g w z hw).comp
    (continuous_completedMap f v w hv)) (continuous_completedMap h v z hz) fun x => ?_
  simp only [Function.comp_apply, completedMap_coe]
  exact congrArg (algebraMap M z.Completion) (RingHom.congr_fun hh x)

private theorem completedMap_id (v : InfinitePlace K) (h : v.comap (RingHom.id K) = v)
    (x : v.Completion) : completedMap (RingHom.id K) v v h x = x := by
  apply congrFun (eq_onCompletion (continuous_completedMap _ _ _ _) continuous_id ?_)
  intro y
  rw [completedMap_coe, RingHom.id_apply, id_eq]

private theorem completedMap_algebra [Algebra K L] (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    completedMap (algebraMap K L) v w (InfinitePlace.LiesOver.comap_eq w v) =
      LiesOver.completionMap (v := v) (w := w) := by
  apply DFunLike.ext'
  refine eq_onCompletion (continuous_completedMap _ _ _ _) (LiesOver.continuous_completionMap v w)
    fun x => ?_
  rw [completedMap_coe]
  exact IsScalarTower.algebraMap_apply K v.Completion w.Completion x

private theorem completionEmbedding_map (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L)
    (h : w.comap f = v) (c : v.Completion →+* ℂ) (hc : Continuous c)
    (he : ∀ x : K, c (algebraMap K v.Completion x) = w.embedding (f x)) (x : v.Completion) :
    extensionEmbedding w (completedMap f v w h x) = c x := by
  refine congrFun (eq_onCompletion ((isometry_extensionEmbedding w).continuous.comp
    (continuous_completedMap f v w h)) hc ?_) x
  intro y
  simp only [Function.comp_apply, completedMap_coe]
  rw [he y]
  exact extensionEmbedding_coe w (WithAbs.toAbs w.1 (f y))

private theorem embedding_over (f : K →+* L) (v : InfinitePlace K) (w : InfinitePlace L)
    (h : w.comap f = v) :
    v.embedding = w.embedding.comp f ∨
      ComplexEmbedding.conjugate v.embedding = w.embedding.comp f := by
  apply InfinitePlace.mk_eq_iff.mp
  rw [InfinitePlace.mk_embedding, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, h]

private theorem completionEmbedding_of_eq (f : K →+* L) (v : InfinitePlace K)
    (w : InfinitePlace L) (h : w.comap f = v) (e : v.embedding = w.embedding.comp f)
    (x : v.Completion) :
    extensionEmbedding w (completedMap f v w h x) = extensionEmbedding v x :=
  completionEmbedding_map f v w h (extensionEmbedding v)
    (isometry_extensionEmbedding v).continuous
    (fun z => (extensionEmbedding_coe v (WithAbs.toAbs v.1 z)).trans (RingHom.congr_fun e z)) x

private theorem completionEmbedding_of_conjugate_eq (f : K →+* L) (v : InfinitePlace K)
    (w : InfinitePlace L) (h : w.comap f = v)
    (e : ComplexEmbedding.conjugate v.embedding = w.embedding.comp f) (x : v.Completion) :
    extensionEmbedding w (completedMap f v w h x) = star (extensionEmbedding v x) := by
  refine completionEmbedding_map f v w h (ComplexEmbedding.conjugate (extensionEmbedding v))
    (continuous_star.comp (isometry_extensionEmbedding v).continuous) (fun z => ?_) x
  change star (extensionEmbedding v (algebraMap K v.Completion z)) = _
  exact (congrArg star (extensionEmbedding_coe v (WithAbs.toAbs v.1 z))).trans
    (RingHom.congr_fun e z)

private theorem completedMap_surjective [IsTotallyComplex K] (f : K →+* L)
    (v : InfinitePlace K) (w : InfinitePlace L) (h : w.comap f = v) :
    Function.Surjective (completedMap f v w h) := by
  have hg := surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex v)
  intro y
  rcases embedding_over f v w h with e | e
  · obtain ⟨x, hx⟩ := hg (extensionEmbedding w y)
    exact ⟨x, (extensionEmbedding w).injective ((completionEmbedding_of_eq f v w h e x).trans hx)⟩
  · obtain ⟨x, hx⟩ := hg (star (extensionEmbedding w y))
    refine ⟨x, (extensionEmbedding w).injective ((completionEmbedding_of_conjugate_eq f v w h e x).trans ?_)⟩
    rw [hx, star_star]

private theorem liesOver_of_comap_eq [Algebra K L] {v : InfinitePlace K}
    {w : InfinitePlace L} (h : w.comap (algebraMap K L) = v) : w.LiesOver v :=
  ⟨by ext x; exact InfinitePlace.comp_of_comap_eq h x⟩

end Infinite

section Character

universe u

variable {T : Type*} {A C : Type u} [Field T] [NumberField T] [Field A] [NumberField A]
    [Field C] [NumberField C] [Algebra A C] [IsTotallyComplex A]

private theorem normComp_comap_component (e : T ≃+* A) (χ : HeckeCharacter T)
    (w : InfinitePlace C) (v : InfinitePlace T)
    (h : w.comap ((algebraMap A C).comp e.toRingHom) = v) (x : v.Completionˣ) :
    (HeckeCharacter.normComp (L := C) (HeckeCharacter.comap e.symm χ)).infiniteComponent w
      (Units.map (completedMap ((algebraMap A C).comp e.toRingHom) v w h).toMonoidHom x) =
      χ.infiniteComponent v x := by
  let p := infinitePlaceEquiv e.symm v
  have hp : w.comap (algebraMap A C) = p := by
    ext a
    change w (algebraMap A C a) = v (e.symm a)
    rw [← h, InfinitePlace.comap_apply, RingHom.comp_apply]
    exact congrArg (fun z : A => w (algebraMap A C z)) (e.apply_symm_apply a).symm
  let : w.LiesOver p := liesOver_of_comap_eq hp
  have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id T := by
    ext t
    exact e.symm_apply_apply t
  have hv : p.comap e.toRingHom = v := by
    change v.comap (e.symm.toRingHom.comp e.toRingHom) = v
    rw [he, InfinitePlace.comap_id]
  let y := Units.map (completedMap e.toRingHom v p hv).toMonoidHom x
  let q : InfinitePlacesAbove C p := ⟨w, inferInstance⟩
  have hy :
      Units.map (LiesOver.completionMap (v := p) (w := w)).toMonoidHom y =
        Units.map (completedMap ((algebraMap A C).comp e.toRingHom) v w h).toMonoidHom x := by
    apply Units.ext
    rw [← completedMap_algebra p w]
    exact RingHom.congr_fun (completedMap_comp rfl v p w _ hp h) x.val
  rw [← hy]
  change (HeckeCharacter.comap e.symm χ) (ideleClassNorm (K := A) (L := C)
    (NumberField.IdeleClassGroup.ofCompletion (NumberField.RingOfIntegers C) C q.1
      (Units.map (LiesOver.completionMap (v := p) (w := w)).toMonoidHom y))) = _
  rw [ideleClassNorm_ofCompletion p q]
  have hn : InfiniteExtension.localUnitNorm p w
      (Units.map (LiesOver.completionMap (v := p) (w := w)).toMonoidHom y) = y := by
    apply Units.ext
    have hu : w.IsUnramified A := InfinitePlace.isUnramified_iff.mpr
      (Or.inr (hp.symm ▸ IsTotallyComplex.isComplex p))
    change InfiniteExtension.localNorm p w (LiesOver.completionMap p w y.val) = y.val
    rw [InfiniteExtension.localNorm_algebraMap, hu.finrank_eq_one p, pow_one]
  change (HeckeCharacter.comap e.symm χ).infiniteComponent p
    (InfiniteExtension.localUnitNorm p w
      (Units.map (LiesOver.completionMap (v := p) (w := w)).toMonoidHom y)) = _
  rw [hn, HeckeCharacter.comap_infiniteComponent e.symm χ v y]
  apply congrArg (χ.infiniteComponent v)
  apply Units.ext
  change completedMap e.symm.toRingHom p v rfl (completedMap e.toRingHom v p _ x.val) = _
  exact (RingHom.congr_fun (completedMap_comp he v p v _ rfl v.comap_id) x.val).trans
    (completedMap_id v v.comap_id x.val)

private theorem isAlgebraicAfterTwist_normComp_comap [IsTotallyComplex T] [IsTotallyComplex C]
    (e : T ≃+* A) (χ : HeckeCharacter T) (b : ℕ) (hχ : IsAlgebraicAfterTwist b χ) :
    IsAlgebraicAfterTwist b (HeckeCharacter.normComp (L := C) (HeckeCharacter.comap e.symm χ)) := by
  classical
  obtain ⟨t, ht⟩ := hχ
  let f := (algebraMap A C).comp e.toRingHom
  let s : InfinityType C := fun σ => t (σ.comp f)
  let ψ := HeckeCharacter.normComp (L := C) (HeckeCharacter.comap e.symm χ)
  have hlocal (w : InfinitePlace C) (y : w.Completionˣ) :
      (ψ.infiniteComponent w y : ℂ) * ((‖extensionEmbedding w y‖ : ℝ) : ℂ) ^ b =
        (extensionEmbedding w y) ^ s w.embedding *
          star (extensionEmbedding w y) ^ s (ComplexEmbedding.conjugate w.embedding) := by
    let v := w.comap f
    obtain ⟨x₀, hx₀⟩ := completedMap_surjective f v w rfl y.val
    have hx₀ne : x₀ ≠ 0 := by
      intro h
      exact y.ne_zero (hx₀.symm.trans (h ▸ map_zero _))
    let x := Units.mk0 x₀ hx₀ne
    have hy : Units.map (completedMap f v w rfl).toMonoidHom x = y := Units.ext hx₀
    rw [← hy]
    change ((HeckeCharacter.normComp (L := C) (HeckeCharacter.comap e.symm χ)).infiniteComponent
      w (Units.map (completedMap f v w rfl).toMonoidHom x) : ℂ) * _ = _
    rw [normComp_comap_component]
    have hx := ht (HarrisDatum.single v x)
    rw [Finset.prod_pow, HarrisDatum.norm_coordinate_single, HarrisDatum.toCharacter_single,
      ← HarrisDatum.infiniteComponent_eq_atInfinity] at hx
    change _ * ((‖extensionEmbedding w (completedMap f v w rfl x.val)‖ : ℝ) : ℂ) ^ b =
      (extensionEmbedding w (completedMap f v w rfl x.val)) ^ s w.embedding *
        star (extensionEmbedding w (completedMap f v w rfl x.val)) ^
          s (ComplexEmbedding.conjugate w.embedding)
    rcases embedding_over f v w rfl with h | h
    · simpa only [s, completionEmbedding_of_eq f v w rfl h, HarrisDatum.conjugate_comp, ← h] using hx
    · have hn : ‖star (extensionEmbedding v x.val)‖ = ‖extensionEmbedding v x.val‖ :=
        Complex.norm_conj _
      rw [completionEmbedding_of_conjugate_eq f v w rfl h, hn, star_star]
      simpa only [s, HarrisDatum.conjugate_comp, ← h,
        ComplexEmbedding.involutive_conjugate T v.embedding,
        mul_comm (extensionEmbedding v x.val ^ t v.embedding)] using hx
  refine ⟨s, fun z => ?_⟩
  let y (w : InfinitePlace C) : w.Completionˣ :=
    Units.map (Pi.evalRingHom (fun w : InfinitePlace C => w.Completion) w).toMonoidHom z
  have hz : ∏ w : InfinitePlace C, HarrisDatum.single w (y w) = z := by
    apply Units.ext
    rw [Units.coe_prod]
    change (∏ w : InfinitePlace C, Pi.mulSingle w (z.val w)) = z.val
    exact Finset.univ_prod_mulSingle z.val
  have hψ : ψ.atInfinity z = ∏ w : InfinitePlace C, ψ.infiniteComponent w (y w) := by
    conv_lhs => rw [← hz, map_prod]
    exact Finset.prod_congr rfl fun w _ => (HarrisDatum.infiniteComponent_eq_atInfinity ψ w (y w)).symm
  rw [hψ, Units.coe_prod, ← Finset.prod_mul_distrib, InfinityType.toCharacter_apply, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro w _
  have hy : (y w).val = z.val w := rfl
  simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_star,
    InfinityType.coordinate_apply, hy] using hlocal w (y w)

/-- If `χ` is algebraic after the twist by `‖·‖^{b/2}`, so is `χ ∘ N_{C/A}`. -/
theorem isAlgebraicAfterTwist_normComp [IsTotallyComplex C] (χ : HeckeCharacter A) (b : ℕ)
    (hχ : IsAlgebraicAfterTwist b χ) :
    IsAlgebraicAfterTwist b (HeckeCharacter.normComp (L := C) χ) := by
  have h := isAlgebraicAfterTwist_normComp_comap (C := C) (RingEquiv.refl A) χ b hχ
  rwa [show (RingEquiv.refl A).symm = RingEquiv.refl A from rfl,
    HeckeCharacter.comap_refl] at h

/-- If `χ` is algebraic, so is `χ ∘ N_{C/A}`. -/
theorem isAlgebraic_normComp [IsTotallyComplex C] {χ : HeckeCharacter A}
    (hχ : IsAlgebraic χ) : IsAlgebraic (HeckeCharacter.normComp (L := C) χ) := by
  rw [← isAlgebraicAfterTwist_zero_iff] at hχ ⊢
  exact isAlgebraicAfterTwist_normComp χ 0 hχ

end Character

end Langlands.Global.Harris
