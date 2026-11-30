import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetPlaces

/-! # Products of local induced sections over the archimedean places

A family of local smooth `K`-finite induced sections at the real and complex places, with slices
in the spans of products of local Whittaker functions, gives by multiplication a global section
in the sense of `IsInducedSection`, provided the products of the local Whittaker functions lie in
the two global inducing spaces. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Manifold ContDiff Matrix.Norms.Operator CategoryTheory.MonObj Pointwise

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField Automorphic RankinSelbergGlobal InfinitePlaceFamily AdelicBlockParabolic

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem one_mem_one_submodule : (1 : A) ∈ (1 : Submodule ℂ A) :=
  Submodule.mem_one.mpr ⟨1, map_one _⟩

theorem prod_mem_prod_submodule {I : Type*} (s : Finset I) (p : I → Submodule ℂ A) (x : I → A)
    (h : ∀ i ∈ s, x i ∈ p i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_one_submodule
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A finite product of elements of spans lies in the span of the products of generators. -/
theorem prod_mem_span_prod {I : Type*} (s : Finset I) (G : I → Set A) (x : I → A)
    (h : ∀ i ∈ s, x i ∈ Submodule.span ℂ (G i)) :
    ∏ i ∈ s, x i ∈ Submodule.span ℂ (∏ i ∈ s, G i) := by
  rw [← Submodule.prod_span]
  exact prod_mem_prod_submodule s _ x h

theorem fg_finset_prod {I : Type*} (s : Finset I) (p : I → Submodule ℂ A)
    (h : ∀ i ∈ s, (p i).FG) : (∏ i ∈ s, p i).FG := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by simp [Submodule.one_eq_span]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Algebra

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_complex_mul {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) :=
  ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff).comp (hf.prodMk_space hg)

theorem contMDiff_complex_prod {J : Type*} (s : Finset J) {f : J → M → ℂ}
    (hf : ∀ j ∈ s, ContMDiff I 𝓘(ℝ, ℂ) ∞ (f j)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact contMDiff_complex_mul (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Smooth

section Section

open scoped Classical

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

theorem placeProduct_coordinates (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ) (x : ArchimedeanGL F (r + t + 2)) :
    placeProduct (r + t + 2) fR fC ((archimedeanGLCoordinates F (r + t + 2)).symm x) =
      (∏ v : RP, fR v (ArchimedeanGL.realPlaceGLProjection v x)) *
        ∏ w : CP, fC w (ArchimedeanGL.complexPlaceGLProjection w x) := by
  unfold placeProduct realComponent complexComponent
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- A product of smooth local functions is smooth on the archimedean group. -/
theorem placeProduct_mem_smoothFunctions (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ)
    (hR : ∀ v, ContMDiff (Archimedean.matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (fR v))
    (hC : ∀ w, ContMDiff (Archimedean.matrixModel ℂ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (fC w)) :
    placeProduct (r + t + 2) fR fC ∈ ArchimedeanGL.smoothFunctions F (r + t + 2) := by
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F (r + t + 2)) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL F (r + t + 2) =>
      placeProduct (r + t + 2) fR fC ((archimedeanGLCoordinates F (r + t + 2)).symm x))
  simp_rw [placeProduct_coordinates]
  exact contMDiff_complex_mul
    (contMDiff_complex_prod _ fun v _ => (hR v).comp (ArchimedeanGL.contMDiff_realPlaceGLProjection v))
    (contMDiff_complex_prod _ fun w _ =>
      (hC w).comp (ArchimedeanGL.contMDiff_complexPlaceGLProjection w))

/-- Left invariance under the archimedean unipotent radical. -/
theorem placeProduct_unipotent_mul (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ)
    (hR : ∀ v, ∀ u ∈ (blockShape r t).unipotentSubgroup ℝ, ∀ g, fR v (u * g) = fR v g)
    (hC : ∀ w, ∀ u ∈ (blockShape r t).unipotentSubgroup ℂ, ∀ g, fC w (u * g) = fC w g)
    {u : InfiniteAdelicGL F (r + t + 2)}
    (hu : u ∈ (blockShape r t).unipotentSubgroup (InfiniteAdeleRing F))
    (g : InfiniteAdelicGL F (r + t + 2)) :
    placeProduct (r + t + 2) fR fC (u * g) = placeProduct (r + t + 2) fR fC g := by
  unfold placeProduct
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [realComponent_mul]
    refine hR v _ ?_ _
    rw [realComponent_eq_map]
    exact map_mem_unipotentSubgroup _ _ hu
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [complexComponent_mul]
    refine hC w _ ?_ _
    rw [complexComponent_eq_map]
    exact map_mem_unipotentSubgroup _ _ hu

/-- The normalized slice of a product is the product of the local normalized slices. -/
theorem infiniteNormalizedSlice_placeProduct (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ) (k : InfiniteAdelicGL F (r + t + 2))
    (m : InfiniteLevi F (blockShape r t)) :
    infiniteNormalizedSlice (placeProduct (r + t + 2) fR fC) k m =
      (∏ v : RP, LocalJacquet.normalizedSlice ℝ r t (fR v) (realComponent (r + t + 2) v k)
          (realLevi r t v m)) *
        ∏ w : CP, LocalJacquet.normalizedSlice ℂ r t (fC w) (complexComponent (r + t + 2) w k)
          (complexLevi r t w m) := by
  unfold infiniteNormalizedSlice placeProduct LocalJacquet.normalizedSlice
  rw [leviHalfCharacter_leviPair_one]
  simp only [realComponent_mul, realComponent_leviEmbedding, complexComponent_mul,
    complexComponent_leviEmbedding, Finset.prod_mul_distrib]
  push_cast
  rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  ring

/-- If products of local Whittaker functions lie in the global inducing spaces, a product of
local slices in the local Levi product spans lies in the global Levi Whittaker space. -/
theorem slice_mem_leviWhittakerSpace
    (W : Submodule ℂ (ArchimedeanGL.SmoothFunctions F (r + 1)))
    (W' : Submodule ℂ (ArchimedeanGL.SmoothFunctions F (t + 1)))
    (W1R : RP → Submodule ℂ (Langlands.GeneralLinear (r + 1) ℝ → ℂ))
    (W2R : RP → Submodule ℂ (Langlands.GeneralLinear (t + 1) ℝ → ℂ))
    (W1C : CP → Submodule ℂ (Langlands.GeneralLinear (r + 1) ℂ → ℂ))
    (W2C : CP → Submodule ℂ (Langlands.GeneralLinear (t + 1) ℂ → ℂ))
    (hW : ∀ (a : ∀ v, W1R v) (b : ∀ w, W1C w), ∃ f ∈ W, ∀ g,
      f.val g = placeProduct (r + 1) (fun v => (a v).val) (fun w => (b w).val) g)
    (hW' : ∀ (a : ∀ v, W2R v) (b : ∀ w, W2C w), ∃ f ∈ W', ∀ g,
      f.val g = placeProduct (t + 1) (fun v => (a v).val) (fun w => (b w).val) g)
    (slR : RP → (blockShape r t).Levi ℝ → ℂ)
    (hslR : ∀ v, slR v ∈ LocalJacquet.leviProductSpan ℝ r t (W1R v) (W2R v))
    (slC : CP → (blockShape r t).Levi ℂ → ℂ)
    (hslC : ∀ w, slC w ∈ LocalJacquet.leviProductSpan ℂ r t (W1C w) (W2C w)) :
    (fun m => (∏ v : RP, slR v (realLevi r t v m)) * ∏ w : CP, slC w (complexLevi r t w m)) ∈
      leviWhittakerSpace W W' := by
  let A := InfiniteLevi F (blockShape r t) → ℂ
  let genR (v : RP) : Set A := {φ | ∃ p : W1R v × W2R v,
    φ = fun m => p.1.val (realLevi r t v m (0 : Fin 2)) * p.2.val (realLevi r t v m (1 : Fin 2))}
  let genC (w : CP) : Set A := {φ | ∃ p : W1C w × W2C w,
    φ = fun m => p.1.val (complexLevi r t w m (0 : Fin 2)) *
      p.2.val (complexLevi r t w m (1 : Fin 2))}
  let G : RP ⊕ CP → Set A := Sum.elim genR genC
  let x : RP ⊕ CP → A := Sum.elim (fun v m => slR v (realLevi r t v m))
    (fun w m => slC w (complexLevi r t w m))
  have hxR (v : RP) : x (.inl v) ∈ Submodule.span ℂ (G (.inl v)) := by
    have h := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ (realLevi r t v)) (hslR v)
    rw [LocalJacquet.leviProductSpan, Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro φ ⟨ψ, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩
  have hxC (w : CP) : x (.inr w) ∈ Submodule.span ℂ (G (.inr w)) := by
    have h := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ (complexLevi r t w)) (hslC w)
    rw [LocalJacquet.leviProductSpan, Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro φ ⟨ψ, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩
  have hx : ∀ j ∈ (Finset.univ : Finset (RP ⊕ CP)), x j ∈ Submodule.span ℂ (G j) := by
    rintro (v | w) _
    · exact hxR v
    · exact hxC w
  have hprod := prod_mem_span_prod Finset.univ G x hx
  have heq : (fun m => (∏ v : RP, slR v (realLevi r t v m)) *
      ∏ w : CP, slC w (complexLevi r t w m)) = ∏ j, x j := by
    funext m
    rw [Finset.prod_apply, Fintype.prod_sum_type]
    rfl
  rw [heq]
  refine Submodule.span_le.mpr ?_ hprod
  intro φ hφ
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).mp hφ
  have hgR : ∀ v : RP, ∃ p : W1R v × W2R v, g (.inl v) =
      fun m => p.1.val (realLevi r t v m (0 : Fin 2)) * p.2.val (realLevi r t v m (1 : Fin 2)) :=
    fun v => by
      have h := hg (Finset.mem_univ (Sum.inl v))
      exact h
  have hgC : ∀ w : CP, ∃ p : W1C w × W2C w, g (.inr w) =
      fun m => p.1.val (complexLevi r t w m (0 : Fin 2)) *
        p.2.val (complexLevi r t w m (1 : Fin 2)) :=
    fun w => by
      have h := hg (Finset.mem_univ (Sum.inr w))
      exact h
  choose pR hpR using hgR
  choose pC hpC using hgC
  obtain ⟨f1, hf1, hf1v⟩ := hW (fun v => (pR v).1) (fun w => (pC w).1)
  obtain ⟨f2, hf2, hf2v⟩ := hW' (fun v => (pR v).2) (fun w => (pC w).2)
  refine Submodule.subset_span ⟨(⟨f1, hf1⟩, ⟨f2, hf2⟩), ?_⟩
  funext m
  simp only []
  rw [hf1v, hf2v, Finset.prod_apply, Fintype.prod_sum_type]
  simp only [hpR, hpC]
  unfold placeProduct
  have e0 : ∀ v : RP, realLevi r t v m (0 : Fin 2) = realComponent (r + 1) v (m (0 : Fin 2)) :=
    fun v => (realComponent_eq_map _ _ _).symm
  have e1 : ∀ v : RP, realLevi r t v m (1 : Fin 2) = realComponent (t + 1) v (m (1 : Fin 2)) :=
    fun v => (realComponent_eq_map _ _ _).symm
  have f0 : ∀ w : CP, complexLevi r t w m (0 : Fin 2) =
      complexComponent (r + 1) w (m (0 : Fin 2)) :=
    fun w => (complexComponent_eq_map _ _ _).symm
  have f1' : ∀ w : CP, complexLevi r t w m (1 : Fin 2) =
      complexComponent (t + 1) w (m (1 : Fin 2)) :=
    fun w => (complexComponent_eq_map _ _ _).symm
  simp only [e0, e1, f0, f1', Finset.prod_mul_distrib]
  ring

/-- A smooth archimedean function that equals a product of local functions, each of whose right
translates by the local unitary group span a finite-dimensional space, is a compact-finite
vector. -/
theorem placeProduct_isFiniteVector (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ)
    (hfinR : ∀ v, FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : Archimedean.unitaryCompact ℝ (r + t + 2) =>
        fun g : Langlands.GeneralLinear (r + t + 2) ℝ => fR v (g * k.val)))))
    (hfinC : ∀ w, FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : Archimedean.unitaryCompact ℂ (r + t + 2) =>
        fun g : Langlands.GeneralLinear (r + t + 2) ℂ => fC w (g * k.val)))))
    (f : ArchimedeanGL.SmoothFunctions F (r + t + 2))
    (hf : f.val = placeProduct (r + t + 2) fR fC) :
    FiniteVectors.IsFiniteVector (compactRightAction F (r + t + 2)) f := by
  let A := InfiniteAdelicGL F (r + t + 2) → ℂ
  let VR (v : RP) : Submodule ℂ (Langlands.GeneralLinear (r + t + 2) ℝ → ℂ) :=
    Submodule.span ℂ (Set.range (fun k : Archimedean.unitaryCompact ℝ (r + t + 2) =>
      fun g : Langlands.GeneralLinear (r + t + 2) ℝ => fR v (g * k.val)))
  let VC (w : CP) : Submodule ℂ (Langlands.GeneralLinear (r + t + 2) ℂ → ℂ) :=
    Submodule.span ℂ (Set.range (fun k : Archimedean.unitaryCompact ℂ (r + t + 2) =>
      fun g : Langlands.GeneralLinear (r + t + 2) ℂ => fC w (g * k.val)))
  let V'R (v : RP) : Submodule ℂ A :=
    (VR v).map (LinearMap.funLeft ℂ ℂ (realComponent (r + t + 2) v))
  let V'C (w : CP) : Submodule ℂ A :=
    (VC w).map (LinearMap.funLeft ℂ ℂ (complexComponent (r + t + 2) w))
  let Q : Submodule ℂ A := (∏ v, V'R v) * ∏ w, V'C w
  have hQ : Q.FG :=
    (fg_finset_prod _ _ fun v _ =>
      ((Submodule.fg_iff_finiteDimensional _).2 (hfinR v)).map _).mul
    (fg_finset_prod _ _ fun w _ =>
      ((Submodule.fg_iff_finiteDimensional _).2 (hfinC w)).map _)
  let Φ := (ArchimedeanGL.smoothFunctions F (r + t + 2)).subtype
  have hle : FiniteVectors.orbitSpan (compactRightAction F (r + t + 2)) f ≤ Q.comap Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change (fun g => f.val (g * k.val)) ∈ Q
    have hfun : (fun g => f.val (g * k.val)) =
        (∏ v : RP, (fun g => fR v (realComponent (r + t + 2) v g *
          realComponent (r + t + 2) v k.val) : A)) *
        ∏ w : CP, (fun g => fC w (complexComponent (r + t + 2) w g *
          complexComponent (r + t + 2) w k.val) : A) := by
      funext g
      rw [hf]
      simp only [placeProduct, realComponent_mul, complexComponent_mul, Pi.mul_apply,
        Finset.prod_apply]
    rw [hfun]
    refine Submodule.mul_mem_mul (prod_mem_prod_submodule _ _ _ fun v _ => ?_)
      (prod_mem_prod_submodule _ _ _ fun w _ => ?_)
    · exact ⟨fun h => fR v (h * realComponent (r + t + 2) v k.val),
        Submodule.subset_span ⟨⟨_, realComponent_mem_unitaryCompact _ v k.2⟩, rfl⟩, rfl⟩
    · exact ⟨fun h => fC w (h * complexComponent (r + t + 2) w k.val),
        Submodule.subset_span ⟨⟨_, complexComponent_mem_unitaryCompact _ w k.2⟩, rfl⟩, rfl⟩
  have : FiniteDimensional ℂ Q := (Submodule.fg_iff_finiteDimensional _).1 hQ
  have : FiniteDimensional ℂ (Q.comap Φ) := by
    refine FiniteDimensional.of_injective (Φ.restrict (q := Q) fun x hx => hx) ?_
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Q => (z : A)) h
  exact Submodule.finiteDimensional_of_le hle

/-- A family of local induced sections at the real and complex places gives, by
multiplication, an archimedean induced section from the Levi Whittaker space of `W` and `W'`,
provided products of the local inducing functions lie in `W` and `W'`. -/
theorem isInducedSection_placeProduct
    (W : Submodule ℂ (ArchimedeanGL.SmoothFunctions F (r + 1)))
    (W' : Submodule ℂ (ArchimedeanGL.SmoothFunctions F (t + 1)))
    (W1R : RP → Submodule ℂ (Langlands.GeneralLinear (r + 1) ℝ → ℂ))
    (W2R : RP → Submodule ℂ (Langlands.GeneralLinear (t + 1) ℝ → ℂ))
    (W1C : CP → Submodule ℂ (Langlands.GeneralLinear (r + 1) ℂ → ℂ))
    (W2C : CP → Submodule ℂ (Langlands.GeneralLinear (t + 1) ℂ → ℂ))
    (hW : ∀ (a : ∀ v, W1R v) (b : ∀ w, W1C w), ∃ f ∈ W, ∀ g,
      f.val g = placeProduct (r + 1) (fun v => (a v).val) (fun w => (b w).val) g)
    (hW' : ∀ (a : ∀ v, W2R v) (b : ∀ w, W2C w), ∃ f ∈ W', ∀ g,
      f.val g = placeProduct (t + 1) (fun v => (a v).val) (fun w => (b w).val) g)
    (fR : RP → Langlands.GeneralLinear (r + t + 2) ℝ → ℂ)
    (fC : CP → Langlands.GeneralLinear (r + t + 2) ℂ → ℂ)
    (hfR : ∀ v, LocalJacquet.IsInducedSection ℝ r t
      (LocalJacquet.leviProductSpan ℝ r t (W1R v) (W2R v)) (fR v))
    (hfC : ∀ w, LocalJacquet.IsInducedSection ℂ r t
      (LocalJacquet.leviProductSpan ℂ r t (W1C w) (W2C w)) (fC w)) :
    ∃ f : ArchimedeanGL.SmoothFunctions F (r + t + 2),
      f.val = placeProduct (r + t + 2) fR fC ∧ IsInducedSection (leviWhittakerSpace W W') f := by
  let f : ArchimedeanGL.SmoothFunctions F (r + t + 2) :=
    ⟨placeProduct (r + t + 2) fR fC, placeProduct_mem_smoothFunctions fR fC
      (fun v => (hfR v).1) (fun w => (hfC w).1)⟩
  refine ⟨f, rfl, ?_, ?_, ?_⟩
  · intro u g
    exact placeProduct_unipotent_mul fR fC (fun v => (hfR v).2.1) (fun w => (hfC w).2.1)
      ⟨u.val, u.2, rfl⟩ g
  · intro k
    have hslice : infiniteNormalizedSlice f.val k.val = fun m =>
        (∏ v : RP, LocalJacquet.normalizedSlice ℝ r t (fR v)
          (realComponent (r + t + 2) v k.val) (realLevi r t v m)) *
        ∏ w : CP, LocalJacquet.normalizedSlice ℂ r t (fC w)
          (complexComponent (r + t + 2) w k.val) (complexLevi r t w m) :=
      funext fun m => infiniteNormalizedSlice_placeProduct fR fC k.val m
    rw [hslice]
    exact slice_mem_leviWhittakerSpace W W' W1R W2R W1C W2C hW hW' _
      (fun v => (hfR v).2.2.1 _ (realComponent_mem_unitaryCompact _ v k.2)) _
      (fun w => (hfC w).2.2.1 _ (complexComponent_mem_unitaryCompact _ w k.2))
  · exact placeProduct_isFiniteVector fR fC (fun v => (hfR v).2.2.2) (fun w => (hfC w).2.2.2) f rfl

end Section

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
