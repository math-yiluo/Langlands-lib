import Langlands.AlgebraicGeometry.AffineChartPoints
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.GroupScheme.Dynamic.SmoothProof

/-! # Lifting fixed points of a finite group over a Henselian local ring -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting

private theorem exists_average_algHom {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {Θ : Type u} [Group Θ] [Fintype Θ]
    (hn : IsUnit (Fintype.card Θ : R)) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →ₐ[R] B ⧸ I) (g : Θ → A →ₐ[R] B)
    (hg : ∀ t, (Ideal.Quotient.mkₐ R I).comp (g t) = f) :
    ∃ (c : B) (k : A →ₐ[R] B), (Ideal.Quotient.mkₐ R I).comp k = f ∧
      ∀ a, k a = c * ∑ t : Θ, g t a := by
  let n : Bˣ := Units.map (algebraMap R B).toMonoidHom hn.unit
  have hnB : (n : B) = (Fintype.card Θ : B) := by
    change algebraMap R B (hn.unit : R) = _
    rw [hn.unit_spec, map_natCast]
  let c : B := ↑n⁻¹
  have hscale (v : B) : c * (Fintype.card Θ • v) = v := by
    rw [nsmul_eq_mul, ← mul_assoc, ← hnB, n.inv_mul, one_mul]
  let δ (t : Θ) (x : A) := g t x - g 1 x
  have hδ (t : Θ) (x : A) : δ t x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    change (Ideal.Quotient.mkₐ R I) (g t x - g 1 x) = 0
    rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hg, hg, sub_self]
  have hmul {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have h : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
    rw [hI] at h
    exact h
  have hδmul (t : Θ) (x y : A) : δ t (x * y) = g 1 x * δ t y + δ t x * g 1 y := by
    have h := hmul (hδ t x) (hδ t y)
    dsimp [δ] at h ⊢
    simp only [map_mul]
    linear_combination h
  let d (x : A) := c * ∑ t : Θ, δ t x
  have hd (x : A) : d x ∈ I := I.mul_mem_left _ (I.sum_mem fun t _ => hδ t x)
  let k : A →ₐ[R] B :=
    { toFun := fun x => g 1 x + d x
      map_one' := by simp [d, δ]
      map_zero' := by simp [d, δ]
      map_add' := by
        intro x y
        have hδadd (t : Θ) : δ t (x + y) = δ t x + δ t y := by
          simp only [δ, map_add]
          ring
        simp only [d, hδadd, Finset.sum_add_distrib, mul_add, map_add]
        ring
      map_mul' := by
        intro x y
        have h := hmul (hd x) (hd y)
        simp only [map_mul, add_mul, mul_add, h, add_zero]
        have hdmul : d (x * y) = g 1 x * d y + d x * g 1 y := by
          simp only [d, hδmul, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, mul_assoc, mul_add]
          ring
        rw [hdmul]
        ring
      commutes' := by
        intro r
        simp [d, δ] }
  refine ⟨c, k, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    change (Ideal.Quotient.mkₐ R I) (g 1 x + d x) = f x
    rw [map_add, ← AlgHom.comp_apply, hg, Ideal.Quotient.mkₐ_eq_mk R,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hd x), add_zero]
  · intro x
    change g 1 x + c * ∑ t : Θ, (g t x - g 1 x) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, mul_sub, hscale]
    ring

private abbrev affineSpec {R : CommRingCat.{u}} (A : CommAlgCat.{u} R) :=
  (algSpec R).obj (op A)

private def specHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    affineSpec (CommAlgCat.of (CommRingCat.of R) B) ⟶
      affineSpec (CommAlgCat.of (CommRingCat.of R) A) :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op

private theorem specHom_comp {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    specHom (g.comp f) = specHom g ≫ specHom f := by
  change (algSpec (CommRingCat.of R)).map ((CommAlgCat.ofHom f) ≫ (CommAlgCat.ofHom g)).op =
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op ≫
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op
  rw [op_comp, Functor.map_comp]

private theorem specHom_injective {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Function.Injective (specHom (R := R) (A := A) (B := B)) := by
  intro f g h
  exact congrArg (fun q => q.unop.hom) (algSpec.fullyFaithful.map_injective h)

private theorem specHom_surjective {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Function.Surjective (specHom (R := R) (A := A) (B := B)) := by
  intro f
  exact ⟨(algSpec.fullyFaithful.preimage f).unop.hom, algSpec.fullyFaithful.map_preimage f⟩

private theorem exists_chart {R : CommRingCat.{u}} {X : Over (Spec R)} {U : X.left.Opens}
    (hU : IsAffineOpen U) : ∃ (A : CommAlgCat.{u} R) (i : affineSpec A ⟶ X),
      IsOpenImmersion i.left ∧ Set.range i.left = (U : Set X.left) := by
  let W : Over (Spec R) := Over.mk (U.ι ≫ X.hom)
  let j : W ⟶ X := Over.homMk U.ι rfl
  obtain ⟨A, ⟨e⟩⟩ := (essImage_algSpec (G := W)).2 (show IsAffine W.left from hU)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨A.unop, e.hom ≫ j, ?_, ?_⟩
  · change IsOpenImmersion (e.hom.left ≫ U.ι)
    infer_instance
  · change Set.range (e.hom.left ≫ U.ι) = _
    rw [← Scheme.Opens.range_ι]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.hom.left z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e.inv.left z, by
        have h := congrArg (fun f => f z)
          ((Over.forget _).mapIso e).inv_hom_id
        change (e.inv.left ≫ e.hom.left) z = z at h
        rw [Scheme.Hom.comp_apply] at h
        exact congrArg U.ι h⟩

private theorem exists_chart_factor {R : CommRingCat.{u}} {X Y Z : Over (Spec R)}
    (i : Y ⟶ X) [IsOpenImmersion i.left] (x : Z ⟶ X)
    (hx : Set.range x.left ⊆ Set.range i.left) :
    ∃ y : Z ⟶ Y, y ≫ i = x := by
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hx) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]

private def fixedIdeal {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra R D] {Θ : Type u} [One Θ] (β : Θ → D →ₐ[R] A) : Ideal A :=
  Ideal.span (Set.range fun td : Θ × D => β td.1 td.2 - β 1 td.2)

section Chart

variable {R : CommRingCat.{u}} {Θ : Type u} [Group Θ]
  {X : Over (Spec R)} (θ : Θ →* Aut X) {A D : CommAlgCat.{u} R}
  (i : affineSpec A ⟶ X) (j : affineSpec D ⟶ X)
  (β : Θ → D →ₐ[R] A) (hβ : ∀ t, specHom (β t) ≫ j = i ≫ (θ t).asIso.hom)

include hβ

private theorem compose_translate {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (t : Θ) :
    specHom (f.comp (β t)) ≫ j = (specHom f ≫ i) ≫ (θ t).asIso.hom := by
  rw [specHom_comp, Category.assoc, hβ, ← Category.assoc]

private theorem fixed_iff_ideal_le_ker [Mono j] {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) :
    (∀ t, (specHom f ≫ i) ≫ (θ t).asIso.hom = specHom f ≫ i) ↔
      fixedIdeal β ≤ RingHom.ker f.toRingHom := by
  have h₁ : (θ 1).asIso.hom = 𝟙 X := by rw [map_one]; rfl
  have he (t : Θ) :
      (specHom f ≫ i) ≫ (θ t).asIso.hom = specHom f ≫ i ↔
        f.comp (β t) = f.comp (β 1) := by
    rw [← specHom_injective.eq_iff, ← cancel_mono j,
      compose_translate θ i j β hβ f t, compose_translate θ i j β hβ f 1,
      h₁, Category.comp_id]
  rw [fixedIdeal, Ideal.span_le]
  constructor
  · intro hf
    rintro _ ⟨⟨t, d⟩, rfl⟩
    change f (β t d - β 1 d) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun ((he t).1 (hf t)) d
  · intro hf t
    apply (he t).2
    apply AlgHom.ext
    intro d
    have h : f (β t d - β 1 d) = 0 := hf ⟨(t, d), rfl⟩
    rwa [map_sub, sub_eq_zero] at h

/-- Formally smooth local equations for the fixed points in one affine chart. -/
private theorem formallySmooth_fixedQuotient [Fintype Θ] (hn : IsUnit (Fintype.card Θ : R))
    [IsOpenImmersion i.left] [Mono j] [Algebra.FormallySmooth R A] :
    Algebra.FormallySmooth R (A ⧸ fixedIdeal β) := by
  let J := fixedIdeal β
  let q := Ideal.Quotient.mkₐ R J
  let : Mono i := Over.mono_of_mono_left _
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  let qI := Ideal.Quotient.mkₐ R I
  let fA : A →ₐ[R] B ⧸ I := f.comp q
  have hfJ : J ≤ RingHom.ker fA.toRingHom := by
    intro a ha
    change f (q a) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hf := (fixed_iff_ideal_le_ker θ i j β hβ fA).2 hfJ
  obtain ⟨g₀, hg₀⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ fA
  have hqI : Function.Surjective (specHom qI).left := by
    change Function.Surjective (Spec.map (CommRingCat.ofHom (qI : B →+* B ⧸ I)))
    apply specMap_surjective _ Ideal.Quotient.mk_surjective
    intro b hb
    have hbI : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
    have hb₂ : b * b ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hbI hbI
    refine ⟨2, ?_⟩
    rw [pow_two]
    rw [hI] at hb₂
    exact hb₂
  let x (t : Θ) := (specHom g₀ ≫ i) ≫ (θ t).asIso.hom
  have hx (t : Θ) : specHom qI ≫ x t = specHom fA ≫ i := by
    change qI.comp g₀ = fA at hg₀
    simp only [x, ← Category.assoc, ← specHom_comp, hg₀, hf]
  have hex (t : Θ) : ∃ g : A →ₐ[R] B, specHom g ≫ i = x t := by
    have hr : Set.range (x t).left ⊆ Set.range i.left := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := hqI z
      refine ⟨(specHom fA).left w, ?_⟩
      have h := congrArg (fun a => a.left w) (hx t)
      simp only [Over.comp_left, Scheme.Hom.comp_apply, hw] at h
      exact h.symm
    obtain ⟨y, hy⟩ := exists_chart_factor i (x t) hr
    obtain ⟨g, rfl⟩ := specHom_surjective y
    exact ⟨g, hy⟩
  choose g hg using hex
  have hgI (t : Θ) : qI.comp (g t) = fA := by
    apply specHom_injective
    rw [← cancel_mono i, specHom_comp, Category.assoc, hg, hx]
  obtain ⟨c, k, hk, havg⟩ := exists_average_algHom hn I hI fA g hgI
  have hperm (s t : Θ) : (g t).comp (β s) = (g (s * t)).comp (β 1) := by
    apply specHom_injective
    apply (cancel_mono j).mp
    simp only [compose_translate θ i j β hβ, hg, x, map_mul, Aut.mul_asIso, Iso.trans_hom,
      map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id, Category.assoc]
  have hkJ : J ≤ RingHom.ker k.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨s, a⟩, rfl⟩
    change k (β s a - β 1 a) = 0
    rw [map_sub, sub_eq_zero, havg, havg]
    congr 1
    calc
      (∑ t : Θ, g t (β s a)) = ∑ t : Θ, g (s * t) (β 1 a) :=
        Finset.sum_congr rfl fun t _ => AlgHom.congr_fun (hperm s t) a
      _ = _ := Equiv.sum_comp (Equiv.mulLeft s) (fun t => g t (β 1 a))
  let l := Ideal.Quotient.liftₐ J k (fun _ ha => hkJ ha)
  have hl : l.comp q = k := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨l, ?_⟩
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  change qI ((l.comp q) a) = fA a
  rw [hl]
  exact AlgHom.congr_fun hk a

end Chart

/-- Over a Noetherian Henselian local ring, a finite group of invertible order
acting on a smooth scheme has a fixed section through every fixed residue point. -/
def FixedSectionLiftingStatement : Prop :=
  ∀ {R k Θ : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    [Field k] [Algebra R k] [Group Θ] [Fintype Θ],
    Function.Surjective (algebraMap R k) → IsUnit (Fintype.card Θ : R) →
    ∀ (X : Over (Spec (CommRingCat.of R))) [Smooth X.hom] (θ : Θ →* Aut X)
      (b : Over.mk (Spec.algebraMap R k) ⟶ X),
      (∀ t, b ≫ (θ t).asIso.hom = b) →
      ∃ s : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ X,
        (Over.homMk (Spec.algebraMap R k) (by simp)) ≫ s = b ∧
          ∀ t, s ≫ (θ t).asIso.hom = s

theorem exists_fixed_section : FixedSectionLiftingStatement.{u} := by
  intro R k Θ _ _ _ _ _ _ _ hk hn X _ θ b hb
  let R₀ := CommRingCat.of R
  let b₀ : affineSpec (CommAlgCat.of R₀ k) ⟶ X := b
  have hb₀ (t : Θ) : b₀ ≫ (θ t).asIso.hom = b₀ := hb t
  let z := IsLocalRing.closedPoint k
  let x := b₀.left z
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let W : X.left.Opens := ⨅ t : Θ, (θ t).asIso.hom.left ⁻¹ᵁ V
  have hxW : x ∈ W := by
    change x ∈ (↑(⨅ t : Θ, (θ t).asIso.hom.left ⁻¹ᵁ V) : Set X.left)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    intro t
    change (θ t).asIso.hom.left x ∈ V
    have ht := congrArg (fun f => f.left z) (hb₀ t)
    change (θ t).asIso.hom.left x = x at ht
    rwa [ht]
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
  obtain ⟨A, i, hi, hiRange⟩ := exists_chart hU
  obtain ⟨D, j, hj, hjRange⟩ := exists_chart hV
  let : IsOpenImmersion i.left := hi
  let : IsOpenImmersion j.left := hj
  let : Mono j := Over.mono_of_mono_left _
  have hβ (t : Θ) : ∃ f : D →ₐ[R] A, specHom f ≫ j = i ≫ (θ t).asIso.hom := by
    have hr : Set.range (i ≫ (θ t).asIso.hom).left ⊆ Set.range j.left := by
      rw [hjRange]
      rintro _ ⟨a, rfl⟩
      have hU' : U ≤ (θ t).asIso.hom.left ⁻¹ᵁ V := calc
        U ≤ W := hUW
        _ ≤ _ := iInf_le (fun t : Θ => (θ t).asIso.hom.left ⁻¹ᵁ V) t
      rw [Over.comp_left, Scheme.Hom.comp_apply]
      apply hU'
      change i.left a ∈ (U : Set X.left)
      rw [← hiRange]
      exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := exists_chart_factor j _ hr
    obtain ⟨f, rfl⟩ := specHom_surjective y
    exact ⟨f, hy⟩
  choose β hβ using hβ
  have hA : Algebra.Smooth R A :=
    (Langlands.GroupScheme.DynamicSmooth.smooth_algSpec_iff A).1 (by
      rw [← Over.w i]
      infer_instance)
  let : Algebra.Smooth R A := hA
  let J := fixedIdeal β
  let q := Ideal.Quotient.mkₐ R J
  let : Algebra.Smooth R (A ⧸ J) :=
    Langlands.GroupScheme.DynamicSmooth.smooth_quotient (R := R₀) (B := A)
      (formallySmooth_fixedQuotient θ i j β hβ hn)
  have hbRange : Set.range b₀.left ⊆ Set.range i.left := by
    rw [hiRange]
    rintro _ ⟨w, rfl⟩
    have hw : w = z := @Subsingleton.elim (PrimeSpectrum k) inferInstance w z
    rw [hw]
    exact hxU
  obtain ⟨bU, hbU⟩ := exists_chart_factor i b₀ hbRange
  obtain ⟨f, rfl⟩ := specHom_surjective bU
  have hfJ : J ≤ RingHom.ker f.toRingHom :=
    (fixed_iff_ideal_le_ker θ i j β hβ f).1 (by simpa only [hbU] using hb₀)
  let fJ := Ideal.Quotient.liftₐ J f (fun _ ha => hfJ ha)
  have hfJq : fJ.comp q = f := Ideal.Quotient.liftₐ_comp _ _ _
  obtain ⟨σ, hσ⟩ := CommutativeAlgebra.HenselianSections.exists_lift_of_smooth hk fJ
  let g := σ.comp q
  have hg : (Algebra.ofId R k).comp g = f := by
    change (Algebra.ofId R k).comp (σ.comp q) = f
    rw [← AlgHom.comp_assoc, hσ, hfJq]
  let e : Over.mk (𝟙 (Spec R₀)) ⟶ affineSpec (CommAlgCat.of R₀ R) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ Spec.algebraMap R R = 𝟙 _
      rw [Category.id_comp, Spec.algebraMap, Algebra.algebraMap_self,
        CommRingCat.ofHom_id, Spec.map_id])
  let c : affineSpec (CommAlgCat.of R₀ k) ⟶ Over.mk (𝟙 (Spec R₀)) :=
    Over.homMk (Spec.algebraMap R k) (by
      change Spec.algebraMap R k ≫ 𝟙 (Spec R₀) = Spec.algebraMap R k
      exact Category.comp_id _)
  have hc : c ≫ e = specHom (Algebra.ofId R k) := by
    apply Over.OverMorphism.ext
    change Spec.algebraMap R k ≫ 𝟙 _ = Spec.algebraMap R k
    exact Category.comp_id _
  refine ⟨e ≫ specHom g ≫ i, ?_, ?_⟩
  · change c ≫ (e ≫ specHom g ≫ i) = b₀
    rw [← Category.assoc, hc, ← Category.assoc, ← specHom_comp, hg]
    exact hbU
  · have hgJ : J ≤ RingHom.ker g.toRingHom := by
      intro a ha
      change σ (q a) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    intro t
    rw [Category.assoc, (fixed_iff_ideal_le_ker θ i j β hβ g).2 hgJ t]

end Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting
