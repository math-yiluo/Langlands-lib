import Langlands.Ngo.CameralRootOpen
import Langlands.Ngo.CameralRootRegular
import Langlands.GroupScheme.AffinePointComparison
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # An affine presentation of the cameral root conditions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral.RootOpen

section Equations

variable {E : Type u} [CommRing E]

private lemma coprime_iff (x y : E) : IsCoprime x y ↔
    ∀ (L : Type u) [Field L] [IsAlgClosed L] (f : E →+* L), f x = 0 → f y ≠ 0 := by
  constructor
  · intro h L _ _ f hx hy
    have e := h.map f
    rw [hx, hy] at e
    exact not_isCoprime_zero_zero e
  intro h
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  let := Ideal.Quotient.field m
  let j := algebraMap (E ⧸ m) (AlgebraicClosure (E ⧸ m))
  apply h _ (j.comp (Ideal.Quotient.mk m))
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left.trans hle) (Ideal.subset_span (Set.mem_singleton _))), map_zero]
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right.trans hle) (Ideal.subset_span (Set.mem_singleton _))), map_zero]

private lemma coprime_lift {T : Type u} [CommRing T] (I : Ideal T) (hI : I ^ 2 = ⊥)
    (x y : T) (h : IsCoprime (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y)) :
    IsCoprime x y := by
  apply (coprime_iff x y).mpr
  intro L _ _ f
  have hf : I ≤ RingHom.ker f := by
    intro a ha
    have e : a ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow ha _
    rw [hI, Ideal.mem_bot] at e
    exact RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero (n := 2) (by rw [← map_pow, e, map_zero]))
  exact (coprime_iff _ _).mp h L (Ideal.Quotient.lift I f hf)

private lemma good_sign {x a y : E} (h2 : IsUnit (2 : E)) (he : x * y = a - 1) :
    IsCoprime x (a + 1) := by
  have h : IsUnit (a + 1 + x * (-y)) := by
    rw [mul_neg, he, show a + 1 + -(a - 1) = 2 by ring]
    exact h2
  exact IsCoprime.of_add_mul_left_right
    ((isCoprime_zero_left.mpr h).of_isCoprime_of_dvd_left (dvd_zero _))

private lemma solve {x a d : E} (hd : x * d = (a + 1) * (a - 1)) (h : IsCoprime x (a + 1)) :
    ∃ y, x * y = a - 1 ∧ (a + 1) * y = d := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * (a - 1) + v * d, ?_, ?_⟩
  · linear_combination (a - 1) * huv + v * hd
  · linear_combination d * huv - u * hd

private lemma unique {x a y z : E} (hc : IsCoprime x a) (hx : x * y = x * z)
    (ha : a * y = a * z) : y = z := by
  obtain ⟨u, v, h⟩ := hc
  linear_combination u * hx + v * ha - (y - z) * h

open MvPolynomial

/-- Over a root hyperplane the sign is an involution. The two equations
for a single new variable present the complement of the negative sign. -/
private theorem exists_chart {ι : Type} [Finite ι] (x a : ι → E)
    (hd : ∀ i, x i ∣ (a i + 1) * (a i - 1)) (h2 : ∀ _ : ι, IsUnit (2 : E)) :
    ∃ C : CommAlgCat.{u} (CommRingCat.of E), Algebra.Smooth E C ∧
      ∀ (T : Type u) [CommRing T] [Algebra E T], Subsingleton (C →ₐ[E] T) ∧
        (Nonempty (C →ₐ[E] T) ↔ ∀ i, IsCoprime (algebraMap E T (x i))
          (algebraMap E T (a i) + 1)) := by
  choose d hd using hd
  let p (i : ι) : MvPolynomial ι E := C (x i) * X i - (C (a i) - 1)
  let q (i : ι) : MvPolynomial ι E := (C (a i) + 1) * X i - C (d i)
  let J := Ideal.span (Set.range p ∪ Set.range q)
  have hfg : J.FG := Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))
  let U := MvPolynomial ι E ⧸ J
  let π := Ideal.Quotient.mkₐ E J
  have eqs {T : Type u} [CommRing T] [Algebra E T] (f : U →ₐ[E] T) (i : ι) :
      algebraMap E T (x i) * f (π (X i)) = algebraMap E T (a i) - 1 ∧
      (algebraMap E T (a i) + 1) * f (π (X i)) = algebraMap E T (d i) := by
    have vanish (r : MvPolynomial ι E) (hr : r ∈ J) : (f.comp π) r = 0 := by
      change f (Ideal.Quotient.mk J r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    have hp := vanish (p i) (Ideal.subset_span (Or.inl (Set.mem_range_self i)))
    have hq := vanish (q i) (Ideal.subset_span (Or.inr (Set.mem_range_self i)))
    simp only [p, q, map_sub, map_mul, map_add, map_one, algHom_C, sub_eq_zero] at hp hq
    exact ⟨hp, hq⟩
  have good {T : Type u} [CommRing T] [Algebra E T] (f : U →ₐ[E] T) (i : ι) :
      IsCoprime (algebraMap E T (x i)) (algebraMap E T (a i) + 1) := by
    apply good_sign _ (eqs f i).1
    simpa only [map_ofNat] using (h2 i).map (algebraMap E T)
  have sub (T : Type u) [CommRing T] [Algebra E T] : Subsingleton (U →ₐ[E] T) := by
    constructor
    intro f g
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    exact unique (good f i) ((eqs f i).1.trans (eqs g i).1.symm)
      ((eqs f i).2.trans (eqs g i).2.symm)
  have lift {T : Type u} [CommRing T] [Algebra E T]
      (h : ∀ i, IsCoprime (algebraMap E T (x i)) (algebraMap E T (a i) + 1)) :
      Nonempty (U →ₐ[E] T) := by
    have hd' (i : ι) : algebraMap E T (x i) * algebraMap E T (d i) =
        (algebraMap E T (a i) + 1) * (algebraMap E T (a i) - 1) := by
      simpa only [map_mul, map_add, map_sub, map_one] using congrArg (algebraMap E T) (hd i).symm
    choose y hy using fun i => solve (hd' i) (h i)
    refine ⟨Ideal.Quotient.liftₐ J (aeval y) ?_⟩
    change J ≤ RingHom.ker (aeval y : MvPolynomial ι E →ₐ[E] T)
    unfold J
    rw [Ideal.span_le, Set.union_subset_iff]
    constructor
    · rintro _ ⟨i, rfl⟩
      change aeval y (p i) = 0
      simp only [p, map_sub, map_mul, algHom_C, map_one, aeval_X, (hy i).1, sub_self]
    · rintro _ ⟨i, rfl⟩
      change aeval y (q i) = 0
      simp only [q, map_sub, map_mul, map_add, algHom_C, map_one, aeval_X, (hy i).2, sub_self]
  refine ⟨CommAlgCat.of (CommRingCat.of E) U,
    ⟨?_, Algebra.FinitePresentation.quotient hfg⟩, fun T _ _ =>
      ⟨sub T, fun ⟨f⟩ => good f, lift⟩⟩
  refine Algebra.FormallySmooth.of_comp_surjective fun T _ _ I hI f => ?_
  have hc (i : ι) : IsCoprime (algebraMap E T (x i)) (algebraMap E T (a i) + 1) := by
    apply coprime_lift I hI
    rw [map_add, map_one]
    exact good f i
  obtain ⟨g⟩ := lift hc
  exact ⟨g, (sub (T ⧸ I)).elim _ _⟩

end Equations

section Restriction

open Langlands.Algebra

variable {D E : Type u} [CommRing D] [CommRing E] [Algebra D E]

private theorem open_of_unique (W : Type u) [CommRing W] [Algebra D W] [Algebra.Smooth D W]
    (h : ∀ (T : Type u) [CommRing T] [Algebra D T], Subsingleton (W →ₐ[D] T)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D W))) := by
  let j := CommRingCat.ofHom (algebraMap D W)
  have : Epi j := by
    constructor
    intro T f g e
    let : Algebra D T := (j ≫ f).hom.toAlgebra
    let f' : W →ₐ[D] T := { f.hom with commutes' := fun _ => rfl }
    have hg (d : D) : g.hom (algebraMap D W d) = algebraMap D T d :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.symm) d
    let g' : W →ₐ[D] T := { g.hom with commutes' := hg }
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom ((h T).elim f' g'))
  have : Mono (Spec.map j) := Scheme.Spec.map_mono j.op
  have : Smooth (Spec.map j) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  exact IsOpenImmersion.of_flat_of_mono (Spec.map j)

/-- Restrict the affine chart over a finite projective algebra. The map
remains a smooth monomorphism by the adjunction and smoothness of restriction. -/
private theorem restrict_chart [Module.Finite D E] [Module.Projective D E]
    {ι : Type v} [Finite ι] (x a : ι → E)
    (hd : ∀ i, x i ∣ (a i + 1) * (a i - 1)) (h2 : ∀ _ : ι, IsUnit (2 : E)) :
    ∃ W : CommAlgCat.{u} (CommRingCat.of D),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D W))) ∧
      ∀ (T : Type u) [CommRing T] [Algebra D T], Subsingleton (W →ₐ[D] T) ∧
        (Nonempty (W →ₐ[D] T) ↔ ∀ i, IsCoprime (algebraMap E (E ⊗[D] T) (x i))
          (algebraMap E (E ⊗[D] T) (a i) + 1)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨C, hs, hc⟩ := exists_chart (x ∘ e.symm) (a ∘ e.symm)
    (fun i => hd (e.symm i)) (fun i => h2 (e.symm i))
  let W := WeilRestriction D E C
  have sub (T : Type u) [CommRing T] [Algebra D T] : Subsingleton (W →ₐ[D] T) :=
    (WeilRestriction.homEquiv D E C T).subsingleton_congr.mpr (hc _).1
  refine ⟨CommAlgCat.of (CommRingCat.of D) W, open_of_unique W sub,
    fun T _ _ => ⟨sub T, ?_⟩⟩
  refine (WeilRestriction.homEquiv D E C T).nonempty_congr.trans ((hc _).2.trans ?_)
  constructor
  · intro h i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h (e i)
  · exact fun h j => h (e.symm j)

end Restriction

section Tensor

variable {R B D T : Type u} [CommRing R] [CommRing B] [CommRing D] [CommRing T]
  [Algebra R B] [Algebra R D] [Algebra R T] [Algebra D T] [IsScalarTower R D T]

private lemma coprime_equiv {S : Type u} [CommRing S] (e : B ≃+* S) (x y : B) :
    IsCoprime x y ↔ IsCoprime (e x) (e y) := by
  refine ⟨fun h => h.map e.toRingHom, fun h => ?_⟩
  have he := h.map e.symm.toRingHom
  simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] using he

/-- Moving to the scalar extension of the universal cover and then
specializing along the test map gives the original change of test ring. -/
private lemma coprime_baseChange (x y : B ⊗[R] D) :
    let m := (algebraMap (D ⊗[R] B) ((D ⊗[R] B) ⊗[D] T)).comp
      (Algebra.TensorProduct.comm R B D).toRingHom
    let f := Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom R D T)
    IsCoprime (m x) (m y + 1) ↔ IsCoprime (f x) (f y + 1) := by
  intro m f
  let e := (Algebra.TensorProduct.comm D (D ⊗[R] B) T).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange R D D T B).toRingEquiv.trans
      (Algebra.TensorProduct.comm R T B).toRingEquiv)
  have h (z : B ⊗[R] D) : e (m z) = f z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | tmul a b =>
      change Algebra.TensorProduct.comm R T B
        (Algebra.TensorProduct.cancelBaseChange R D D T B
          (Algebra.TensorProduct.comm D (D ⊗[R] B) T
            ((Algebra.TensorProduct.comm R B D (a ⊗ₜ[R] b)) ⊗ₜ[D] (1 : T)))) =
          a ⊗ₜ[R] (algebraMap D T b)
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.smul_def, mul_one]
  rw [coprime_equiv e, map_add, map_one, h, h]

end Tensor

section AlgebraOpen

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {D : CommAlgCat.{u} (CommRingCat.of R)}

private theorem exists_open [Module.Finite R B] [Module.Free R B]
    {ι : Type v} [Finite ι] (x a : ι → B ⊗[R] D)
    (hd : ∀ i, x i ∣ (a i + 1) * (a i - 1)) (h2 : ∀ _ : ι, IsUnit (2 : B ⊗[R] D)) :
    ∃ (W : CommAlgCat.{u} (CommRingCat.of R)) (j : D ⟶ W),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom j.hom.toRingHom)) ∧
      ∀ (A : CommAlgCat.{u} (CommRingCat.of R)) (f : D ⟶ A),
        (∃ g : W ⟶ A, j ≫ g = f) ↔ ∀ i,
          IsCoprime (((AffineWeil.tensorFunctor R B).map f).hom (x i))
            (((AffineWeil.tensorFunctor R B).map f).hom (a i) + 1) := by
  let e := Algebra.TensorProduct.comm R B D
  have hd' (i : ι) : e (x i) ∣ (e (a i) + 1) * (e (a i) - 1) := by
    simpa only [map_mul, map_add, map_sub, map_one] using map_dvd e (hd i)
  have h2' (i : ι) : IsUnit (2 : D ⊗[R] B) := by
    simpa only [map_ofNat] using (h2 i).map e
  obtain ⟨U, hu, hU⟩ := restrict_chart (D := D) (e ∘ x) (e ∘ a) hd' h2'
  let : Algebra R U := Algebra.compHom U (algebraMap R D)
  have : IsScalarTower R D U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let W := CommAlgCat.of (CommRingCat.of R) U
  let j : D ⟶ W := CommAlgCat.ofHom (IsScalarTower.toAlgHom R D U)
  refine ⟨W, j, hu, ?_⟩
  intro A f
  let : Algebra D A := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R D A := IsScalarTower.of_algebraMap_eq' f.hom.comp_algebraMap.symm
  have hf : (∃ g : W ⟶ A, j ≫ g = f) ↔ Nonempty (U →ₐ[D] A) := by
    constructor
    · rintro ⟨g, hg⟩
      have h (d : D) : g.hom (algebraMap D U d) = algebraMap D A d :=
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hg) d
      exact ⟨{ g.hom.toRingHom with commutes' := h }⟩
    · rintro ⟨g⟩
      refine ⟨CommAlgCat.ofHom (g.restrictScalars R), CommAlgCat.hom_ext (AlgHom.ext ?_)⟩
      exact fun d => g.commutes d
  refine hf.trans ((hU A).2.trans (forall_congr' fun i => ?_))
  exact coprime_baseChange (T := A) (x i) (a i)

private theorem epi_of_open {W : CommAlgCat.{u} (CommRingCat.of R)} (j : D ⟶ W)
    (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.hom.toRingHom))) : Epi j := by
  constructor
  intro A f g he
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  have h' : Spec.map (CommRingCat.ofHom f.hom.toRingHom) =
      Spec.map (CommRingCat.ofHom g.hom.toRingHom) := by
    apply (cancel_mono (Spec.map (CommRingCat.ofHom j.hom.toRingHom))).mp
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun t : D ⟶ A => Spec.map (CommRingCat.ofHom t.hom.toRingHom)) he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h')

end AlgebraOpen

variable {k : Type u} [Field k] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {A D : Test k P}

private def line (A : Test k P) (i : ι) : coverRing k P A :=
  toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] (1 : A)

private def value (χ : fixedPoints k P A) (i : ι) : coverRing k P A :=
  χ.val (.ofAdd (P.root i))

private lemma line_dvd_sub (i : ι) (t : coverRing k P A) :
    line A i ∣ t - FixedWeil.act (toralInvariantAction k P) A
      (RootPairing.weylGroup.ofIdx P i) t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
  | tmul a c =>
    change line A i ∣ a ⊗ₜ[toralInvariants k P] c -
      toralAction k P (RootPairing.weylGroup.ofIdx P i) a ⊗ₜ[toralInvariants k P] c
    rw [← TensorProduct.sub_tmul]
    obtain ⟨d, hd⟩ := ToralWeyl.root_dvd k P i a
    refine ⟨d ⊗ₜ[toralInvariants k P] c, ?_⟩
    rw [hd, line, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma line_dvd (χ : fixedPoints k P A) (i : ι) :
    line A i ∣ (value χ i + 1) * (value χ i - 1) := by
  let w := RootPairing.weylGroup.ofIdx P i
  have h := χ.property w (P.root i)
  change χ.val (.ofAdd (P.reflection i (P.root i))) = _ at h
  rw [P.reflection_apply_self, ofAdd_neg, map_inv χ.val] at h
  let t := χ.val (.ofAdd (P.root i))
  have hm : FixedWeil.act (toralInvariantAction k P) A w (value χ i) * value χ i = 1 := by
    have he : (↑t⁻¹ : coverRing k P A) =
        FixedWeil.act (toralInvariantAction k P) A w (value χ i) :=
      congrArg Units.val h
    rw [← he]
    exact t.inv_mul
  have hmul := dvd_mul_of_dvd_left (line_dvd_sub i (value χ i)) (value χ i)
  rw [sub_mul, hm] at hmul
  convert hmul using 1
  ring

section Reflection

variable [Finite ι] {b : P.Base}

private lemma mem_iff (hg : GoodCharacteristic k b) (χ : fixedPoints k P A) :
    χ ∈ rootPoints k P A ↔ ∀ i, IsCoprime (line A i) (value χ i + 1) := by
  rw [mem_rootPoints_iff hg]
  constructor
  · intro h i
    rw [coprime_iff]
    intro L _ _ x hx
    rw [x.map_add, x.map_one, Ne, ← eq_neg_iff_add_eq_zero]
    exact h L x i ((reflectionFixed_iff hg x i).mpr hx)
  intro h L _ _ x i hi
  have hn := (coprime_iff _ _).mp (h i) L x (hi.vanish hg)
  rw [x.map_add, x.map_one, Ne, ← eq_neg_iff_add_eq_zero] at hn
  exact hn

private lemma two_unit (hg : GoodCharacteristic k b) (A : Test k P) (i : ι) :
    IsUnit (2 : coverRing k P A) := by
  let f := (algebraMap (toralAlgebra k X) (coverRing k P A)).comp
    (algebraMap k (toralAlgebra k X))
  simpa only [map_ofNat] using (hg.two_ne_zero i).isUnit.map f

end Reflection

private lemma map_line {C : Test k P} (f : A ⟶ C) (i : ι) :
    coverMap f (line A i) = line C i := by
  change toralLinear k (P.root i) ⊗ₜ[toralInvariants k P] f.hom 1 = _
  rw [map_one]
  rfl

section Presentation

variable [Finite ι] {b : P.Base} [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [P.IsReduced]

private theorem exists_presentation (hg : GoodCharacteristic k b)
    (e : (fixed k P ⋙ forget GrpCat).CorepresentableBy D) :
    ∃ (W : Test k P) (j : D ⟶ W),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom j.hom.toRingHom)) ∧
      ∀ (A : Test k P) (f : D ⟶ A),
        (∃ g : W ⟶ A, j ≫ g = f) ↔ e.homEquiv f ∈ rootPoints k P A := by
  obtain ⟨d⟩ := toralCoverFree k ι X Y P b hg
  have : Module.Free (toralInvariants k P) (toralAlgebra k X) := Module.Free.of_basis d
  have : Module.Finite (toralInvariants k P) (toralAlgebra k X) := Module.Finite.of_basis d
  let χ : fixedPoints k P D := e.homEquiv (𝟙 D)
  obtain ⟨W, j, hj, he⟩ := exists_open (R := toralInvariants k P) (B := toralAlgebra k X)
    (D := D) (line D) (value χ) (line_dvd χ) (two_unit hg D)
  refine ⟨W, j, hj, fun A f => ?_⟩
  rw [he, mem_iff hg, e.homEquiv_eq]
  apply forall_congr'
  intro i
  change IsCoprime (coverMap f (line D i)) (coverMap f (value χ i) + 1) ↔ _
  rw [map_line]
  rfl

end Presentation

variable {W : Test k P}

section Corep

variable (e : (fixed k P ⋙ forget GrpCat).CorepresentableBy D)
    (j : D ⟶ W) [Epi j]
    (h : ∀ (A : Test k P) (f : D ⟶ A),
      (∃ g : W ⟶ A, j ≫ g = f) ↔ e.homEquiv f ∈ rootPoints k P A)

private def pointEquiv (A : Test k P) : (W ⟶ A) ≃ rootPoints k P A :=
  (Equiv.ofInjective (fun g : W ⟶ A => j ≫ g) (fun _ _ => (cancel_epi j).mp)).trans
    (Equiv.subtypeEquiv (q := fun χ : fixedPoints k P A => χ ∈ rootPoints k P A)
      e.homEquiv (h A))

private def corep : (rootFunctor k P ⋙ forget GrpCat).CorepresentableBy W where
  homEquiv {A} := pointEquiv e j h A
  homEquiv_comp := by
    intro A C f g
    apply Subtype.ext
    change e.homEquiv (j ≫ g ≫ f) = (fixed k P ⋙ forget GrpCat).map f (e.homEquiv (j ≫ g))
    exact (congrArg e.homEquiv (Category.assoc j g f).symm).trans (e.homEquiv_comp f (j ≫ g))

private lemma corep_id :
    (inclusion k P).app W ((corep e j h).homEquiv (𝟙 W)) = e.homEquiv j :=
  congrArg e.homEquiv (Category.comp_id j)

end Corep

private def commRootFunctor (k : Type u) [Field k] (P : RootDatum ι X Y) :
    Test k P ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (rootPoints k P A)
  map f := CommGrpCat.ofHom (rootMap f)
  map_id A := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((rootFunctor k P).map_id A) x
  map_comp f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom ((rootFunctor k P).map_comp f g) x

open Corepresented

private def comparison (d : (rootFunctor k P ⋙ forget GrpCat).CorepresentableBy W) :
    affinePointFunctor (groupScheme (rootFunctor k P) d) ≅ rootFunctor k P :=
  NatIso.ofComponents (fun A => (affinePointsEquiv (rootFunctor k P) d A).toGrpIso) (by
    intro A C f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact affinePointsEquiv_naturality (rootFunctor k P) d f x)

private theorem exists_model [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base}
    (hg : GoodCharacteristic k b) (M : FixedModel k P) : Nonempty (RootModel M) := by
  have : IsAffine M.group.toGrp.X.left := M.affine
  let ψ := AffinePointComparison.presentation M.group.toGrp
  let c := AffineCorepresentation.corep M.group.toGrp ψ
  let e := c.ofIso (Functor.isoWhiskerRight M.pointsIso (forget GrpCat))
  obtain ⟨W, j, hj, h⟩ := exists_presentation hg e
  have : Epi j := epi_of_open j hj
  let d := corep e j h
  let G := commGroupScheme (commRootFunctor k P) d
  let α := inclusion k P ≫ M.pointsIso.inv
  let i := groupSchemeMap d c α
  let φ := AffinePointComparison.modelIso M.group.toGrp
  refine ⟨⟨G, i ≫ φ.hom, comparison d, ?_, ?_, ?_⟩⟩
  · change IsAffine (Spec (CommRingCat.of W))
    infer_instance
  · have he : c.homEquiv.symm (α.app W (d.homEquiv (𝟙 W))) = j := by
      apply c.homEquiv.injective
      rw [Equiv.apply_symm_apply]
      change M.pointsIso.inv.app W ((inclusion k P).app W ((corep e j h).homEquiv (𝟙 W))) = _
      rw [corep_id]
      exact ConcreteCategory.congr_hom (M.pointsIso.hom_inv_id_app W) (c.homEquiv j)
    have hi : IsOpenImmersion i.hom.hom.left := by
      unfold i
      rw [groupSchemeMap_hom, he]
      exact hj
    change IsOpenImmersion (i.hom.hom.left ≫ ψ.hom.left)
    have : IsIso ψ.hom.left := ((Over.forget _).mapIso ψ).isIso_hom
    infer_instance
  · intro A x
    have he := groupSchemeMap_affinePoints d c α x
    rw [AffineCorepresentation.affinePointsEquiv_eq] at he
    change (x ≫ i.hom.hom) ≫ ψ.hom = α.app A (affinePointsEquiv (rootFunctor k P) d A x) at he
    rw [Category.assoc] at he
    change M.pointsIso.hom.app A (x ≫ i.hom.hom ≫ ψ.hom) = _
    rw [he]
    exact ConcreteCategory.congr_hom (M.pointsIso.inv_hom_id_app A)
      ((inclusion k P).app A (affinePointsEquiv (rootFunctor k P) d A x))

end Langlands.Ngo.Cameral.RootOpen

namespace Langlands.Ngo

/-- The reflection conditions are represented by an affine open subgroup of any fixed model. -/
theorem cameralRootOpen : CameralRootOpenStatement.{u,v,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hg M
  exact Cameral.RootOpen.exists_model hg M

end Langlands.Ngo
