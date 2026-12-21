import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.SmoothThickeningLiftingProof
import Langlands.GroupScheme.Torus.Lattice

/-! # Infinitesimal lifting through homomorphisms splitting up to multiplication -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.NormLifting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {S₀ : S.Opens} (hS₀ : IsAffineOpen S₀)
  {M N : Over S} (f : M ⟶ N)

/-- The map of algebras of compatible source and target charts over `S₀`. -/
def chartMap (U : Chart S₀ N) (V : Chart S₀ M) (h : V.U ≤ f.left ⁻¹ᵁ U.U) :
    U.Ring →ₐ[Γ(S, S₀)] V.Ring :=
  { (f.left.appLE U.U V.U h).hom with
    commutes' := fun r => by
      have hw : N.hom.appLE S₀ U.U U.le ≫ f.left.appLE U.U V.U h =
          M.hom.appLE S₀ V.U V.le := by
        simpa only [Over.w] using Scheme.Hom.appLE_comp_appLE f.left N.hom S₀ U.U V.U U.le h
      exact congrArg (fun k => CommRingCat.Hom.hom k r) hw }

theorem pt_comp (U : Chart S₀ N) (V : Chart S₀ M) (h : V.U ≤ f.left ⁻¹ᵁ U.U)
    {D : Type u} [CommRing D] [Algebra Γ(S, S₀) D] (x : V.Ring →ₐ[Γ(S, S₀)] D) :
    V.pt hS₀ x ≫ f = U.pt hS₀ (x.comp (chartMap f U V h)) := by
  ext1
  change (Spec.map _ ≫ V.isAffine.fromSpec) ≫ f.left = Spec.map _ ≫ U.isAffine.fromSpec
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f.left U.isAffine V.isAffine h]
  erw [← Spec.map_comp_assoc]
  rfl

/-- Relative lifting for square-zero extensions of algebras on affine opens of the base. -/
def LiftsTests : Prop :=
  ∀ {O : S.Opens} (hO : IsAffineOpen O) (D : Type u) [CommRing D] [Algebra Γ(S, O) D]
    (I : Ideal D), I ^ 2 = ⊥ → ∀ (x : testObj hO (D ⧸ I) ⟶ M) (y : testObj hO D ⟶ N),
      x ≫ f = testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ y →
      ∃ z : testObj hO D ⟶ M, testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ z = x ∧ z ≫ f = y

include hS₀ in
theorem chart_formallySmooth (hf : LiftsTests f) (U : Chart S₀ N) (V : Chart S₀ M)
    (h : V.U ≤ f.left ⁻¹ᵁ U.U) : RingHom.FormallySmooth (f.left.appLE U.U V.U h).hom := by
  let : Algebra U.Ring V.Ring := (chartMap f U V h).toRingHom.toAlgebra
  let : IsScalarTower Γ(S, S₀) U.Ring V.Ring := IsScalarTower.of_algHom (chartMap f U V h)
  change Algebra.FormallySmooth U.Ring V.Ring
  refine Algebra.FormallySmooth.of_comp_surjective fun D _ _ I hI φ => ?_
  let : Algebra Γ(S, S₀) D := Algebra.compHom D (algebraMap Γ(S, S₀) U.Ring)
  let : IsScalarTower Γ(S, S₀) U.Ring D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ₀ := φ.restrictScalars Γ(S, S₀)
  let y := U.pt hS₀ (IsScalarTower.toAlgHom Γ(S, S₀) U.Ring D)
  have hx : V.pt hS₀ φ₀ ≫ f = testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ y := by
    rw [pt_comp, U.testHom_comp_pt]
    congr 1
    ext r
    exact φ.commutes r
  obtain ⟨z, hz, hzy⟩ := hf hS₀ D I hI _ _ hx
  have hr : Set.range z.left ⊆ V.U := by
    rw [← range_testHom_comp hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I)
      (Ideal.Quotient.mkₐ_surjective Γ(S, S₀) I) (SquareZero.isNilpotent_ker_mk hI) z, hz]
    exact V.range_pt hS₀ φ₀
  obtain ⟨ψ, hψ⟩ := V.exists_pt hS₀ z hr
  have hb : ψ.comp (chartMap f U V h) = IsScalarTower.toAlgHom Γ(S, S₀) U.Ring D := by
    apply U.pt_injective hS₀
    rw [← pt_comp, hψ, hzy]
  let ψ' : V.Ring →ₐ[U.Ring] D :=
    { ψ.toRingHom with commutes' := fun b => congrArg (fun g => g b) hb }
  have hred : (Ideal.Quotient.mkₐ Γ(S, S₀) I).comp ψ = φ₀ := by
    apply V.pt_injective hS₀
    rw [← V.testHom_comp_pt, hψ, hz]
  exact ⟨ψ', by ext b; exact congrArg (fun g => g b) hred⟩

/-- The lifting tests on the base suffice for relative smoothness. -/
theorem smooth_of_liftsTests [LocallyOfFinitePresentation f.left] (hf : LiftsTests f) :
    Smooth f.left := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left]
  intro x
  obtain ⟨O, hO, hxO, -⟩ := exists_isAffineOpen_mem_and_subset (x := N.hom (f.left x))
    (U := ⊤) trivial
  obtain ⟨U, hU, hxU, hu⟩ := exists_isAffineOpen_mem_and_subset (U := N.hom ⁻¹ᵁ O)
    (x := f.left x) hxO
  obtain ⟨V, hV, hxV, hv⟩ := exists_isAffineOpen_mem_and_subset (U := f.left ⁻¹ᵁ U) (x := x) hxU
  have hw : V ≤ M.hom ⁻¹ᵁ O := by
    rw [← Over.w f, Scheme.Hom.comp_preimage]
    exact hv.trans (Scheme.Hom.preimage_mono f.left hu)
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hv, ?_⟩
  have hfs := chart_formallySmooth hO f hf ⟨U, hU, hu⟩ ⟨V, hV, hw⟩ hv
  have hfp := HasRingHomProperty.appLE @LocallyOfFinitePresentation f.left inferInstance
    ⟨U, hU⟩ ⟨V, hV⟩ hv
  let := (f.left.appLE U V hv).hom.toAlgebra
  change Algebra.Smooth Γ(N.left, U) Γ(M.left, V)
  exact ⟨hfs, hfp⟩

/-- The same criterion for a structure map. -/
theorem smooth_of_test_points (M : Over S) [LocallyOfFinitePresentation M.hom]
    (h : ∀ {O : S.Opens} (hO : IsAffineOpen O) (D : Type u) [CommRing D] [Algebra Γ(S, O) D]
      (I : Ideal D), I ^ 2 = ⊥ → ∀ x : testObj hO (D ⧸ I) ⟶ M,
      ∃ z : testObj hO D ⟶ M, testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ z = x) :
    Smooth M.hom := by
  let g : M ⟶ Over.mk (𝟙 S) := Over.homMk M.hom
  have : LocallyOfFinitePresentation g.left := inferInstanceAs (LocallyOfFinitePresentation M.hom)
  apply smooth_of_liftsTests g
  intro O hO D _ _ I hI x y _
  obtain ⟨z, hz⟩ := h hO D I hI x
  refine ⟨z, hz, ?_⟩
  ext1
  exact (Over.w z).trans (by simpa using (Over.w y).symm)

section Test
variable {D : Type u} [CommRing D] [Algebra Γ(S, S₀) D] {I : Ideal D} (hI : I ^ 2 = ⊥)

include hI in
theorem lift [Smooth M.hom] (x : testObj hS₀ (D ⧸ I) ⟶ M) :
    ∃ z : testObj hS₀ D ⟶ M, testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ z = x := by
  have hk : IsNilpotent (RingHom.ker (Ideal.Quotient.mk I)) := by
    rw [Ideal.mk_ker]
    exact ⟨2, hI.trans Ideal.zero_eq_bot.symm⟩
  obtain ⟨y, hy, hw⟩ := smoothThickeningLifting M.hom (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (Ideal.Quotient.mk_surjective) hk x.left (testMap hS₀ D)
    ((Over.w x).trans (Over.w (testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I))).symm)
  exact ⟨Over.homMk y hw, Over.OverMorphism.ext hy⟩

/-- A single affine chart over the base open contains every test point. -/
def fullChart (M : Over S) [IsAffineHom M.hom] : Chart S₀ M :=
  ⟨M.hom ⁻¹ᵁ S₀, IsAffineHom.isAffine_preimage _ hS₀, le_rfl⟩

theorem fullChart_range [IsAffineHom M.hom] (x : testObj hS₀ D ⟶ M) :
    Set.range x.left ⊆ (fullChart hS₀ M).U := by
  rintro _ ⟨z, rfl⟩
  change M.hom (x.left z) ∈ S₀
  rw [← Scheme.Hom.comp_apply, Over.w]
  have hr : (testObj hS₀ D).hom z ∈ Set.range hS₀.fromSpec := ⟨_, rfl⟩
  rwa [hS₀.range_fromSpec] at hr

theorem test_unit (S₀ : S.Opens) (D : Type u) [CommRing D] [Algebra Γ(S, S₀) D]
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) : IsUnit (n : D) := by
  have h : IsUnit (n : Γ(S, S₀)) := by
    simpa using hn.map (S.presheaf.map (homOfLE le_top).op).hom
  simpa using h.map (algebraMap Γ(S, S₀) D)

variable {J : CommGroupScheme S} [IsAffineHom J.X.hom] {n : ℕ}

include hI in
/-- An `n`-th root on the reduction of a test lifts uniquely when the group
is smooth and `n` is invertible. -/
theorem lift_root [Smooth J.X.hom] (hn : IsUnit (n : Γ(S, ⊤)))
    (x : testObj hS₀ (D ⧸ I) ⟶ J.X) (y : testObj hS₀ D ⟶ J.X)
    (hy : testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ y = x ^ n) :
    ∃! z : testObj hS₀ D ⟶ J.X, testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ z = x ∧
      z ^ n = y := by
  obtain ⟨w, hw⟩ := lift hS₀ hI x
  have hk : testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ ((w ^ n)⁻¹ * y) = 1 := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_pow, hw, hy, inv_mul_cancel]
  obtain ⟨r, hr, hrn⟩ := InfinitesimalKernel.exists_pow_eq hS₀ hI (fullChart hS₀ J.X)
    (fullChart_range hS₀ _) n (test_unit S₀ D hn) _ hk
  have h₁ : testHom hS₀ (Ideal.Quotient.mkₐ Γ(S, S₀) I) ≫ (w * r) = x := by
    rw [MonObj.comp_mul, hw, hr, mul_one]
  have h₂ : (w * r) ^ n = y := by rw [mul_pow, hrn, mul_inv_cancel_left]
  refine ⟨w * r, ⟨h₁, h₂⟩, ?_⟩
  rintro z ⟨hz, hzn⟩
  apply mul_inv_eq_one.mp
  apply InfinitesimalKernel.eq_one_of_pow_eq_one hS₀ hI (fullChart hS₀ J.X)
    (fullChart_range hS₀ _) n (test_unit S₀ D hn)
  · rw [MonObj.comp_mul, GrpObj.comp_inv, hz, h₁, mul_inv_cancel]
  · rw [mul_pow, inv_pow, hzn, h₂, mul_inv_cancel]

end Test

variable {K J : CommGroupScheme S} (q : K ⟶ J) (i : J ⟶ K) {n : ℕ}

theorem comp_nsmul_id {T : Over S} (x : T ⟶ J.X) (m : ℕ) :
    x ≫ (CommGroupScheme.groupHom (m • 𝟙 J)).hom.hom = x ^ m := by
  have h : x ≫ (CommGroupScheme.groupHom (m • 𝟙 J)).hom.hom = (x ≫ 𝟙 _) ^ m :=
    congrArg Additive.toMul (map_nsmul (evalPoint x) m (𝟙 J))
  rwa [Category.comp_id] at h

/-- A homomorphism out of a smooth group is smooth if multiplication by
an invertible integer on the affine target factors through it. -/
theorem smooth_of_nsmul [Smooth K.X.hom] [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (hn : IsUnit (n : Γ(S, ⊤))) (hi : i ≫ q = n • 𝟙 J) :
    Smooth (CommGroupScheme.groupHom q).hom.hom.left := by
  let f := (CommGroupScheme.groupHom q).hom.hom
  have : LocallyOfFinitePresentation (f.left ≫ J.X.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_of_comp _ J.X.hom
  apply smooth_of_liftsTests f
  intro O hO D _ _ I hI x y he
  obtain ⟨z, hz⟩ := lift hO hI x
  have hk : testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ ((z ≫ f)⁻¹ * y) = 1 := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hz, he, inv_mul_cancel]
  obtain ⟨r, hr, hrn⟩ := InfinitesimalKernel.exists_pow_eq hO hI (fullChart hO J.X)
    (fullChart_range hO _) n (test_unit O D hn) _ hk
  refine ⟨z * (r ≫ (CommGroupScheme.groupHom i).hom.hom), ?_, ?_⟩
  · rw [MonObj.comp_mul, hz, ← Category.assoc, hr, MonObj.one_comp, mul_one]
  · unfold f
    rw [MonObj.mul_comp, ← comp_groupHom_comp, hi, comp_nsmul_id, hrn,
      mul_inv_cancel_left]

end Langlands.Ngo.Hitchin.NormLifting
