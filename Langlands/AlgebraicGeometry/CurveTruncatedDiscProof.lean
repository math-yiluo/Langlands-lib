import Langlands.AlgebraicGeometry.CurveTruncatedDisc
import Langlands.AlgebraicGeometry.SectionPullback
import WeilConjectures.AlgebraicGeometry.ClosedImmersionUnitQuotient
import WeilConjectures.AlgebraicGeometry.Cohomology.AcyclicResolution
import WeilConjectures.AlgebraicGeometry.Curve.DivisorDegree
import WeilConjectures.PointCount
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Langlands.AlgebraicGeometry.CurveUniformVanishingProof

/-! # Proof of lifting truncated sections at finitely many discs of a curve -/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace Langlands.AlgebraicGeometry.CurveTruncatedDisc

/-- For a closed immersion `i : Z ⟶ Y` into a noetherian scheme of dimension at most one and a
module `M` with `H¹(Y, i.ker ⊗ M) = 0`, every section of `i^* M` over `Z` is the pullback of a
global section of `M`. -/
theorem surjective_sectionPullback_of_isClosedImmersion {Y Z : Scheme.{u}} [IsNoetherian Y]
    (hY : topologicalKrullDim Y ≤ 1) (i : Z ⟶ Y) [IsClosedImmersion i] (M : Y.Modules)
    (hM : Subsingleton ((i.ker.toModules ⊗ M).H 1)) :
    Function.Surjective (Langlands.Scheme.Modules.sectionPullback i M ⊤) := by
  obtain ⟨η', h, -⟩ := Scheme.Modules.closedImmersion_unit_quotient i
  obtain ⟨hepi, ⟨w, ⟨hlim⟩⟩, -, -⟩ := h M
  set adj₀ : Scheme.Modules.tensorPullback i ⊣ Scheme.Modules.pushforward i :=
    Classical.choice (Scheme.Modules.nonempty_tensorPullbackAdjunction i) with hadj₀
  let μ : i.ker.toModules ⊗ M ⟶ M := i.ker.toModulesι ▷ M ≫ (λ_ M).hom
  let S := ShortComplex.mk (image.ι μ) (adj₀.unit.app M) w
  have hS : S.ShortExact := .mk' (S.exact_of_f_is_kernel hlim) inferInstance hepi
  have : Subsingleton (S.X₁.H 1) :=
    CurveUniformVanishing.subsingleton_H_one_of_epi hY (factorThruImage μ)
  have hsurj := Scheme.Modules.surjective_app_g_of_subsingleton hS
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  have hu := Adjunction.unit_leftAdjointUniq_hom_app adj₀ adj M
  intro t
  obtain ⟨s, hs⟩ := hsurj (((Scheme.Modules.pushforward i).map
    ((Adjunction.leftAdjointUniq adj₀ adj).inv.app M)).app ⊤ t)
  refine ⟨s, ?_⟩
  change (adj.unit.app M).app ⊤ s = t
  rw [← hu]
  change ((Scheme.Modules.pushforward i).map ((Adjunction.leftAdjointUniq adj₀ adj).hom.app M)).app ⊤
    ((adj₀.unit.app M).app ⊤ s) = t
  change (adj₀.unit.app M).app ⊤ s = _ at hs
  rw [hs]
  change ((Scheme.Modules.pushforward i).map ((Adjunction.leftAdjointUniq adj₀ adj).inv.app M) ≫
    (Scheme.Modules.pushforward i).map ((Adjunction.leftAdjointUniq adj₀ adj).hom.app M)).app ⊤
      t = t
  rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

section Ring

variable (K : Type u) [Field K] (N : ℕ)

/-- The residue map `K⟦t⟧/(tᴺ) → K`, `N ≠ 0`. -/
noncomputable def residue (hN : N ≠ 0) :
    PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N} →+* K :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [zero_pow hN])

theorem residue_comp (hN : N ≠ 0) :
    (residue K N hN).comp ((Ideal.Quotient.mk _).comp (PowerSeries.C (R := K))) =
      RingHom.id K := by
  ext a
  simp [residue]

theorem mem_span_X_of_not_isUnit
    {a : PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}} (ha : ¬ IsUnit a) :
    a ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})
      PowerSeries.X)} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases h : PowerSeries.constantCoeff p = 0
  · obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr h
    exact Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk _ q, by rw [map_mul, mul_comm]⟩
  · exact absurd ((PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map _) ha

theorem span_X_pow_eq_bot :
    Ideal.span {(Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})
      PowerSeries.X)} ^ N = ⊥ := by
  rw [Ideal.span_singleton_pow, ← map_pow, Ideal.span_singleton_eq_bot,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem nontrivial_quotient (hN : N ≠ 0) :
    Nontrivial (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, PowerSeries.isUnit_iff_constantCoeff]
  simp [zero_pow hN]

theorem eq_span_X_of_isPrime
    (P : Ideal (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}))
    [hP : P.IsPrime] :
    P = Ideal.span {(Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})
      PowerSeries.X)} := by
  refine le_antisymm (fun a ha => mem_span_X_of_not_isUnit K N fun hu => hP.ne_top
    (P.eq_top_of_isUnit_mem ha hu)) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine hP.mem_of_pow_mem N ?_
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
  exact P.zero_mem

theorem subsingleton_primeSpectrum :
    Subsingleton (PrimeSpectrum (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N})) :=
  ⟨fun P Q => PrimeSpectrum.ext ((eq_span_X_of_isPrime K N P.asIdeal).trans
    (eq_span_X_of_isPrime K N Q.asIdeal).symm)⟩

theorem nilradical_pow_eq_bot (hN : N ≠ 0) :
    _root_.nilradical (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}) ^ N = ⊥ := by
  have := nontrivial_quotient K N hN
  refine le_bot_iff.mp ((pow_le_pow_left' (by
    intro a ha
    exact mem_span_X_of_not_isUnit K N (mem_nilradical.mp ha).not_isUnit) N).trans
      (span_X_pow_eq_bot K N).le)

end Ring

theorem nilradical_pow_eq_bot_of_injective {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (hf : Function.Injective f) (h : _root_.nilradical S ^ N = ⊥) :
    _root_.nilradical R ^ N = ⊥ := by
  have hle : _root_.nilradical R ≤ (_root_.nilradical S).comap f := fun x hx =>
    mem_nilradical.mpr ((mem_nilradical.mp hx).map f)
  refine le_bot_iff.mp ((pow_le_pow_left' hle N).trans ((Ideal.le_comap_pow f N).trans ?_))
  rw [h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hf]

theorem nilradical_Γ_pow_eq_bot (K : Type u) [Field K] (N : ℕ) (hN : N ≠ 0)
    (W : (truncatedDisc K N).Opens) : _root_.nilradical Γ(truncatedDisc K N, W) ^ N = ⊥ := by
  have : Subsingleton (truncatedDisc K N) := subsingleton_primeSpectrum K N
  by_cases hW : W = ⊥
  · subst hW
    exact Subsingleton.elim _ _
  · have hW' : W = ⊤ := by
      obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty W).mp hW
      ext y
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      exact Subsingleton.elim x y ▸ hx
    subst hW'
    exact nilradical_pow_eq_bot_of_injective (Scheme.ΓSpecIso _).hom.hom
      (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective (nilradical_pow_eq_bot K N hN)

/-- A morphism from `Spec K⟦t⟧/(tᴺ)` whose image is a closed point `y` kills the `N`-th power
of the ideal sheaf of `y`. -/
theorem vanishingIdeal_pow_le_ker {K : Type u} [Field K] {N : ℕ} (hN : N ≠ 0) {Y : Scheme.{u}}
    (δ : truncatedDisc K N ⟶ Y) [QuasiCompact δ] (y : Y) (hy : IsClosed ({y} : Set Y))
    (hδy : ∀ a, δ.base a = y) :
    IdealSheafData.vanishingIdeal ⟨{y}, hy⟩ ^ N ≤ δ.ker := by
  have hsupp : δ.ker.support ≤ ⟨{y}, hy⟩ := by
    change (δ.ker.support : Set Y) ⊆ {y}
    rw [Scheme.Hom.support_ker]
    exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact hδy a) hy
  have hrad : IdealSheafData.vanishingIdeal ⟨{y}, hy⟩ ≤ δ.ker.radical :=
    (IdealSheafData.vanishingIdeal_antimono hsupp).trans IdealSheafData.vanishingIdeal_support.le
  rw [Scheme.Hom.ker, IdealSheafData.le_ofIdeals_iff]
  intro U
  have h1 : (IdealSheafData.vanishingIdeal ⟨{y}, hy⟩).ideal U ≤
      (RingHom.ker (δ.app U).hom).radical :=
    (hrad U).trans (by
      rw [IdealSheafData.radical_ideal]
      exact Ideal.radical_mono (δ.ideal_ker_le U))
  rw [IdealSheafData.ideal_pow, Pi.pow_apply]
  refine (pow_le_pow_left' h1 N).trans ?_
  have : (RingHom.ker (δ.app U).hom).radical = (_root_.nilradical _).comap (δ.app U).hom := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_radical]
    rfl
  rw [this]
  refine (Ideal.le_comap_pow _ N).trans ?_
  rw [nilradical_Γ_pow_eq_bot K N hN, ← RingHom.ker_eq_comap_bot]

theorem appLE_top_top {T Z : Scheme.{u}} (f : T ⟶ Z) (h : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop :=
  (Scheme.Hom.app_eq_appLE (f := f) (U := ⊤)).symm

/-- For a morphism of affine schemes that is surjective on global functions, every global
section of the pullback of a quasi-coherent module is the pullback of a global section. -/
theorem surjective_sectionPullbackLE_top {T Z : Scheme.{u}} [IsAffine T] [IsAffine Z]
    (f : T ⟶ Z) (hf : Function.Surjective f.appTop) (M : Z.Modules) [M.IsQuasicoherent]
    (h : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤) :
    Function.Surjective (Langlands.Scheme.Modules.sectionPullbackLE f M h) := by
  have hf' : Function.Surjective (f.appLE ⊤ ⊤ h) := by
    rw [appLE_top_top]
    exact hf
  have key : ∀ z, ∃ m, Langlands.Scheme.Modules.sectionPullbackLE f M h m =
      Langlands.Scheme.Modules.pullbackTensorMap f M h z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      obtain ⟨b, rfl⟩ := hf' s
      refine ⟨b • m, ?_⟩
      erw [Langlands.Scheme.Modules.pullbackTensorMap_tmul]
      rw [Langlands.Scheme.Modules.sectionPullbackLE_smul]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [Langlands.Scheme.Modules.sectionPullbackLE_add, ha, hb]
      exact (map_add _ x y).symm
  intro x
  obtain ⟨z, rfl⟩ := (Langlands.Scheme.Modules.pullbackTensorMap_bijective f M h
    (isAffineOpen_top T) (isAffineOpen_top Z)).2 x
  exact key z

theorem iso_hom_inv_apply {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) (U : X.Opens)
    (x : Γ(G, U)) : e.hom.app U (e.inv.app U x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id,
    Scheme.Modules.Hom.id_app]
  rfl

theorem iso_inv_hom_apply {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) (U : X.Opens)
    (x : Γ(F, U)) : e.inv.app U (e.hom.app U x) = x :=
  iso_hom_inv_apply e.symm U x

theorem natIso_hom_inv_apply {X Y : Scheme.{u}} {F G : Y.Modules ⥤ X.Modules} (e : F ≅ G)
    (M : Y.Modules) (U : X.Opens) (x : Γ(G.obj M, U)) :
    (e.hom.app M).app U ((e.inv.app M).app U x) = x :=
  iso_hom_inv_apply (e.app M) U x

theorem natIso_inv_hom_apply {X Y : Scheme.{u}} {F G : Y.Modules ⥤ X.Modules} (e : F ≅ G)
    (M : Y.Modules) (U : X.Opens) (x : Γ(F.obj M, U)) :
    (e.inv.app M).app U ((e.hom.app M).app U x) = x :=
  iso_inv_hom_apply (e.app M) U x

/-- Simultaneous lifting along finitely many closed immersions with disjoint images into a
noetherian scheme of dimension at most one, through an ideal sheaf `J` contained in all their
kernels whose subscheme is affine, as soon as `H¹(J ⊗ M) = 0`. -/
theorem exists_lift_of_le_ker {Y : Scheme.{u}} [IsNoetherian Y] (hY : topologicalKrullDim Y ≤ 1)
    (J : Y.IdealSheafData) [IsAffine J.subscheme] {n : ℕ} {T : Fin n → Scheme.{u}}
    [∀ j, IsAffine (T j)] (δ : ∀ j, T j ⟶ Y) [∀ j, IsClosedImmersion (δ j)]
    (hJ : ∀ j, J ≤ (δ j).ker)
    (hdisj : Pairwise fun i j => Disjoint (Set.range (δ i).base) (Set.range (δ j).base))
    (M : Y.Modules) [M.IsQuasicoherent] (hM : Subsingleton ((J.toModules ⊗ M).H 1))
    (h : ∀ j, (⊤ : (T j).Opens) ≤ (δ j) ⁻¹ᵁ ⊤)
    (m : ∀ j, Γ((Scheme.Modules.pullback (δ j)).obj M, ⊤)) :
    ∃ s : Γ(M, ⊤), ∀ j, Langlands.Scheme.Modules.sectionPullbackLE (δ j) M (h j) s = m j := by
  classical
  let ι := J.subschemeι
  let ε : ∀ j, T j ⟶ J.subscheme := fun j => (δ j).toImage ≫ IdealSheafData.inclusion (hJ j)
  have hε : ∀ j, ε j ≫ ι = δ j := fun j => by
    simp only [ε, ι, Category.assoc, IdealSheafData.inclusion_subschemeι]
    exact (δ j).toImage_imageι
  have hεc : ∀ j, IsClosedImmersion (ε j) := fun j => by
    have : IsClosedImmersion (ε j ≫ ι) := by rw [hε]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion (ε j) ι
  have hsurj : ∀ j, Function.Surjective (ε j).appTop := fun j =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine (ε j)).2
  have hεpt : ∀ j a, ι.base ((ε j).base a) = (δ j).base a := fun j a => by
    rw [← hε j]
    rfl
  -- the kernels of `Γ(Z) → Γ(T j)` are pairwise comaximal
  have hcop : ∀ j k, j ≠ k →
      IsCoprime (RingHom.ker (ε j).appTop.hom) (RingHom.ker (ε k).appTop.hom) := by
    intro j k hjk
    have hcl : ∀ j, closure (Set.range (ε j).base) ⊆ ι.base ⁻¹' Set.range (δ j).base := fun j =>
      closure_minimal (by rintro _ ⟨a, rfl⟩; exact ⟨a, (hεpt j a).symm⟩)
        ((δ j).isClosedEmbedding.isClosed_range.preimage ι.base.hom.continuous)
    have hsup : (ε j).ker ⊔ (ε k).ker = ⊤ := by
      rw [← IdealSheafData.support_eq_bot_iff, IdealSheafData.support_sup, eq_bot_iff]
      intro z hz
      have hz' : z ∈ ((ε j).ker.support : Set _) ∧ z ∈ ((ε k).ker.support : Set _) := hz
      rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker] at hz'
      exact (Set.disjoint_left.mp (hdisj hjk) (hcl j hz'.1) (hcl k hz'.2)).elim
    have := congrArg (fun I : J.subscheme.IdealSheafData => I.ideal ⟨⊤, isAffineOpen_top _⟩) hsup
    simp only [IdealSheafData.ideal_sup, IdealSheafData.ideal_top, Pi.sup_apply,
      Pi.top_apply] at this
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← this]
    exact sup_le_sup ((ε j).ideal_ker_le _) ((ε k).ideal_ker_le _)
  -- Functions restricting to 1 on one component and 0 on every other one
  have he : ∀ j, ∃ e : Γ(J.subscheme, ⊤), (ε j).appTop e = 1 ∧
      ∀ k, k ≠ j → (ε k).appTop e = 0 := by
    intro j
    have hc : IsCoprime (RingHom.ker (ε j).appTop.hom)
        (⨅ k ∈ Finset.univ.erase j, RingHom.ker (ε k).appTop.hom) :=
      Ideal.isCoprime_biInf fun k hk => hcop j k (Finset.ne_of_mem_erase hk).symm
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hc
    refine ⟨b, ?_, fun k hk => ?_⟩
    · have : b = 1 - a := by rw [← hab]; ring
      rw [this, map_sub, map_one, RingHom.mem_ker.mp ha, sub_zero]
    · simp only [Submodule.mem_iInf] at hb
      exact RingHom.mem_ker.mp (hb k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩))
  choose e he1 he0 using he
  -- local lifts on the affine subscheme
  have hW : ∀ j, (⊤ : (T j).Opens) ≤ (ε j) ⁻¹ᵁ ⊤ := fun _ => le_top
  let m' : ∀ j, Γ((Scheme.Modules.pullback (ε j)).obj ((Scheme.Modules.pullback ι).obj M), ⊤) :=
    fun j => ((Scheme.Modules.pullbackComp (ε j) ι).inv.app M).app ⊤
      (((Scheme.Modules.pullbackCongr (hε j).symm).hom.app M).app ⊤ (m j))
  choose t ht using fun j => surjective_sectionPullbackLE_top (ε j) (hsurj j)
    ((Scheme.Modules.pullback ι).obj M) (hW j) (m' j)
  let tt : Γ((Scheme.Modules.pullback ι).obj M, ⊤) := ∑ j, e j • t j
  have htt : ∀ k, Langlands.Scheme.Modules.sectionPullbackLE (ε k) _ (hW k) tt = m' k := by
    intro k
    let φ := AddMonoidHom.mk' (Langlands.Scheme.Modules.sectionPullbackLE (ε k)
      ((Scheme.Modules.pullback ι).obj M) (hW k))
      (Langlands.Scheme.Modules.sectionPullbackLE_add (ε k) _ (hW k))
    change φ (∑ j, e j • t j) = m' k
    rw [map_sum, Finset.sum_eq_single k]
    · change Langlands.Scheme.Modules.sectionPullbackLE (ε k) _ (hW k) (e k • t k) = m' k
      rw [Langlands.Scheme.Modules.sectionPullbackLE_smul, appLE_top_top, he1 k, one_smul]
      exact ht k
    · intro j _ hjk
      change Langlands.Scheme.Modules.sectionPullbackLE (ε k) _ (hW k) (e j • t j) = 0
      rw [Langlands.Scheme.Modules.sectionPullbackLE_smul, appLE_top_top, he0 j k (Ne.symm hjk),
        zero_smul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hJM : Subsingleton ((ι.ker.toModules ⊗ M).H 1) := by
    rwa [IdealSheafData.ker_subschemeι]
  obtain ⟨s, hs⟩ := surjective_sectionPullback_of_isClosedImmersion hY ι M hJM tt
  refine ⟨s, fun k => ?_⟩
  have hU : (⊤ : J.subscheme.Opens) ≤ ι ⁻¹ᵁ ⊤ := le_top
  have hs' : Langlands.Scheme.Modules.sectionPullbackLE ι M hU s = tt :=
    (Langlands.Scheme.Modules.sectionPullbackLE_self ι M ⊤ s).trans hs
  have hk' : (⊤ : (T k).Opens) ≤ (ε k ≫ ι) ⁻¹ᵁ ⊤ := le_top
  rw [← Langlands.Scheme.Modules.pullbackCongr_inv_sectionPullbackLE (hε k).symm M (h k)
      hk', ← Langlands.Scheme.Modules.pullbackComp_hom_sectionPullbackLE (ε k) ι M hU
      (hW k), hs', htt k]
  simp only [m']
  rw [natIso_hom_inv_apply (Scheme.Modules.pullbackComp (ε k) ι) M,
    natIso_inv_hom_apply (Scheme.Modules.pullbackCongr (hε k).symm) M]

/-- Lifting truncated sections at finitely many disjoint discs of a smooth proper curve. -/
theorem restriction : RestrictionStatement.{u} := by
  intro K _ Y _ _ _ n N δ hδ hδK hdisj
  have hdimY : topologicalKrullDim Y ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (Y ↘ Spec (.of K)) 1
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ Spec (.of K))
  have := hδ
  have hh : ∀ j, (⊤ : (truncatedDisc K N).Opens) ≤ (δ j) ⁻¹ᵁ ⊤ := fun _ => le_top
  obtain ⟨E, hEdeg, hJ⟩ : ∃ E : closedPoints Y →₀ ℕ,
      (E.sum fun P k ↦ (k : ℤ) * (Y ↘ Spec (.of K)).degreeOver P.1) = ((n * N : ℕ) : ℤ) ∧
        ∀ j, Divisor.idealSheaf E ≤ (δ j).ker := by
    rcases eq_or_ne N 0 with rfl | hN
    · refine ⟨0, by simp, fun j => ?_⟩
      rw [Divisor.idealSheaf_zero]
      have : Subsingleton (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ 0}) := by
        rw [pow_zero, Ideal.span_singleton_one]
        infer_instance
      have : IsEmpty (truncatedDisc K 0) := inferInstanceAs (IsEmpty (PrimeSpectrum _))
      exact ((δ j).ker_eq_top_iff_isEmpty.mpr inferInstance).ge
    · have := nontrivial_quotient K N hN
      have : Subsingleton (truncatedDisc K N) := subsingleton_primeSpectrum K N
      let σ : Spec (.of K) ⟶ truncatedDisc K N := Spec.map (CommRingCat.ofHom (residue K N hN))
      have hσ : ∀ j, (σ ≫ δ j) ≫ Y ↘ Spec (.of K) = 𝟙 _ := fun j => by
        rw [Category.assoc, hδK j, ← Spec.map_comp, ← CommRingCat.ofHom_comp, residue_comp,
          CommRingCat.ofHom_id, Spec.map_id]
      have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
      let p : Spec (.of K) := Classical.arbitrary _
      let y : Fin n → Y := fun j => (δ j).base (σ.base p)
      have hδy : ∀ j a, (δ j).base a = y j := fun j a => by
        rw [Subsingleton.elim a (σ.base p)]
      have hcl : ∀ j, IsClosed ({y j} : Set Y) := fun j => by
        have huniv : ({σ.base p} : Set (truncatedDisc K N)) = Set.univ :=
          Set.eq_univ_of_forall fun a => Subsingleton.elim a _
        have := (δ j).isClosedEmbedding.isClosedMap _ (huniv ▸ isClosed_univ)
        rwa [Set.image_singleton] at this
      have hdeg1 : ∀ j, (Y ↘ Spec (.of K)).degreeOver (y j) = 1 := fun j =>
        Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ (σ ≫ δ j) (hσ j) p
      let P : Fin n → closedPoints Y := fun j => ⟨y j, hcl j⟩
      refine ⟨∑ j, Finsupp.single (P j) N, ?_, fun j => ?_⟩
      · rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; ring)]
        simp [Finsupp.sum_single_index, P, hdeg1]
      · have hle : Finsupp.single (P j) N ≤ ∑ j, Finsupp.single (P j) N :=
          Finset.single_le_sum (f := fun j => Finsupp.single (P j) N) (fun _ _ => zero_le)
            (Finset.mem_univ j)
        rw [← add_tsub_cancel_of_le hle, Divisor.idealSheaf_add, Divisor.idealSheaf_single]
        refine le_trans ?_ (vanishingIdeal_pow_le_ker hN (δ j) (y j) (hcl j) (hδy j))
        rw [IdealSheafData.le_def]
        intro U
        rw [IdealSheafData.ideal_mul, Pi.mul_apply]
        exact Ideal.mul_le_left
  have hJinv : (Divisor.idealSheaf E).IsInvertible :=
    Divisor.isInvertible_idealSheaf (Y ↘ Spec (.of K)) E
  refine ⟨Divisor.idealSheaf E, hJinv, ?_, ?_⟩
  · have := hJinv.isInvertible_toModules
    have h₁ := Modules.degree_dual (k := K) (Divisor.idealSheaf E).toModules
    have h₂ := Divisor.degree_dual_toModules_idealSheaf (k := K) E
    rw [hEdeg] at h₂
    omega
  · intro M _ hM m
    have : IsFinite ((Divisor.idealSheaf E).subschemeι ≫ Y ↘ Spec (.of K)) :=
      hJinv.isFinite_subschemeι_comp (k := K)
    have : IsAffine (Divisor.idealSheaf E).subscheme :=
      isAffine_of_isAffineHom ((Divisor.idealSheaf E).subschemeι ≫ Y ↘ Spec (.of K))
    exact exists_lift_of_le_ker hdimY (Divisor.idealSheaf E) δ hJ hdisj M hM hh m

/-- The uniform statement follows from the single-curve statement and the uniform vanishing
of `H¹`. -/
theorem uniformRestriction_of (hR : RestrictionStatement.{u})
    (hV : CurveUniformVanishing.UniformVanishingStatement.{u}) :
    UniformRestrictionStatement.{u} := by
  intro k _ X _ _ _ _ F r hF
  obtain ⟨d₀, hd₀⟩ := hV k X F r hF
  refine ⟨d₀, ?_⟩
  intro K _ _ L hL n N hdeg δ hδ hδK hdisj m
  have := CurveUniformVanishing.baseChange_smooth (k := k) X K
  have := CurveUniformVanishing.baseChange_isProper (k := k) X K
  obtain ⟨J, hJ, hJdeg, hJM⟩ := hR K _ n N δ hδ hδK hdisj
  have := hL
  have := hJ.isInvertible_toModules
  have : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F := by
    obtain ⟨q, hq, -⟩ := hF
    exact q.quasiCoherentData.isQuasicoherent
  have := Modules.isQuasicoherent_tensorObj
    ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F) L
  refine hJM _ ?_ m
  have hdeg' : d₀ ≤ (L ⊗ J.toModules).degree K := by
    rw [Modules.degree_tensorObj]
    omega
  have h1 := hd₀ K (L ⊗ J.toModules) inferInstance hdeg'
  let e := (β_ J.toModules ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F ⊗ L)) ≪≫ α_ _ _ _
  exact Modules.subsingleton_H_of_iso e.symm 1

/-- One degree threshold for lifting truncated sections at disjoint discs, uniformly over all
field extensions. -/
theorem uniformRestriction : UniformRestrictionStatement.{u} :=
  uniformRestriction_of restriction CurveUniformVanishing.uniformVanishing

end Langlands.AlgebraicGeometry.CurveTruncatedDisc
