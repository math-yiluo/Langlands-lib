import Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement
import Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothStatement
import Langlands.RingTheory.Smooth.JetGeneratingGeneralSectionStatement
import Langlands.AlgebraicGeometry.Modules.LineBundleSectionSupport
import Langlands.AlgebraicGeometry.Modules.SectionCoefficients
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AlgebraicGeometry.Picard.AmpleHQuasiProjectiveProof
import Langlands.AlgebraicGeometry.Picard.FiniteFieldExtensionAmpleExistenceDescentProof
import Langlands.AlgebraicGeometry.Modules.PrincipalGenerationOpenLiftProof
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # Bertini over an infinite field from the Jacobian and jet statements -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Langlands.SchemeModule Langlands.Scheme.Modules

namespace Langlands.AlgebraicGeometry.Picard

/-- Bertini's theorem over an infinite field, in the ample-bundle form
`InfiniteFieldBertiniSmoothSectionStatement`, follows at universe `u` from two statements of
commutative algebra: the Jacobian criterion for a hypersurface in a standard smooth algebra
(`HypersurfaceJacobianSmoothStatement`) and the nonvanishing of the differential of a general
linear combination of jet-generating functions along its zeros
(`JetGeneratingGeneralSectionStatement`). -/
def InfiniteFieldBertiniSmoothSectionReductionStatement : Prop :=
  Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, u} →
    Langlands.RingTheory.JetGeneratingGeneralSectionStatement.{u, u} →
      InfiniteFieldBertiniSmoothSectionStatement.{u}

end Langlands.AlgebraicGeometry.Picard

namespace Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertini

open ProperAmpleClosedImmersionBySections

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- Every open lies in the preimage of the whole target. -/
lemma le_preimage_top {Y : Scheme.{u}} (f : X ⟶ Y) (W : X.Opens) : W ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ ↦ trivial

/-- The `k`-algebra structure on the functions over an open of a `k`-scheme. -/
def structureMap (W : X.Opens) : k →+* Γ(X, W) :=
  (p.appLE ⊤ W (le_preimage_top p W)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

/-- The structure map is compatible with restriction. -/
lemma structureMap_res {V W : X.Opens} (h : V ≤ W) (c : k) :
    X.presheaf.map (homOfLE h).op (structureMap p W c) = structureMap p V c := by
  simp only [structureMap, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

/-- The ideal of the reduced complement of an open `U` on an affine open `V`, where the
complement is cut out by `f`, is the radical of `(f)`. -/
lemma vanishingIdeal_ideal_eq_radical (U : X.Opens) (V : X.affineOpens) (f : Γ(X, V))
    (hf : X.basicOpen f = V.1 ⊓ U) :
    (Scheme.IdealSheafData.vanishingIdeal U.compl).ideal V = (Ideal.span {f}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  congr 1
  ext q
  have h1 : V.2.fromSpec q ∈ X.basicOpen f ↔ q ∈ PrimeSpectrum.basicOpen f := by
    rw [← V.2.fromSpec_preimage_basicOpen]
    rfl
  have h2 : V.2.fromSpec q ∈ V.1 := V.2.range_fromSpec.subset ⟨q, rfl⟩
  rw [hf] at h1
  simp only [PrimeSpectrum.mem_zeroLocus]
  have h3 : V.2.fromSpec q ∈ U ↔ f ∉ q.asIdeal := by
    rw [← PrimeSpectrum.mem_basicOpen, ← h1]
    exact ⟨fun h ↦ ⟨h2, h⟩, fun h ↦ h.2⟩
  change V.2.fromSpec q ∉ U ↔ _
  rw [h3, not_not, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]

/-- If near every point outside `U` the complement of `U` is cut out on an affine open `V`
by one function `f` such that `Γ(X, V) ⧸ (f)` is a standard smooth `k`-algebra of relative
dimension `d`, then the reduced complement of `U` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_closedComplementι (U : X.Opens) (d : ℕ)
    (h : ∀ x : X, x ∉ U → ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ f : Γ(X, V),
      X.basicOpen f = V ⊓ U ∧
        ((Ideal.Quotient.mk (Ideal.span {f})).comp
          (structureMap p V)).IsStandardSmoothOfRelativeDimension d) :
    SmoothOfRelativeDimension d (closedComplementι U ≫ p) := by
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  change SmoothOfRelativeDimension d (I.subschemeι ≫ p)
  constructor
  intro y
  have hy : I.subschemeι y ∉ U := by
    have : closedComplementι U y ∈ Set.range (closedComplementι U) := ⟨y, rfl⟩
    rwa [range_closedComplementι] at this
  obtain ⟨V, hV, hxV, f, hf, hsm⟩ := h _ hy
  let V' : X.affineOpens := ⟨V, hV⟩
  refine ⟨⊤, isAffineOpen_top _, I.subschemeι ⁻¹ᵁ V, hV.preimage _, hxV,
    (le_preimage_top _ _), ?_⟩
  have hred : IsReduced (Γ(X, V) ⧸ Ideal.span {f}) := by
    let := ((Ideal.Quotient.mk (Ideal.span {f})).comp (structureMap p V)).toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension d k (Γ(X, V) ⧸ Ideal.span {f}) := hsm
    have : Algebra.IsStandardSmooth k (Γ(X, V) ⧸ Ideal.span {f}) :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
    exact Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_of_domain k _
  have hrad : (Ideal.span {f}).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hred
  have hker : RingHom.ker (I.subschemeι.app V).hom = Ideal.span {f} := by
    rw [I.ker_subschemeι_app V', vanishingIdeal_ideal_eq_radical U V' f hf, hrad.radical]
  let E : Γ(X, V) ⧸ Ideal.span {f} ≃+* Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (I.subschemeι_app_surjective V'))
  have key := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).left _ E hsm
  have key2 := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).right _
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv key
  convert key2 using 1
  have hcomp : (I.subschemeι ≫ p).appLE ⊤ (I.subschemeι ⁻¹ᵁ V)
      (le_preimage_top _ _) =
      p.appLE ⊤ V (le_preimage_top p V) ≫ I.subschemeι.app V := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hE : ∀ a, E (Ideal.Quotient.mk _ a) = (I.subschemeι.app V).hom a := fun a ↦ rfl
  rw [hcomp]
  ext a
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, structureMap, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hE]
  have hinv : (Scheme.ΓSpecIso (.of k)).inv.hom ((Scheme.ΓSpecIso (.of k)).hom.hom a) = a := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  rw [show (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv a =
    (Scheme.ΓSpecIso (.of k)).hom.hom a from rfl, hinv]

/-- Transfer of standard smoothness of `A_g ⧸ (h)`, for `A` the functions on an affine
open `T`, to the functions on the principal open `D(g)` modulo the restriction of `h`. -/
lemma isStandardSmooth_basicOpen_quotient {T : X.Opens} (hT : IsAffineOpen T)
    (g h : Γ(X, T)) (d : ℕ)
    (H : ((Ideal.Quotient.mk (Ideal.span {algebraMap Γ(X, T) (Localization.Away g) h})).comp
      ((algebraMap Γ(X, T) (Localization.Away g)).comp
        (structureMap p T))).IsStandardSmoothOfRelativeDimension d) :
    ((Ideal.Quotient.mk (Ideal.span {X.presheaf.map (homOfLE (X.basicOpen_le g)).op h})).comp
      (structureMap p (X.basicOpen g))).IsStandardSmoothOfRelativeDimension d := by
  have := hT.isLocalization_basicOpen g
  let φ : Localization.Away g ≃ₐ[Γ(X, T)] Γ(X, X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  have hφ : ∀ a : Γ(X, T), φ (algebraMap _ _ a) = X.presheaf.map (homOfLE (X.basicOpen_le g)).op a :=
    fun a ↦ φ.commutes a
  have hJ : Ideal.span {X.presheaf.map (homOfLE (X.basicOpen_le g)).op h} =
      (Ideal.span {algebraMap Γ(X, T) (Localization.Away g) h}).map (φ : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact (hφ h).symm
  let Ψ := Ideal.quotientEquiv _ _ (φ : Localization.Away g ≃+* Γ(X, X.basicOpen g)) hJ
  have key := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).left _ Ψ H
  convert key using 1
  ext c
  change _ = Ideal.Quotient.mk _ (φ (algebraMap _ _ (structureMap p T c)))
  rw [hφ, structureMap_res]
  rfl

/-- A function on an affine open lies in the prime ideal of a point exactly when the point
is outside its basic open. -/
lemma mem_primeIdealOf_iff {T : X.Opens} (hT : IsAffineOpen T) (x : T) (f : Γ(X, T)) :
    f ∈ (hT.primeIdealOf x).asIdeal ↔ (x : X) ∉ X.basicOpen f := by
  have h1 : hT.fromSpec (hT.primeIdealOf x) ∈ X.basicOpen f ↔
      hT.primeIdealOf x ∈ PrimeSpectrum.basicOpen f := by
    rw [← hT.fromSpec_preimage_basicOpen]
    rfl
  rw [hT.fromSpec_primeIdealOf] at h1
  rw [h1, PrimeSpectrum.mem_basicOpen, not_not]

/-- The first-order jets `(c j, d c j)` of a family of functions span `A × Ω[A⁄k]`, for the
`k`-algebra structure on `A` given by `φ`. -/
def JetsSpan {A : Type u} [CommRing A] (φ : k →+* A) {ι : Type*} (c : ι → A) : Prop :=
  letI := φ.toAlgebra
  Submodule.span A (Set.range fun j ↦ (c j, KaehlerDifferential.D k A (c j))) = ⊤

/-- If `1` and a set of algebra generators occur among the functions `c j`, their jets span
`A × Ω[A⁄k]`. -/
lemma span_jets_eq_top {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*}
    (c : ι → A) (G : Set A) (hG : Algebra.adjoin R G = ⊤) (h1 : ∃ j, c j = 1)
    (hc : ∀ g ∈ G, ∃ j, c j = g) :
    Submodule.span A (Set.range fun j ↦ (c j, KaehlerDifferential.D R A (c j))) = ⊤ := by
  set S := Submodule.span A (Set.range fun j ↦ (c j, KaehlerDifferential.D R A (c j)))
  have hmem : ∀ j, (c j, KaehlerDifferential.D R A (c j)) ∈ S :=
    fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨j1, hj1⟩ := h1
  have hone : ((1 : A), (0 : Ω[A⁄R])) ∈ S := by
    have := hmem j1
    rwa [hj1, Derivation.map_one_eq_zero] at this
  have hgen : ∀ g ∈ G, ((0 : A), KaehlerDifferential.D R A g) ∈ S := by
    intro g hg
    obtain ⟨j, rfl⟩ := hc g hg
    have := S.sub_mem (hmem j) (S.smul_mem (c j) hone)
    simpa using this
  have hD : ∀ a : A, ((0 : A), KaehlerDifferential.D R A a) ∈ S := by
    intro a
    have ha : a ∈ Algebra.adjoin R G := hG ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap r =>
      rw [Derivation.map_algebraMap]
      exact S.zero_mem
    | add x y _ _ hx hy => simpa using S.add_mem hx hy
    | mul x y _ _ hx hy =>
      have := S.add_mem (S.smul_mem x hy) (S.smul_mem y hx)
      simpa [Derivation.leibniz] using this
  rw [eq_top_iff]
  rintro ⟨a, ω⟩ -
  have hω : ((0 : A), ω) ∈ S := by
    have : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hD a
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => simpa using S.add_mem hx hy
    | smul t x _ hx => simpa using S.smul_mem t hx
  have := S.add_mem (S.smul_mem a hone) hω
  simpa using this

/-- The core of the reduction. Let `M` be a module sheaf on `X`, `b i` finitely many global
sections and `T i ≤ X_{b i}` affine opens covering `X` whose functions are standard smooth
of relative dimension `d + 1` over `k`. Let `σ j` be global sections whose coefficients
`c i j` against `b i` on `T i` have spanning jets for every `i`. Then some `k`-linear
combination `s` of the `σ j` has reduced zero locus smooth of relative dimension `d`
over `k`. -/
theorem exists_smooth_closedComplement [Infinite k]
    (hS1 : Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, u})
    (hS2 : Langlands.RingTheory.JetGeneratingGeneralSectionStatement.{u, u}) (d : ℕ)
    (M : X.Modules) {ι : Type*} [Fintype ι] (b : ι → GlobalSections M) (T : ι → X.Opens)
    (hTb : ∀ i, T i ≤ trivializationOpen M (b i))
    (hcov : ∀ x : X, ∃ i, x ∈ T i) (haff : ∀ i, IsAffineOpen (T i))
    (hsm : ∀ i, (structureMap p (T i)).IsStandardSmoothOfRelativeDimension (d + 1))
    {r : ℕ} (σ : Fin r → GlobalSections M) (c : ∀ i, Fin r → Γ(X, T i))
    (hc : ∀ i j, c i j • sectionRes M (b i) (T i) = sectionRes M (σ j) (T i))
    (hspan : ∀ i, JetsSpan (structureMap p (T i)) (c i)) :
    ∃ s : GlobalSections M,
      SmoothOfRelativeDimension d (closedComplementι (trivializationOpen M s) ≫ p) := by
  classical
  have hP : ∀ i, ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      ∀ v : Fin r → k, MvPolynomial.eval v P ≠ 0 →
        ∀ (q : Ideal Γ(X, T i)) [q.IsPrime],
          ∑ j, structureMap p (T i) (v j) * c i j ∈ q →
          letI := (structureMap p (T i)).toAlgebra
          (1 : q.ResidueField) ⊗ₜ[Γ(X, T i)] KaehlerDifferential.D k Γ(X, T i)
            (∑ j, structureMap p (T i) (v j) * c i j) ≠ 0 := by
    intro i
    let := (structureMap p (T i)).toAlgebra
    exact hS2 k Γ(X, T i) (d + 1) r (hsm i) (c i) (hspan i)
  choose P hP0 hPv using hP
  obtain ⟨v, hv⟩ : ∃ v : Fin r → k, MvPolynomial.eval v (∏ i, P i) ≠ 0 := by
    by_contra! H
    have : (∏ i, P i) = 0 := MvPolynomial.funext fun v ↦ by simpa using H v
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP0 i) this
  have hvi : ∀ i, MvPolynomial.eval v (P i) ≠ 0 := by
    intro i
    rw [map_prod] at hv
    exact (Finset.prod_ne_zero_iff.mp hv) i (Finset.mem_univ i)
  let s : GlobalSections M := ∑ j, structureMap p ⊤ (v j) • σ j
  let h : ∀ i, Γ(X, T i) := fun i ↦ ∑ j, structureMap p (T i) (v j) * c i j
  have hh : ∀ i, h i • sectionRes M (b i) (T i) = sectionRes M s (T i) := by
    intro i
    simp only [h, s, sectionRes, map_sum, Scheme.Modules.map_smul, Finset.sum_smul, mul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [structureMap_res]
    congr 1
    exact hc i j
  refine ⟨s, smoothOfRelativeDimension_closedComplementι p _ d fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  have hbo : X.basicOpen (h i) = T i ⊓ trivializationOpen M s :=
    basicOpen_coeff_eq (hTb i) (hh i)
  let q := ((haff i).primeIdealOf ⟨x, hi⟩).asIdeal
  have hq : h i ∈ q := by
    rw [mem_primeIdealOf_iff, hbo]
    exact fun H ↦ hx H.2
  have hdh := hPv i v (hvi i) q hq
  let := (structureMap p (T i)).toAlgebra
  obtain ⟨g, hg, hstd⟩ := hS1 k Γ(X, T i) d (hsm i) (h i) q hq hdh
  have H : ((Ideal.Quotient.mk (Ideal.span {algebraMap Γ(X, T i) (Localization.Away g) (h i)})).comp
      ((algebraMap Γ(X, T i) (Localization.Away g)).comp
        (structureMap p (T i)))).IsStandardSmoothOfRelativeDimension d := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hstd
    exact hstd
  refine ⟨X.basicOpen g, (haff i).basicOpen g, ?_,
    X.presheaf.map (homOfLE (X.basicOpen_le g)).op (h i), ?_,
    isStandardSmooth_basicOpen_quotient p (haff i) g (h i) d H⟩
  · by_contra H'
    exact hg ((mem_primeIdealOf_iff (haff i) ⟨x, hi⟩ g).mpr H')
  · rw [Scheme.basicOpen_res, hbo, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le g)]

/-- Standard smoothness of the structure map passes to principal opens of an affine open. -/
lemma isStandardSmooth_basicOpen {V : X.Opens} (hV : IsAffineOpen V) (t : Γ(X, V)) {n : ℕ}
    (h : (structureMap p V).IsStandardSmoothOfRelativeDimension n) :
    (structureMap p (X.basicOpen t)).IsStandardSmoothOfRelativeDimension n := by
  have := hV.isLocalization_basicOpen t
  have h0 := RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Γ(X, X.basicOpen t)) t
  have key := h0.comp h
  rw [zero_add] at key
  convert key using 1
  ext c
  exact (structureMap_res p (X.basicOpen_le t) c).symm

/-- A `k`-scheme smooth of relative dimension `n` has, around each point, an affine open on
which the structure map is standard smooth of relative dimension `n`. -/
lemma exists_affine_structureMap_isStandardSmooth {n : ℕ} (hp : SmoothOfRelativeDimension n p)
    (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      (structureMap p V).IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, -, V, hV, hxV, e, hstd⟩ := hp.exists_isStandardSmoothOfRelativeDimension x
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [Subsingleton.elim y (p x)]
    exact e hxV
  refine ⟨V, hV, hxV, ?_⟩
  have := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).right _
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hstd
  exact this

/-- Standard smooth charts: each point lies in an affine generation open of a section of a
positive power of an ample line bundle, on which the structure map is standard smooth of
relative dimension `n`. -/
lemma exists_smooth_chart {n : ℕ} (hp : SmoothOfRelativeDimension n p) {L : LineBundle X}
    (hL : L.IsAmple) (x : X) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ σ : L.powSections m, x ∈ L.sectionOpen σ ∧
      IsAffineOpen (L.sectionOpen σ) ∧
      (structureMap p (L.sectionOpen σ)).IsStandardSmoothOfRelativeDimension n := by
  have : CompactSpace X := hL.compactSpace
  have : QuasiSeparatedSpace X := hL.quasiSeparatedSpace
  obtain ⟨V, hV, hxV, hsmV⟩ := exists_affine_structureMap_isStandardSmooth p hp x
  obtain ⟨m, hm, σ, hxσ, hσ⟩ := hL.exists_section x
  obtain ⟨f, t, hft, hxf⟩ := exists_basicOpen_le_affine_inter hσ hV x ⟨hxσ, hxV⟩
  let M : LineBundle X := ⟨tensorPow L.obj m, tensorPow_isLocallyFreeRankOne X L m⟩
  obtain ⟨m', hm', τ, hτ⟩ := principalGenerationOpenLift X M σ f
  let e := tensorPowMulIso L.obj m m'
  have hOpen : L.sectionOpen (e.hom.app ⊤ τ) = X.basicOpen t :=
    ((trivializationOpen_mapIso e τ).trans hτ).trans hft
  refine ⟨m * m', by simpa using Nat.mul_le_mul hm hm', e.hom.app ⊤ τ, ?_, ?_, ?_⟩ <;>
    rw [hOpen]
  · exact hft ▸ hxf
  · exact hV.basicOpen t
  · exact isStandardSmooth_basicOpen p hV t hsmV

/-- Finitely many standard smooth charts, generation opens of sections of one positive power
of an ample line bundle, cover a quasi-compact `k`-scheme smooth of relative dimension `n`. -/
lemma exists_smooth_cover {n : ℕ} (hp : SmoothOfRelativeDimension n p) {L : LineBundle X}
    (hL : L.IsAmple) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (ι : Type u) (_ : Fintype ι) (σ : ι → L.powSections m),
      (∀ x, ∃ i, x ∈ L.sectionOpen (σ i)) ∧ (∀ i, IsAffineOpen (L.sectionOpen (σ i))) ∧
      ∀ i, (structureMap p (L.sectionOpen (σ i))).IsStandardSmoothOfRelativeDimension n := by
  classical
  have : CompactSpace X := hL.compactSpace
  choose m hm σ hx haff hsm using exists_smooth_chart p hp hL
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (L.sectionOpen (σ x) : Set X))
    (fun x ↦ (L.sectionOpen (σ x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨m', hm', S, hS⟩ :=
    exists_common_degree L (fun i : t ↦ m i) (fun i ↦ hm i) (fun i ↦ σ i)
  refine ⟨m', hm', t, inferInstance, S, fun x ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hx' := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨j, hj, hxj⟩ := hx'
    exact ⟨⟨j, hj⟩, by rw [hS]; exact hxj⟩
  · rw [hS]
    exact haff i
  · rw [hS]
    exact hsm i

/-- A section of a positive power of an ample line bundle with smooth reduced zero locus. -/
theorem exists_section_smooth_closedComplement [Infinite k]
    (hS1 : Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, u})
    (hS2 : Langlands.RingTheory.JetGeneratingGeneralSectionStatement.{u, u}) (d : ℕ)
    (hp : SmoothOfRelativeDimension (d + 1) p) {L : LineBundle X} (hL : L.IsAmple) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (s : L.powSections n),
      SmoothOfRelativeDimension d (closedComplementι (L.sectionOpen s) ≫ p) := by
  classical
  have : CompactSpace X := hL.compactSpace
  have : QuasiSeparatedSpace X := hL.quasiSeparatedSpace
  obtain ⟨m, hm, ι, _, σ, hcov, haff, hsm⟩ := exists_smooth_cover p hp hL
  let L' : LineBundle X := ⟨tensorPow L.obj m, tensorPow_isLocallyFreeRankOne X L m⟩
  let T : ι → X.Opens := fun i ↦ trivializationOpen L'.obj (σ i)
  have hG : ∀ i, ∃ G : Finset Γ(X, T i),
      letI := (structureMap p (T i)).toAlgebra
      Algebra.adjoin k (G : Set Γ(X, T i)) = ⊤ := by
    intro i
    let := (structureMap p (T i)).toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension (d + 1) k Γ(X, T i) := hsm i
    have : Algebra.IsStandardSmooth k Γ(X, T i) :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (d + 1)
    exact (inferInstance : Algebra.FiniteType k Γ(X, T i)).out
  choose G hG using hG
  have hclear : ∀ i (g : G i), ∃ (m₀ : ℕ) (a₀ : GlobalSections (tensorPow L'.obj m₀)),
      (tensorPow L'.obj m₀).presheaf.map (homOfLE (le_top : T i ≤ ⊤)).op a₀ =
        g.1 • (tensorPow L'.obj m₀).presheaf.map (homOfLE (le_top : T i ≤ ⊤)).op
          (sectionPow L'.obj (σ i) m₀) :=
    fun i g ↦ lineBundleSectionClearing X L' (σ i) g.1
  choose m₀ a₀ ha₀ using hclear
  let e : ℕ := 1 + Finset.univ.sup (fun q : Σ i, G i ↦ m₀ q.1 q.2)
  have he : ∀ i g, m₀ i g ≤ e := fun i g ↦ by
    have := Finset.le_sup (f := fun q : Σ i, G i ↦ m₀ q.1 q.2) (Finset.mem_univ ⟨i, g⟩)
    simp only at this
    omega
  have hepos : 0 < e := by omega
  have hraise : ∀ i (g : G i), ∃ a : GlobalSections (tensorPow L'.obj e),
      sectionRes (tensorPow L'.obj e) a (T i) =
        g.1 • sectionRes (tensorPow L'.obj e) (sectionPow L'.obj (σ i) e) (T i) :=
    fun i g ↦ exists_clear_of_le L'.obj (σ i) (T i) g.1 (m₀ i g) (a₀ i g) (ha₀ i g) e (he i g)
  choose a ha using hraise
  let M := tensorPow L'.obj e
  let b : ι → GlobalSections M := fun i ↦ sectionPow L'.obj (σ i) e
  have hb : ∀ i, trivializationOpen M (b i) = T i :=
    fun i ↦ trivializationOpen_sectionPow L' (σ i) hepos
  let J := Σ i, Option (G i)
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let σ0 : J → GlobalSections M := fun q ↦ match q with
    | ⟨i, none⟩ => b i
    | ⟨i, some g⟩ => a i g
  let τ : Fin (Fintype.card J) → GlobalSections M := fun t ↦ σ0 (eJ.symm t)
  have hcoef : ∀ i j, ∃ c : Γ(X, T i), c • sectionRes M (b i) (T i) = sectionRes M (τ j) (T i) :=
    fun i j ↦ exists_smul_sectionRes_eq (hb i).ge _
  choose c hc using hcoef
  have hspan : ∀ i, JetsSpan (structureMap p (T i)) (c i) := by
    intro i
    let := (structureMap p (T i)).toAlgebra
    refine span_jets_eq_top (c i) (G i) (hG i) ⟨eJ ⟨i, none⟩, ?_⟩ fun g hg ↦
      ⟨eJ ⟨i, some ⟨g, hg⟩⟩, ?_⟩
    · apply smul_sectionRes_injective (hb i).ge
      rw [hc, one_smul]
      simp only [τ, Equiv.symm_apply_apply, σ0]
    · apply smul_sectionRes_injective (hb i).ge
      rw [hc]
      simp only [τ, Equiv.symm_apply_apply, σ0]
      exact ha i ⟨g, hg⟩
  obtain ⟨s, hs⟩ := exists_smooth_closedComplement p hS1 hS2 d M b T (fun i ↦ (hb i).ge)
    hcov haff hsm τ c hc hspan
  let E := tensorPowMulIso L.obj m e
  refine ⟨m * e, by simpa using Nat.mul_le_mul hm hepos, E.hom.app ⊤ s, ?_⟩
  have hO : L.sectionOpen (E.hom.app ⊤ s) = trivializationOpen M s := trivializationOpen_mapIso E s
  rw [hO]
  exact hs

/-- Bertini's theorem over an infinite field follows from the Jacobian criterion for a
hypersurface and the general-section statement for jet-generating functions. -/
theorem infiniteFieldBertiniSmoothSection_of_jacobian_of_jets
    (hS1 : Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, u})
    (hS2 : Langlands.RingTheory.JetGeneratingGeneralSectionStatement.{u, u}) :
    InfiniteFieldBertiniSmoothSectionStatement.{u} := by
  intro k _ _ X p d hp _ L hL
  obtain ⟨n, hn, s, hs⟩ := exists_section_smooth_closedComplement p hS1 hS2 d hp hL
  exact ⟨n, hn, s, closedComplement (L.sectionOpen s), closedComplementι _, inferInstance,
    range_closedComplementι _, hs⟩

end Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertini

namespace Langlands.AlgebraicGeometry.Picard

/-- The reduction of Bertini's theorem over an infinite field to the two algebra
statements. -/
theorem infiniteFieldBertiniSmoothSectionReduction :
    InfiniteFieldBertiniSmoothSectionReductionStatement.{u} :=
  InfiniteFieldBertini.infiniteFieldBertiniSmoothSection_of_jacobian_of_jets

end Langlands.AlgebraicGeometry.Picard
