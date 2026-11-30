import Langlands.AlgebraicGeometry.Picard.ClosedImmersionPullbackAmpleProof
import Langlands.AlgebraicGeometry.Picard.AmpleTrivialQuasiAffineProof
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Finite image of a proper scheme on which an ample bundle becomes trivial

Let `W` be proper over a field `K`, let `c : W ⟶ X` be any morphism of schemes and let `L`
be an ample line bundle on `X`. If `c^*L` is isomorphic to the structure sheaf of `W`, then
the image of `c` is a finite set of points.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial

namespace Langlands.AlgebraicGeometry.Picard

namespace AmplePullbackTrivialFiniteImage

/-- A global function that is integral over a field, through some ring map from the field,
has a closed basic open. -/
lemma isClosed_basicOpen_of_isIntegralElem {K : Type u} [Field K] {Y : Scheme.{u}}
    (φ : K →+* Γ(Y, ⊤)) (t : Γ(Y, ⊤)) (ht : φ.IsIntegralElem t) :
    IsClosed (Y.basicOpen t : Set Y) := by
  obtain ⟨P, hPm, hPt⟩ := ht
  have hP0 : P ≠ 0 := hPm.ne_zero
  set r := P.rootMultiplicity 0
  set Q := P /ₘ (Polynomial.X - C 0) ^ r
  have hPQ : (Polynomial.X - C 0) ^ r * Q = P := pow_mul_divByMonic_rootMultiplicity_eq P 0
  have hQ0 : Q.eval 0 ≠ 0 := by
    simpa [Q] using eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : K) hP0
  set q := Q.eval₂ φ t with hqdef
  have hq : t ^ r * q = 0 := by
    rw [← hPt, ← hPQ, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_zero,
      sub_zero]
  have hqdecomp : q = Q.divX.eval₂ φ t * t + φ (Q.coeff 0) := by
    conv_lhs => rw [hqdef, ← Polynomial.divX_mul_X_add Q]
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
  have hc : IsUnit (φ (Q.coeff 0)) := by
    refine IsUnit.map φ (isUnit_iff_ne_zero.mpr ?_)
    rwa [coeff_zero_eq_eval_zero]
  have hcov : ∀ x : Y, x ∈ Y.basicOpen t ∨ x ∈ Y.basicOpen q := by
    intro x
    rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top]
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    set g := (Y.presheaf.germ ⊤ x trivial).hom
    have hu : IsUnit (g (φ (Q.coeff 0))) := hc.map g
    have hmem : g (φ (Q.coeff 0)) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk x) := by
      have he : g (φ (Q.coeff 0)) = g q - g (Q.divX.eval₂ φ t) * g t := by
        rw [hqdecomp, map_add, map_mul]
        ring
      rw [he]
      exact Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr h2)
        (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr h1))
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu
  have hdisj : ∀ x : Y, x ∈ Y.basicOpen t → x ∈ Y.basicOpen q → False := by
    intro x h1 h2
    have hpow : x ∈ Y.basicOpen (t ^ r) := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · rw [hr, pow_zero, Scheme.basicOpen_of_isUnit _ isUnit_one]
        trivial
      · rw [Y.basicOpen_pow t hr]
        exact h1
    have : x ∈ Y.basicOpen (t ^ r * q) := by
      rw [Scheme.basicOpen_mul]
      exact ⟨hpow, h2⟩
    rw [hq, Scheme.basicOpen_zero] at this
    exact this
  have hset : (Y.basicOpen t : Set Y) = (Y.basicOpen q : Set Y)ᶜ := by
    ext x
    constructor
    · exact fun h1 h2 ↦ hdisj x h1 h2
    · exact fun h ↦ (hcov x).resolve_right h
  rw [hset]
  exact (Y.basicOpen q).isOpen.isClosed_compl

/-- Global functions of a scheme universally closed over a field are integral over the
field. -/
lemma isIntegral_globalSections {K : Type u} [Field K] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of K)) [UniversallyClosed p] :
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).IsIntegral :=
  RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2)
    (isIntegral_appTop_of_universallyClosed p)

/-- Every prime ideal of the global functions of a scheme universally closed over a field
is maximal. -/
lemma isMaximal_of_isPrime {K : Type u} [Field K] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of K)) [UniversallyClosed p] (I : Ideal Γ(W, ⊤))
    [I.IsPrime] : I.IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (isIntegral_globalSections p) I ?_
  have : (I.comap (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)) = ⊥ :=
    Ideal.eq_bot_of_prime _
  rw [this]
  exact Ideal.bot_isMaximal

/-- If an open subscheme `V` has global functions whose prime ideals are all maximal and a
morphism maps `V` into an affine open, then two points of `V`, one specializing to the
other, have the same image. -/
lemma image_eq_of_specializes {W X : Scheme.{u}} (V : W.Opens)
    (hV : ∀ I : Ideal Γ(V.toScheme, ⊤), I.IsPrime → I.IsMaximal)
    (c : W ⟶ X) (U : X.Opens) (hU : IsAffineOpen U) (hVU : V ≤ c ⁻¹ᵁ U)
    {a b : W} (ha : a ∈ V) (hb : b ∈ V) (hab : a ⤳ b) : c a = c b := by
  have : IsAffine U.toScheme := hU
  set c' := c.resLE U V hVU
  have hc' : c' ≫ U.ι = V.ι ≫ c := Scheme.Hom.resLE_comp_ι _ _
  have hpt : ∀ x : V.toScheme, c (V.ι x) = U.ι (c' x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc']
  let a' : V.toScheme := ⟨a, ha⟩
  let b' : V.toScheme := ⟨b, hb⟩
  rw [show c a = U.ι (c' a') from hpt a', show c b = U.ι (c' b') from hpt b']
  congr 1
  have hsp : a' ⤳ b' := V.ι.isOpenEmbedding.isInducing.specializes_iff.mp (by exact hab)
  have hsp' := hsp.map (V.toScheme.toSpecΓ).continuous
  have heq : V.toScheme.toSpecΓ a' = V.toScheme.toSpecΓ b' := by
    have hle : (V.toScheme.toSpecΓ a').asIdeal ≤ (V.toScheme.toSpecΓ b').asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr hsp'
    have hmax := hV _ (V.toScheme.toSpecΓ a').isPrime
    exact PrimeSpectrum.ext (hmax.eq_of_le (V.toScheme.toSpecΓ b').isPrime.ne_top hle)
  have hinj : Function.Injective U.toScheme.toSpecΓ :=
    (U.toScheme.isoSpec.hom).isOpenEmbedding.injective
  apply hinj
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, heq]

end AmplePullbackTrivialFiniteImage

open AmplePullbackTrivialFiniteImage Langlands.SchemeModule Langlands.Scheme.Modules

/-- Let `W` be proper over a field and `c : W ⟶ X` a morphism of schemes. If an ample line
bundle on `X` pulls back along `c` to a bundle isomorphic to the structure sheaf of `W`,
then the image of `c` is finite. -/
theorem finite_range_of_ample_pullback_trivial {K : Type u} [Field K] {W X : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of K)) [IsProper p] (c : W ⟶ X) (L : LineBundle X)
    (hL : L.IsAmple)
    (e : ((LineBundle.pullback c).obj L).obj ≅ SheafOfModules.unit W.ringCatSheaf) :
    (Set.range c).Finite := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace W := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : IsNoetherian W := ⟨⟩
  -- Every point has the same image as the generic point of an irreducible component.
  have key : ∀ (η w : W), η ⤳ w → c η = c w := by
    intro η w hηw
    obtain ⟨n, -, s, hw, ha⟩ := hL.exists_section (c w)
    let φ : tensorPow ((LineBundle.pullback c).obj L).obj n ≅ structureModule W :=
      tensorPowIso e n ≪≫ tensorPowStructureSheafIso W n
    set t : Γ(W, ⊤) := φ.hom.app ⊤ (L.pullbackPowSection c s)
    have hV : W.basicOpen t = c ⁻¹ᵁ L.sectionOpen s := by
      rw [← LineBundle.sectionOpen_pullbackPowSection, ← trivializationOpen_structureModule,
        trivializationOpen_mapIso]
    have hwV : w ∈ W.basicOpen t := by
      rw [hV]
      exact hw
    have hηV : η ∈ W.basicOpen t := hηw.mem_open (W.basicOpen t).isOpen hwV
    have hclosed : IsClosed (W.basicOpen t : Set W) :=
      isClosed_basicOpen_of_isIntegralElem _ t (isIntegral_globalSections p t)
    have : IsClosedImmersion (W.basicOpen t).ι := by
      apply IsClosedImmersion.of_isPreimmersion
      rw [Scheme.Opens.range_ι]
      exact hclosed
    exact image_eq_of_specializes (W.basicOpen t)
      (fun I hI ↦ isMaximal_of_isPrime ((W.basicOpen t).ι ≫ p) I) c (L.sectionOpen s) ha
      hV.le hηV hwV hηw
  have hcomp := NoetherianSpace.finite_irreducibleComponents (α := W)
  have hsub : Set.range c ⊆ ⋃ Z ∈ irreducibleComponents W, c '' Z := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨Z, hZ, hwZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {w}
      isIrreducible_singleton
    exact Set.mem_biUnion hZ ⟨w, hwZ rfl, rfl⟩
  refine Set.Finite.subset (hcomp.biUnion fun Z hZ ↦ ?_) hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1
    (isClosed_of_mem_irreducibleComponents Z hZ)
  refine (Set.finite_singleton (c η)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (key η w (hη.specializes hw)).symm

end Langlands.AlgebraicGeometry.Picard
