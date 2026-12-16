import Langlands.Ngo.Hitchin.JetInterpolation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-! # Formal coordinates at rational points of smooth curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

variable {K : Type u} [Field K]

section Rings

open PowerSeries

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Lift a point of an étale chart along a prescribed power series arc in its base. -/
private lemma liftPoint (j : B →+* A) (hj : j.Etale) (b : A →+* K)
    (d : B →+* PowerSeries K) (hd : constantCoeff.comp d = b.comp j) :
    ∃ g : A →+* PowerSeries K, g.comp j = d ∧ constantCoeff.comp g = b := by
  let := j.toAlgebra
  let := d.toAlgebra
  have : Algebra.Etale B A := hj.toAlgebra
  let I : Ideal (PowerSeries K) := Ideal.span {X}
  let f : A →ₐ[B] (PowerSeries K ⧸ I) :=
    { toRingHom := (Ideal.Quotient.mk I).comp (C.comp b)
      commutes' := fun r => by
        change Ideal.Quotient.mk I (C (b (j r))) = Ideal.Quotient.mk I (d r)
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff,
          map_sub, constantCoeff_C, sub_eq_zero]
        exact DFunLike.congr_fun hd.symm r }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom, RingHom.ext g.commutes, RingHom.ext fun a => ?_⟩
  have he : Ideal.Quotient.mk I (g a) = Ideal.Quotient.mk I (C (b a)) :=
    DFunLike.congr_fun hg a
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub,
    constantCoeff_C, sub_eq_zero] at he
  exact he

/-- In relative dimension one we can prescribe the image of a centred coordinate to be `X`. -/
private lemma existsCoordinateMap (a : K →+* A) (ha : a.IsStandardSmoothOfRelativeDimension 1)
    (b : A →+* K) (hb : b.comp a = RingHom.id K) :
    ∃ g : A →+* PowerSeries K, g.comp a = C ∧ constantCoeff.comp g = b ∧
      ∃ z, g z = X := by
  obtain ⟨j, hj, hj'⟩ := ha.exists_etale_mvPolynomial
  let d : MvPolynomial (Fin 1) K →+* PowerSeries K :=
    MvPolynomial.eval₂Hom C (fun i => X + C (b (j (MvPolynomial.X i))))
  have hd : constantCoeff.comp d = b.comp j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, show j (MvPolynomial.C r) = a r from
        DFunLike.congr_fun hj r, show b (a r) = r from DFunLike.congr_fun hb r]
      simp [d]
    · intro i
      simp [d]
  obtain ⟨g, hg, hg'⟩ := liftPoint j hj' b d hd
  have hc : g.comp a = C := by
    rw [← hj, ← RingHom.comp_assoc, hg]
    ext r
    simp [d]
  refine ⟨g, hc, hg', j (MvPolynomial.X 0) - a (b (j (MvPolynomial.X 0))), ?_⟩
  rw [map_sub, ← RingHom.comp_apply, hg, ← RingHom.comp_apply, hc]
  simp [d]

/-- Successive division by `X` gives surjectivity at every finite order. -/
private lemma surjectiveTruncation (a : K →+* A) (g : A →+* PowerSeries K)
    (hc : g.comp a = C) (z : A) (hz : g z = X) (m : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {X ^ m})).comp g) := by
  have approx (n : ℕ) (y : PowerSeries K) : ∃ w, X ^ n ∣ g w - y := by
    induction n generalizing y with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      have h : X ∣ y - C (constantCoeff y) := by rw [X_dvd_iff]; simp
      obtain ⟨y', hy'⟩ := h
      obtain ⟨w, hw⟩ := ih y'
      refine ⟨a (constantCoeff y) + z * w, ?_⟩
      rw [map_add, map_mul, hz, ← RingHom.comp_apply, hc, pow_succ',
        show C (constantCoeff y) + X * g w - y = X * (g w - y') by
          rw [mul_sub, ← hy']; abel]
      exact mul_dvd_mul_left X hw
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨w, hw⟩ := approx m y
  exact ⟨w, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hw)⟩

end Rings

section Schemes

variable {Y : Scheme.{u}}

open PowerSeries in
/-- At positive length the range of the truncation is the range of its centre.
At length zero it is empty. -/
private lemma closedRangeTruncation (δ : Spec (CommRingCat.of (PowerSeries K)) ⟶ Y)
    (h : IsClosedImmersion (Spec.map (CommRingCat.ofHom constantCoeff) ≫ δ)) (m : ℕ) :
    IsClosed (Set.range (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K) ^ m}))) ≫ δ)) := by
  let δ' : PrimeSpectrum (PowerSeries K) → Y := δ
  have hc := (Spec.map (CommRingCat.ofHom constantCoeff) ≫ δ).isClosedEmbedding.isClosed_range
  change IsClosed (Set.range (δ' ∘ PrimeSpectrum.comap (constantCoeff (R := K)))) at hc
  have hk : RingHom.ker (constantCoeff (R := K)) = Ideal.span {X} := by
    ext y
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
  rw [Set.range_comp, range_comap_of_surjective _ _ constantCoeff_surj,
    hk, PrimeSpectrum.zeroLocus_span] at hc
  change IsClosed (Set.range (δ' ∘ PrimeSpectrum.comap
    (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K) ^ m}))))
  rw [Set.range_comp, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
  by_cases hm : m = 0
  · rw [hm, pow_zero, PrimeSpectrum.zeroLocus_singleton_one, Set.image_empty]
    exact isClosed_empty
  · rw [PrimeSpectrum.zeroLocus_singleton_pow _ _ (Nat.pos_of_ne_zero hm)]
    exact hc

/-- Take a standard smooth chart around a rational point, with both maps on rings. -/
private lemma existsChart (f : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 f]
    (s : Spec (CommRingCat.of K) ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    ∃ (A : CommRingCat.{u}) (v : Spec A ⟶ Y) (_ : IsOpenImmersion v)
      (a : K →+* A) (b : A →+* K), a.IsStandardSmoothOfRelativeDimension 1 ∧
      b.comp a = RingHom.id K ∧ v ≫ f = Spec.map (CommRingCat.ofHom a) ∧
      Spec.map (CommRingCat.ofHom b) ≫ v = s := by
  obtain ⟨U, hU, V, hV, hVmem, i, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f)
      (s default)
  have htop : U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [Subsingleton.elim x (f (s default))]
    exact i hVmem
  subst U
  let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V i
  have ha : a.hom.IsStandardSmoothOfRelativeDimension 1 :=
    h.comp (.equiv (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
  have hv : hV.fromSpec ≫ f = Spec.map a := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV i, IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have hsub : Set.range s ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact hVmem
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec s hsub)
  have hb' : Spec.map b ≫ hV.fromSpec = s := by rw [hb, IsOpenImmersion.lift_fac]
  have hab : a ≫ b = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hv, ← Category.assoc, hb', hs, Spec.map_id]
  exact ⟨_, hV.fromSpec, inferInstance, a.hom, b.hom, ha,
    congrArg CommRingCat.Hom.hom hab, hv, hb'⟩

open PowerSeries in
/-- A section through a smooth curve over a field extends to a parametrized disc
whose truncations are closed immersions, even if the curve is not separated. -/
private lemma existsDisc (f : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 f]
    (s : Spec (CommRingCat.of K) ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    ∃ δ : Spec (CommRingCat.of (PowerSeries K)) ⟶ Y,
      δ ≫ f = Spec.map (CommRingCat.ofHom C) ∧
      Spec.map (CommRingCat.ofHom constantCoeff) ≫ δ = s ∧
      ∀ m : ℕ, IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K) ^ m}))) ≫ δ) := by
  obtain ⟨A, v, hv, a, b, ha, hb, hvf, hbv⟩ := existsChart f s hs
  obtain ⟨g, hc, hg, z, hz⟩ := existsCoordinateMap a ha b hb
  let δ := Spec.map (CommRingCat.ofHom g) ≫ v
  have hδ : Spec.map (CommRingCat.ofHom constantCoeff) ≫ δ = s := by
    dsimp only [δ]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hg, hbv]
  refine ⟨δ, ?_, hδ, fun m => ?_⟩
  · dsimp only [δ]
    rw [Category.assoc, hvf, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
  · have hclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom constantCoeff) ≫ δ) := by
      rw [hδ]
      exact isClosedImmersion_of_comp_eq_id f s hs
    have hpre : IsPreimmersion (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K) ^ m}))) ≫ δ) := by
      dsimp only [δ]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (Ideal.span {X ^ m})).comp g))) :=
        IsClosedImmersion.spec_of_surjective _ (surjectiveTruncation a g hc z hz m)
      infer_instance
    exact IsClosedImmersion.of_isPreimmersion _ (closedRangeTruncation δ hclosed m)

end Schemes

/-- Every rational point of a smooth curve after base change admits a formal coordinate disc. -/
theorem smoothCurveFormalDisc : SmoothCurveFormalDiscStatement.{u} := by
  intro k _ X _ K _ t x hx
  let s : Spec (CommRingCat.of K) ⟶ (family X (Over.mk t)).left :=
    pullback.lift (𝟙 _) x ((Category.id_comp t).trans hx.symm)
  have hs : s ≫ projection X (Over.mk t) = 𝟙 _ := pullback.lift_fst _ _ _
  obtain ⟨δ, hδ, hcentre, hclosed⟩ := existsDisc (projection X (Over.mk t)) s hs
  refine ⟨⟨δ, hδ, hclosed⟩, ?_⟩
  change _ ≫ δ ≫ (family X (Over.mk t)).hom = x
  rw [← Category.assoc, hcentre]
  exact pullback.lift_snd _ _ _

end Langlands.Ngo.Hitchin
