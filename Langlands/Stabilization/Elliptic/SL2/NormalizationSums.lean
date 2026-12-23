import Langlands.Stabilization.Elliptic.SL2.NormalizationPointwise
import Langlands.GroupScheme.SpecialLinearSimplyConnected

/-! # Regrouping the regular elliptic sums for SL₂ by traces -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open GroupScheme Global TraceFormula BaseChange
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem cast_adelicClasses_val {z₁ z₂ : GeometricClass F G} (h : z₁ = z₂)
    (a : AdelicClasses F G z₁) :
    (Equiv.cast (congrArg (AdelicClasses F G) h) a).val = a.val := by
  subst h
  rfl

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Comparison of orbital values at chosen adelic representatives of corresponding
classes in two descriptions of the same geometric class. -/
theorem mul_orbitalValue_adelicPoint_cast {dg : Measure (AdelicGroupPoints F G)}
    [dg.IsHaarMeasure] {z₁ z₂ : GeometricClass F G} (h : z₁ = z₂)
    (m₁ : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G z₁))
    (m₂ : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G z₂))
    (hm₂ : CentralizerMeasuresConjugate m₂)
    (s₁ : AdelicRepresentatives F G z₁) (s₂ : AdelicRepresentatives F G z₂)
    (f : AdelicGroupPoints F G → ℂ) (k₁ k₂ : ℂ)
    (hpt : ∀ (y : AdelicGroupPoints F G) (h₁ : y ∈ adelicLocus F G z₁)
      (h₂ : y ∈ adelicLocus F G z₂),
      k₁ * orbitalValue m₁ f ⟨y, h₁⟩ = k₂ * orbitalValue m₂ f ⟨y, h₂⟩)
    (a : AdelicClasses F G z₁) :
    k₁ * orbitalValue m₁ f (adelicPoint F G z₁ s₁ a) =
      k₂ * orbitalValue m₂ f
        (adelicPoint F G z₂ s₂ (Equiv.cast (congrArg (AdelicClasses F G) h) a)) := by
  subst h
  refine (hpt _ (adelicPoint F G z₁ s₁ a).property (adelicPoint F G z₁ s₁ a).property).trans ?_
  congr 1
  apply SL2.NormalizationProof.orbitalValue_eq_of_isConj m₂ hm₂
  change ConjClasses.mk (s₁ a).val = ConjClasses.mk (s₂ a).val
  rw [(s₁ a).property, (s₂ a).property]

/-- Comparison of orbital values at the diagonal images of chosen rational
representatives of corresponding classes. -/
theorem mul_orbitalValue_diagonalPoint_cast {dg : Measure (AdelicGroupPoints F G)}
    [dg.IsHaarMeasure] {z₁ z₂ : GeometricClass F G} (h : z₁ = z₂)
    (m₁ : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G z₁))
    (m₂ : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G z₂))
    (hm₂ : CentralizerMeasuresConjugate m₂)
    (r₁ : RationalRepresentatives F G z₁) (r₂ : RationalRepresentatives F G z₂)
    (f : AdelicGroupPoints F G → ℂ) (k₁ k₂ : ℂ)
    (hpt : ∀ (y : AdelicGroupPoints F G) (h₁ : y ∈ adelicLocus F G z₁)
      (h₂ : y ∈ adelicLocus F G z₂),
      k₁ * orbitalValue m₁ f ⟨y, h₁⟩ = k₂ * orbitalValue m₂ f ⟨y, h₂⟩)
    (c : RationalClasses F G z₁) :
    k₁ * orbitalValue m₁ f (diagonalPoint F G z₁ r₁ c) =
      k₂ * orbitalValue m₂ f
        (diagonalPoint F G z₂ r₂ (Equiv.cast (congrArg (RationalClasses F G) h) c)) := by
  subst h
  refine (hpt _ (diagonalPoint F G z₁ r₁ c).property
    (diagonalPoint F G z₁ r₁ c).property).trans ?_
  congr 1
  apply SL2.NormalizationProof.orbitalValue_eq_of_isConj m₂ hm₂
  change ConjClasses.mk (extendSection F G (Adeles F) (r₁ c).val) =
    ConjClasses.mk (extendSection F G (Adeles F) (r₂ c).val)
  have hc := ConjClasses.mk_eq_mk_iff_isConj.mp ((r₁ c).property.trans (r₂ c).property.symm)
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((extendSection F G (Adeles F)).map_isConj hc)

/-- The orbital value at the diagonal image of a rational representative equals
the value at the adelic representative of its localization. -/
theorem orbitalValue_diagonalPoint_eq {dg : Measure (AdelicGroupPoints F G)}
    [dg.IsHaarMeasure] {z : GeometricClass F G}
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G z))
    (hm : CentralizerMeasuresConjugate m) (r : RationalRepresentatives F G z)
    (s : AdelicRepresentatives F G z) (f : AdelicGroupPoints F G → ℂ)
    (c : RationalClasses F G z) :
    orbitalValue m f (diagonalPoint F G z r c) =
      orbitalValue m f (adelicPoint F G z s (localize F G z c)) := by
  apply SL2.NormalizationProof.orbitalValue_eq_of_isConj m hm
  change ConjClasses.mk (extendSection F G (Adeles F) (r c).val) =
    ConjClasses.mk (s (localize F G z c)).val
  rw [(s _).property]
  exact congrArg (ConjClasses.map (extendSection F G (Adeles F))) (r c).property

end General

namespace SL2

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}

local instance : IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- Localization is injective on the rational classes of every elliptic trace. -/
theorem localize_injective_cl (I : TraceIndex p) (t : EllipticTrace F) :
    Function.Injective (localize F (group F) (I.cl t)) := by
  obtain ⟨⟨E, w⟩, hw⟩ := I.above t
  have hcl : geometric w.val = I.cl t := by rw [← I.cl_spec E w, hw]
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  have hinj := ((determinant F (p E).d).2.2.2 w.val w.property).2.2.1
  rw [hcl] at hinj
  exact hinj

/-- Finiteness of the rational support follows from finiteness of the adelic
support through injectivity of localization. -/
theorem diagonal_support_finite (I : TraceIndex p) (dg : AdelicVolume F (group F))
    (M : OrbitalData I dg) (f : AdelicGroupPoints F (group F) → ℂ)
    (hfin : (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite) :
    (Function.support (fun v : Σ t, RationalClasses F (group F) (I.cl t) =>
      M.diagonal f v.1 v.2)).Finite := by
  have := dg.haar
  have hD : ∀ t c, M.diagonal f t c = M.value f t (localize F (group F) (I.cl t) c) :=
    fun t c => orbitalValue_diagonalPoint_eq (M.measures t) (M.conjugate t) (M.rational t)
      (M.adelic t) f c
  let φ : (Σ t, RationalClasses F (group F) (I.cl t)) →
      Σ t, AdelicClasses F (group F) (I.cl t) :=
    fun v => ⟨v.1, localize F (group F) (I.cl v.1) v.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨t, c⟩ ⟨t', c'⟩ h
    simp only [φ, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    exact Sigma.ext rfl (heq_of_eq (localize_injective_cl I t (eq_of_heq h)))
  refine (hfin.preimage (fun _ _ _ _ h => hφ h)).subset ?_
  rintro ⟨t, c⟩ hv
  change M.value f t (localize F (group F) (I.cl t) c) ≠ 0
  rw [← hD]
  exact hv

/-- The adelic orbital values of a compactly supported test have finite support
over all elliptic traces, by finiteness of regular orbits meeting a compact set. -/
theorem value_support_finite (hO : RegularOrbitFinitenessStatement) (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F))
    (hcl : ∀ t, (InnerIdentification.refl (group F)).image (e t) = I.cl t)
    (dg : AdelicVolume F (group F)) (M : OrbitalData I dg)
    (f : AdelicGroupPoints F (group F) → ℂ) (hf : HasCompactSupport f) :
    (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite := by
  have hred : IsConnectedReductive (group F) :=
    (GroupScheme.SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive
  obtain ⟨-, hC, -⟩ := hO (InnerIdentification.refl (group F)) hred hred
  have hfinC := (hC (tsupport f) hf).1
  let φ : (Σ t, AdelicClasses F (group F) (I.cl t)) →
      (InnerIdentification.refl (group F)).Orbits :=
    fun v => ⟨e v.1, Equiv.cast (congrArg (AdelicClasses F (group F)) (hcl v.1).symm) v.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ h
    simp only [φ, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := e.injective h1
    exact Sigma.ext rfl (heq_of_eq ((Equiv.cast _).injective (eq_of_heq h2)))
  refine (hfinC.preimage (fun _ _ _ _ h => hφ h)).subset ?_
  rintro ⟨t, a⟩ hv
  obtain ⟨g, hg⟩ := NormalizationProof.exists_conj_mem_support (M.measures t) f _ hv
  have hconj : IsConj (adelicPoint F (group F) (I.cl t) (M.adelic t) a).val
      (g⁻¹ * (adelicPoint F (group F) (I.cl t) (M.adelic t) a).val * g) :=
    isConj_iff.mpr ⟨g⁻¹, by simp⟩
  refine ⟨_, subset_tsupport f hg, ?_⟩
  change ConjClasses.mk (g⁻¹ * (adelicPoint F (group F) (I.cl t) (M.adelic t) a).val * g) =
    (Equiv.cast (congrArg (AdelicClasses F (group F)) (hcl t).symm) a).val
  rw [cast_adelicClasses_val (hcl t).symm a, ← (M.adelic t a).property]
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj).symm

/-- The trace-indexed regrouping of the regular elliptic term, the stable orbital
integrals and the normalized orbital integrals, given the pointwise comparison of
the two normalizations and finiteness of the adelic support. -/
theorem sums_of_pointwise (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (hcl : ∀ t, (InnerIdentification.refl (group F)).image (e t) = I.cl t)
    (htau : ∀ t, Coefficient.tauOne (torusAction (e t).rep.a)
      (torusAction_open (e t).rep.a) = 2)
    (m : RegularOrbitalData (InnerIdentification.refl (group F))) (V : TorusVolumes p)
    (M : OrbitalData I m.dg) (f : AdelicGroupPoints F (group F) → ℂ)
    (hfin : (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite)
    (hpt : ∀ t (y : AdelicGroupPoints F (group F))
      (h₁ : y ∈ adelicLocus F (group F) ((InnerIdentification.refl (group F)).image (e t)))
      (h₂ : y ∈ adelicLocus F (group F) (I.cl t)),
      ((m.dt (e t)).covolume : ℂ) * orbitalValue (m.measures (e t)) f ⟨y, h₁⟩ =
        traceVolume I V t * orbitalValue (M.measures t) f ⟨y, h₂⟩) :
    m.regularTerm f = M.elliptic f V ∧
      ∀ t, m.stableOrbital f (e t) = traceVolume I V t * M.stable f t / 2 ∧
        ∀ (h : (InnerIdentification.refl (group F)).image (e t) = I.cl t)
          (a : AdelicClasses F (group F) ((InnerIdentification.refl (group F)).image (e t))),
          m.normalized f (e t) a = traceVolume I V t * M.value f t (relabel h a) / 2 := by
  have := m.dg.haar
  have hnorm : ∀ t (h : (InnerIdentification.refl (group F)).image (e t) = I.cl t) a,
      m.normalized f (e t) a = traceVolume I V t * M.value f t (relabel h a) / 2 := by
    intro t h a
    have hc := mul_orbitalValue_adelicPoint_cast h (m.measures (e t)) (M.measures t)
      (M.conjugate t) (m.adelic (e t)) (M.adelic t) f _ _ (hpt t) a
    unfold RegularOrbitalData.normalized RegularOrbitalData.orbital
    rw [htau t, Rat.cast_ofNat]
    exact congrArg (· / 2) hc
  have hvalt : ∀ t, (Function.support (M.value f t)).Finite := fun t =>
    (hfin.preimage (fun _ _ _ _ h => sigma_mk_injective h)).subset (fun _ ha => ha)
  have hD := diagonal_support_finite I m.dg M f hfin
  have hDt : ∀ t, (Function.support (M.diagonal f t)).Finite := fun t =>
    (hD.preimage (fun _ _ _ _ h => sigma_mk_injective h)).subset (fun _ ha => ha)
  refine ⟨?_, fun t => ⟨?_, hnorm t⟩⟩
  · have hdiag : ∀ t c, m.rationalValue f (e t) c = traceVolume I V t *
        M.diagonal f t (Equiv.cast (congrArg (RationalClasses F (group F)) (hcl t)) c) :=
      fun t c => mul_orbitalValue_diagonalPoint_cast (hcl t) (m.measures (e t)) (M.measures t)
        (M.conjugate t) (m.rational (e t)) (M.rational t) f _ _ (hpt t) c
    have houter : (Function.support
        (fun t => traceVolume I V t * ∑' c, M.diagonal f t c)).Finite := by
      refine (hD.image Sigma.fst).subset ?_
      intro t ht
      by_contra hne
      apply ht
      have h0 : ∀ c, M.diagonal f t c = 0 := fun c => by
        by_contra hc
        exact hne ⟨⟨t, c⟩, hc, rfl⟩
      simp [h0]
    unfold RegularOrbitalData.regularTerm OrbitalData.elliptic
    rw [tsum_eq_finsum houter]
    refine (finsum_comp_equiv e).symm.trans (finsum_congr fun t => ?_)
    calc ∑ᶠ c, m.rationalValue f (e t) c
        = ∑ᶠ c, traceVolume I V t *
            M.diagonal f t (Equiv.cast (congrArg (RationalClasses F (group F)) (hcl t)) c) :=
          finsum_congr (hdiag t)
      _ = ∑ᶠ c, traceVolume I V t * M.diagonal f t c :=
          finsum_comp_equiv (Equiv.cast (congrArg (RationalClasses F (group F)) (hcl t)))
            (f := fun c => traceVolume I V t * M.diagonal f t c)
      _ = traceVolume I V t * ∑' c, M.diagonal f t c := by
          rw [tsum_eq_finsum (hDt t), mul_finsum]
  · unfold RegularOrbitalData.stableOrbital OrbitalData.stable
    calc ∑ᶠ a, m.normalized f (e t) a
        = ∑ᶠ a, traceVolume I V t * M.value f t (relabel (hcl t) a) / 2 :=
          finsum_congr (hnorm t (hcl t))
      _ = ∑ᶠ b, traceVolume I V t * M.value f t b / 2 :=
          finsum_comp_equiv (relabel (hcl t))
            (f := fun b => traceVolume I V t * M.value f t b / 2)
      _ = ∑ᶠ b, traceVolume I V t / 2 * M.value f t b :=
          finsum_congr fun b => by ring
      _ = traceVolume I V t * (∑' b, M.value f t b) / 2 := by
          rw [← mul_finsum, tsum_eq_finsum (hvalt t)]
          ring

open NormalizationProof in
/-- The comparison of the general and the trace-indexed normalizations of the
regular elliptic orbital integrals for SL₂, from the strong-index facts and the
finiteness of regular orbits meeting compact sets. -/
theorem normalization_of (hS : StrongIndexStatement) (hO : RegularOrbitFinitenessStatement) :
    NormalizationStatement := by
  intro F _ _ p I e he
  dsimp only
  have hcl : ∀ t, (InnerIdentification.refl (group F)).image (e t) = I.cl t :=
    fun t => (refl_image (e t)).trans (he t)
  have htau : ∀ t, Coefficient.tauOne (torusAction (e t).rep.a)
      (torusAction_open (e t).rep.a) = 2 :=
    fun t => tauOne_eq_two hS I (I.above t).val.1 (I.above t).val.2 (e t).rep (rep_stable I e he t)
  refine ⟨fun t => ⟨hcl t, htau t⟩, ?_⟩
  intro m V M hM f _ hcs
  refine sums_of_pointwise I e hcl htau m V M f (value_support_finite hO I e hcl m.dg M f hcs) ?_
  intro t y h₁ h₂
  have key : ∀ (v : TorusPoints p) (_ : I.tr v = t)
      (h₂ : y ∈ adelicLocus F (group F) (I.cl t)),
      ((m.dt (e t)).covolume : ℂ) * orbitalValue (m.measures (e t)) f ⟨y, h₁⟩ =
        ((V v.1).covolume : ℂ) * orbitalValue (M.measures t) f ⟨y, h₂⟩ := by
    rintro ⟨E, w₀⟩ hv h₂
    subst hv
    have hz : (e (I.tr ⟨E, w₀⟩)).rep.stable = geometric w₀.val :=
      ((e _).property.choose_spec.trans (he _)).trans (I.cl_spec E w₀)
    exact pointwise_orbital I m V M hM E w₀ (e (I.tr ⟨E, w₀⟩)) hz ⟨y, h₁⟩ h₂ f
  exact key (I.above t).val (I.above t).property h₂

end SL2

end Langlands.Stabilization.Elliptic
