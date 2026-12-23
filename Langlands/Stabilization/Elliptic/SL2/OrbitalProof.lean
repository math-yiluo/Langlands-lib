import Langlands.Stabilization.Elliptic.SL2.Orbital
import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.Comparison
import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.GroupScheme.Reductive.SpecialLinear
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Langlands.Stabilization.Elliptic.SL2.LabesseLanglandsProof
import Langlands.Stabilization.Elliptic.SL2.ComparisonProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Stabilization.Elliptic.SL2.StrongIndexProof
import Langlands.Stabilization.Elliptic.RegularOrbitFinitenessProof

/-! # Regular elliptic stabilization of SL₂ with orbital integrals -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global BaseChange Endoscopy.EllipticSL2 MeasureTheory TraceFormula QuotientIntegration
open scoped CategoryTheory.MonObj NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance (F : Type) [Field F] : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

section Orbits

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {dg : Measure H} {S : Set H}

/-- For the identity twist the compatible quotient measure is forced by the
centralizer measure, so conjugate points give the same orbital integral. -/
theorem orbitalValue_eq_of_isConj [T2Space H] [LocallyCompactSpace H] [dg.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S) (hm : CentralizerMeasuresConjugate m)
    (f : H → ℂ) (x y : S) (hxy : ConjClasses.mk x.val = ConjClasses.mk y.val) :
    orbitalValue m f x = orbitalValue m f y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  have hy : twistedConj (MonoidHom.id H) g⁻¹ x.val = y.val := by
    simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hg
  have hS : twistedConj (MonoidHom.id H) g⁻¹ x.val ∈ S := hy.symm ▸ y.property
  let t : S := ⟨_, hS⟩
  let := m.rightInvariant x
  let := m.rightInvariant t
  let := m.haar t
  have hmap := isCompatible_map_twistedConj (MonoidHom.id H) x.val g⁻¹
    (m.centralizer x) (m.centralizer t) dg (hm x g⁻¹ hS) (m.quotient x) (m.compatible x)
  have hq := IsCompatible.unique (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id t.val)
    (m.compatible t) hmap
  rw [show y = t from Subtype.ext hy.symm, orbitalValue, orbitalValue, hq]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id H) x.val g⁻¹ (m.quotient x) f).2.symm

/-- A nonzero orbital integral forces the orbit to meet the support of the test. -/
theorem exists_conj_mem_support (m : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (f : H → ℂ) (x : S) (h : orbitalValue m f x ≠ 0) :
    ∃ g : H, g⁻¹ * x.val * g ∈ Function.support f := by
  by_contra hc
  push Not at hc
  apply h
  have hz : twistedOrbitFunction (MonoidHom.id H) x.val f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      have hg := hc g
      rw [Function.notMem_support] at hg
      exact hg
  simp only [orbitalValue, orbitalIntegral, twistedOrbitalIntegral, hz, Pi.zero_apply,
    integral_zero]

end Orbits

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}

section Quadratic

omit [NumberField F] in
/-- A field with a nonsquare has a quadratic subfield of its algebraic closure. -/
theorem quadratics_nonempty_of_not_isSquare {d : F} (hd : ¬ IsSquare d) :
    Nonempty (Quadratics F) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) d)
    (by norm_num : 0 < 2)
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C d) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => hd ⟨b, by rw [← hb, pow_two]⟩)
  have hmin : minpoly F α = Polynomial.X ^ 2 - Polynomial.C d :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα])
      (Polynomial.monic_X_pow_sub_C _ (by norm_num))).symm
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  refine ⟨⟨IntermediateField.adjoin F {α}, ?_⟩⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

variable (F) in
/-- An element in a nonzero prime of the ring of integers but not in its square
is not a square in the number field. -/
theorem exists_not_isSquare : ∃ d : F, ¬ IsSquare d := by
  obtain ⟨P, hP0, hP⟩ :=
    (Ring.not_isField_iff_exists_prime (R := 𝓞 F)).mp (NumberField.RingOfIntegers.not_isField F)
  have hlt : P ^ 2 < P ^ 1 :=
    Ideal.pow_right_strictAnti P hP0 hP.ne_top (by norm_num : 1 < 2)
  rw [pow_one] at hlt
  obtain ⟨π, hπP, hπ2⟩ := IsConcreteLE.exists_of_lt hlt
  refine ⟨(π : F), ?_⟩
  rintro ⟨x, hx⟩
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [pow_two, ← hx]
    exact π.isIntegral_coe
  let y : 𝓞 F := ⟨x, hxint⟩
  have hy : y * y = π := by
    apply NumberField.RingOfIntegers.ext
    exact hx.symm
  have hyP : y ∈ P := by
    have hyy : y * y ∈ P := hy ▸ hπP
    rcases hP.mem_or_mem hyy with h | h <;> exact h
  apply hπ2
  rw [← hy, pow_two]
  exact Ideal.mul_mem_mul hyP hyP

variable (F) in
/-- Every number field has a quadratic extension. -/
theorem quadratics_nonempty : Nonempty (Quadratics F) :=
  quadratics_nonempty_of_not_isSquare (exists_not_isSquare F).choose_spec

end Quadratic

section Index

/-- In the trivial inner twisting the image of a strongly regular class is the class. -/
theorem refl_image (z : StrongClass F (group F)) :
    (InnerIdentification.refl (group F)).image z = z.geometric :=
  z.property.choose_spec

/-- Both points of a trace lie in the same quadratic field, so the volume
read off at a trace is the volume of the torus of any of its points. -/
theorem traceVolume_tr (I : TraceIndex p) (V : TorusVolumes p) (E : Quadratics F)
    (z : RegularPoints (p E).d) :
    traceVolume I V (I.tr ⟨E, z⟩) = ((V E).covolume : ℂ) := by
  obtain ⟨w, -, -, hw⟩ := I.fibre E z
  have hE : (I.above (I.tr ⟨E, z⟩)).val.1 = E := by
    rcases (hw _).mp (I.above (I.tr ⟨E, z⟩)).property with h | h <;> rw [h]
  exact congrArg (fun E' => ((V E').covolume : ℂ)) hE

open Classical in
/-- Extension by zero of a family on the trace fibres to all geometric classes. -/
def extendWeights (I : TraceIndex p)
    (g : ∀ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) → ℂ) : Weights F :=
  fun b a => if h : ∃ t, I.cl t = b then
    g h.choose (cast (congrArg (AdelicClasses F (group F)) h.choose_spec.symm) a) else 0

theorem extendWeights_apply (I : TraceIndex p)
    (g : ∀ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) → ℂ)
    (t : EllipticTrace F) (b : GeometricClass F (group F)) (hb : I.cl t = b)
    (a : AdelicClasses F (group F) (I.cl t)) :
    extendWeights I g b (cast (congrArg (AdelicClasses F (group F)) hb) a) = g t a := by
  subst hb
  have h : ∃ t', I.cl t' = I.cl t := ⟨t, rfl⟩
  have key : ∀ (t' : EllipticTrace F) (ht' : I.cl t' = I.cl t),
      g t' (cast (congrArg (AdelicClasses F (group F)) ht'.symm) a) = g t a := by
    intro t' ht'
    obtain rfl := I.cl.injective ht'
    rfl
  classical
  simp only [extendWeights, cast_eq, h, dite_true]
  exact key _ h.choose_spec

theorem extendWeights_cl (I : TraceIndex p)
    (g : ∀ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) → ℂ)
    (t : EllipticTrace F) (a : AdelicClasses F (group F) (I.cl t)) :
    extendWeights I g (I.cl t) a = g t a :=
  extendWeights_apply I g t _ rfl a

end Index

variable {I : TraceIndex p} {dg : AdelicVolume F (group F)}

/-- The orbital integral at a rational representative is the orbital integral
of its localization. -/
theorem OrbitalData.diagonal_eq (M : OrbitalData I dg) (f : AdelicGroupPoints F (group F) → ℂ)
    (t : EllipticTrace F) (c : RationalClasses F (group F) (I.cl t)) :
    M.diagonal f t c = M.value f t (localize F (group F) (I.cl t) c) := by
  have := dg.finiteType
  have := dg.haar
  apply orbitalValue_eq_of_isConj (M.measures t) (M.conjugate t) f
  change ConjClasses.map (extendSection F (group F) (Adeles F)) (ConjClasses.mk (M.rational t c).val) =
      ConjClasses.mk (M.adelic t (localize F (group F) (I.cl t) c)).val
  rw [(M.rational t c).property, (M.adelic t _).property]
  rfl

/-- Finite support of the orbital integrals of a compactly supported test,
from the finiteness of strongly regular orbits meeting a compact set. -/
theorem OrbitalData.value_support_finite (hS : StrongIndexStatement)
    (hO : RegularOrbitFinitenessStatement) (M : OrbitalData I dg)
    (f : AdelicGroupPoints F (group F) → ℂ) (hf : HasCompactSupport f) :
    (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite := by
  obtain ⟨⟨e', he'⟩, -, -⟩ := hS F p I
  have := dg.finiteType
  have hG := GroupScheme.SpecialLinear.isConnectedReductive F (Fin 2) 0
  let ιr := InnerIdentification.refl (group F)
  obtain ⟨-, hfin, -⟩ := hO ιr hG hG
  have hC := (hfin (tsupport f) hf.isCompact).1
  let ψ : (Σ t, AdelicClasses F (group F) (I.cl t)) →
      EllipticTrace F × ConjClasses (AdelicGroupPoints F (group F)) := fun v => (v.1, v.2.val)
  have hψ : Function.Injective ψ := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [Subtype.ext h2]
  let χ : ιr.Orbits → EllipticTrace F × ConjClasses (AdelicGroupPoints F (group F)) :=
    fun o => (e'.symm o.1, o.2.val)
  refine ((hC.image χ).preimage hψ.injOn).subset ?_
  rintro ⟨t, a⟩ hv
  obtain ⟨g, hg⟩ := exists_conj_mem_support _ f _ hv
  have ha : fromAdeles F (group F) a.val = fromClosure F (group F) (ιr.image (e' t)) := by
    rw [refl_image, he']
    exact a.property
  refine ⟨⟨e' t, ⟨a.val, ha⟩⟩, ⟨_, subset_tsupport f hg, ?_⟩, ?_⟩
  · change ConjClasses.mk (g⁻¹ * (M.adelic t a).val * g) = a.val
    refine Eq.trans ?_ (M.adelic t a).property
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, by group⟩)
  · simp [χ, ψ]

/-- Every regular torus point carries labelling rules: otherwise the torus
terms of the zero weight would not be unique. -/
theorem labels_nonempty_of_labesseLanglands (hLL : LabesseLanglandsStatement) (I : TraceIndex p) (E : Quadratics F)
    (z : RegularPoints (p E).d) [Fact (¬ IsSquare (p E).d)] : Nonempty (Labels z.val) := by
  by_contra hL
  rw [not_nonempty_iff] at hL
  obtain ⟨⟨U, hU, huniq⟩, -, -⟩ :=
    hLL F p I (fun _ _ => 0) (by unfold SummableWeights; exact summable_zero)
  classical
  have hU' : HasTorusTerms (fun _ _ => (0 : ℂ)) (Function.update U ⟨E, z⟩ (U ⟨E, z⟩ + 1)) := by
    intro E' z' L
    by_cases h : (⟨E', z'⟩ : TorusPoints p) = ⟨E, z⟩
    · cases h
      exact (hL.false L).elim
    · rw [Function.update_of_ne h]
      exact hU E' z' L
  have h2 := congrFun (huniq _ hU') ⟨E, z⟩
  rw [Function.update_self] at h2
  simp at h2

/-- The torus terms vanish off the traces of nonzero orbital integrals. -/
theorem torusValue_support_finite (hLL : LabesseLanglandsStatement) (M : OrbitalData I dg)
    (f : AdelicGroupPoints F (group F) → ℂ) (h : TorusFunctions p)
    (hfin : (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite)
    (hmatch : M.MatchesTori f h) :
    (Function.support (fun v : TorusPoints p => torusValue h v.1 v.2)).Finite := by
  refine ((hfin.image Sigma.fst).preimage' (f := I.tr) ?_).subset ?_
  · intro t _
    have hc : Nat.card {v : TorusPoints p // I.tr v = t} ≠ 0 := by rw [I.card t]; norm_num
    have : Finite {v : TorusPoints p // I.tr v = t} := Nat.finite_of_card_ne_zero hc
    exact Set.finite_coe_iff.mp this
  · rintro ⟨E, z⟩ hv
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    obtain ⟨L⟩ := labels_nonempty_of_labesseLanglands hLL I E z
    by_contra hnot
    have hz : ∀ a, M.value f (I.tr ⟨E, z⟩) a = 0 := by
      intro a
      by_contra ha
      exact hnot ⟨⟨I.tr ⟨E, z⟩, a⟩, ha, rfl⟩
    apply Function.mem_support.mp hv
    change torusValue h E z = 0
    rw [hmatch E z L]
    simp [hz]

/-- Stabilization with general volume factors, from the Labesse–Langlands
divisors applied to the weights given by the orbital integrals. -/
theorem elliptic_eq (hLL : LabesseLanglandsStatement) (M : OrbitalData I dg)
    (f f₀ : AdelicGroupPoints F (group F) → ℂ) (h : TorusFunctions p)
    (hfin : (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite)
    (hst : ∀ t, M.stable f₀ t = M.stable f t) (hmatch : M.MatchesTori f h)
    (D : ∀ E : Quadratics F, TorusDatum E) (V : TorusVolumes p) :
    (∀ E, (D E).iota = 1 / 4) ∧
    M.elliptic f V = (∑' t, traceVolume I V t * M.stable f₀ t) / 2 +
      ∑' E, ((D E).iota : ℂ) * ((V E).covolume : ℂ) * ∑' z, torusValue h E z := by
  let g : ∀ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) → ℂ :=
    fun t a => traceVolume I V t * M.value f t a
  let W := extendWeights I g
  have hW : SummableWeights I W := by
    apply summable_of_hasFiniteSupport
    show (Function.support _).Finite
    refine hfin.subset ?_
    rintro ⟨t, a⟩ hv
    rw [Function.mem_support] at hv ⊢
    intro h0
    apply hv
    change extendWeights I g (I.cl t) a = 0
    rw [extendWeights_cl]
    change traceVolume I V t * M.value f t a = 0
    rw [h0, mul_zero]
  let U : TorusPoints p → ℂ := fun v => traceVolume I V (I.tr v) * torusValue h v.1 v.2
  have hU : HasTorusTerms W U := by
    intro E z L
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    have hre : ∑' a : AdelicClasses F (group F) (geometric z.val),
        sign (p E).d (L.adelic a) * W (geometric z.val) a =
        ∑' a, sign (p E).d (L.adelic (I.atPoint E z a)) *
          W (geometric z.val) (I.atPoint E z a) :=
      ((I.atPoint E z).tsum_eq _).symm
    rw [hre]
    change traceVolume I V (I.tr ⟨E, z⟩) * torusValue h E z = _
    rw [hmatch E z L, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    have hWa : W (geometric z.val) (I.atPoint E z a) = g (I.tr ⟨E, z⟩) a :=
      extendWeights_apply I g _ _ (I.cl_spec E z) a
    rw [hWa]
    change _ = _ * (traceVolume I V (I.tr ⟨E, z⟩) * M.value f (I.tr ⟨E, z⟩) a)
    ring
  obtain ⟨-, -, hrest⟩ := hLL F p I W hW
  obtain ⟨-, -, -, -, hD⟩ := hrest U hU
  obtain ⟨hiota, -, heq⟩ := hD D
  refine ⟨fun E => (hiota E).1, ?_⟩
  have hrat : ∀ t, rationalMass W (I.cl t) = traceVolume I V t * ∑' c, M.diagonal f t c := by
    intro t
    unfold rationalMass
    rw [← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [M.diagonal_eq f t c]
    exact extendWeights_cl I g t _
  have hstab : ∀ t, stableMass W (I.cl t) = traceVolume I V t * M.stable f₀ t := by
    intro t
    rw [hst t]
    unfold stableMass OrbitalData.stable
    rw [← tsum_mul_left]
    exact tsum_congr fun a => extendWeights_cl I g t a
  have htor : ∀ E, ∑' z : RegularPoints (p E).d, U ⟨E, z⟩ =
      ((V E).covolume : ℂ) * ∑' z, torusValue h E z := by
    intro E
    rw [← tsum_mul_left]
    exact tsum_congr fun z => congrArg (· * torusValue h E z) (traceVolume_tr I V E z)
  have hell : M.elliptic f V = ∑' t, rationalMass W (I.cl t) := by
    unfold OrbitalData.elliptic
    exact tsum_congr fun t => (hrat t).symm
  rw [hell, heq]
  congr 1
  · rw [tsum_congr hstab]
  · exact tsum_congr fun E => by rw [htor E, mul_assoc]

/-- The Tamagawa normalizations fix the covolume of the group to one and the
covolumes of the tori to two. -/
theorem covolumes_eq (hC : ComparisonStatement) (hR : RealizationStatement)
    (V : TorusVolumes p) (D : ∀ E : Quadratics F, TorusDatum E)
    (hKO : ∀ E : Quadratics F,
      letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
      ∀ m : TorusModel (p E).d, KottwitzVolume m.choice dg ∧ OnoVolume m.choice (V E)) :
    dg.covolume = 1 ∧ ∀ E, (V E).covolume = 2 := by
  have key : ∀ E : Quadratics F, dg.covolume = 1 ∧ (V E).covolume = 2 := by
    intro E
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    obtain ⟨m⟩ := ((hR F).2.2 (p E).d).1
    obtain ⟨hK, hOn⟩ := hKO E m
    obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := hC F E (p E) m (D E)
    have hK' : dg.covolume = _ := hK
    have hOn' : (V E).covolume = _ := hOn
    refine ⟨?_, ?_⟩
    · rw [hK', h1, h2, Rat.cast_one]
    · rw [hOn', h3, h4]
      norm_num
  obtain ⟨E₀⟩ := quadratics_nonempty F
  exact ⟨(key E₀).1, fun E => (key E).2⟩

/-- Regular elliptic stabilization of `SL₂` from the Labesse–Langlands divisors,
the comparison of coefficients, the torus models, the strongly regular index
and the finiteness of regular orbits meeting a compact set. -/
theorem orbital_of_inputs (hLL : LabesseLanglandsStatement) (hC : ComparisonStatement)
    (hR : RealizationStatement) (hS : StrongIndexStatement)
    (hO : RegularOrbitFinitenessStatement) : OrbitalStatement := by
  intro F _ _ p I dg M f _ hfs
  have hfin := M.value_support_finite hS hO f hfs
  refine ⟨hfin, M.diagonal_eq f, ?_⟩
  intro f₀ h hst hmatch
  refine ⟨torusValue_support_finite hLL M f h hfin hmatch, ?_⟩
  intro D V
  obtain ⟨hiota, hell⟩ := elliptic_eq hLL M f f₀ h hfin hst hmatch D V
  refine ⟨traceVolume_tr I V, hell, ?_⟩
  intro hKO
  obtain ⟨hdg, hV⟩ := covolumes_eq hC hR V D hKO
  refine ⟨hdg, fun E => ⟨hV E, hiota E⟩, ?_⟩
  have htv : ∀ t, traceVolume I V t = 2 := by
    intro t
    simp [traceVolume, hV]
  rw [hell, hdg]
  simp only [htv, hiota, tsum_mul_left]
  push_cast
  ring

/-- Regular elliptic stabilization of `SL₂` with orbital integrals and
transferred functions. -/
theorem orbital : OrbitalStatement :=
  orbital_of_inputs labesseLanglands normOne_comparison realization strongIndex
    regularOrbitFiniteness

end Langlands.Stabilization.Elliptic.SL2
