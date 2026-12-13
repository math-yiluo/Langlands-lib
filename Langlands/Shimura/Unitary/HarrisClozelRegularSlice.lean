import Langlands.BaseChange.RegularTransferCharts
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology Set
open scoped Matrix.Norms.Operator
namespace Langlands.Shimura.ClozelPadicPlace.RegularSlice
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

variable {E : Type} [Field E] {n : ℕ}
local notation "G" => GeneralLinear n E
local notation "M" => Matrix (Fin n) (Fin n) E

theorem comm {a b d : G} (ha : IsRegularSemisimple a) (hb : Commute b a)
    (hd : Commute d a) : Commute b d := by
  obtain ⟨v, hv⟩ := regularCyclicBasis E n a.val ha
  apply Units.ext
  exact (commute_of_commute_cyclicBasisMatrix hv (hb.map (Units.coeHom _))
    (hd.map (Units.coeHom _))).eq

private theorem finiteEnd (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A]
    [IsReduced A] : Finite (A →ₐ[E] A) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite E A
  let K (i : MaximalSpectrum A) := A ⧸ i.asIdeal
  let (i : MaximalSpectrum A) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let e : A ≃ₐ[E] (∀ i, K i) := (IsArtinianRing.equivPi A).restrictScalars E
  let f (φ : A →ₐ[E] A) (i : MaximalSpectrum A) : A →ₐ[E] K i :=
    (Pi.evalAlgHom E K i).comp (e.toAlgHom.comp φ)
  apply Finite.of_injective f
  intro φ ψ h
  ext x
  exact e.injective (funext fun i => DFunLike.congr_fun (congrFun h i) x)

private theorem finite_conj {a : G} (ha : IsRegularSemisimple a) :
    {b : M | Commute b a.val ∧ b.charpoly = a.val.charpoly}.Finite := by
  let C := AdjoinRoot a.val.charpoly
  let i : C →ₐ[E] M := charpolyRootEvaluation a.val
  obtain ⟨het, -, hi, hr⟩ := regularMatrixCentralizerAlgebra E n a.val ha
  let : Algebra.Etale E C := het
  let : IsReduced C := Algebra.FormallyUnramified.isReduced_of_field E C
  let : FiniteDimensional E C := (AdjoinRoot.powerBasis' a.val.charpoly_monic).finite
  let := finiteEnd (E := E) C
  let f (φ : C →ₐ[E] C) := i (φ (AdjoinRoot.root a.val.charpoly))
  refine (finite_range f).subset ?_
  rintro b ⟨hb, hp⟩
  obtain ⟨x, hx⟩ := (hr b).mpr hb
  have hz : Polynomial.aeval x a.val.charpoly = 0 := by
    apply hi
    rw [← Polynomial.aeval_algHom_apply, hx, map_zero, ← hp, Matrix.aeval_self_charpoly]
  refine ⟨AdjoinRoot.liftAlgHom a.val.charpoly (Algebra.ofId E C) x hz, ?_⟩
  exact (congrArg i (AdjoinRoot.liftAlgHom_root a.val.charpoly (Algebra.ofId E C) x hz)).trans hx

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]

omit [CharZero E] in
/-- A sufficiently small conjugation carrying a regular matrix into its own
commutant fixes it. -/
theorem small_conj {a : G} (ha : IsRegularSemisimple a) :
    ∀ᶠ g : G in 𝓝 1, Commute (g⁻¹ * a * g) a → Commute g a := by
  let S := {b : M | Commute b a.val ∧ b.charpoly = a.val.charpoly} \ {a.val}
  have hs : IsClosed S := ((finite_conj ha).sdiff).isClosed
  have ht : Tendsto (fun g : G => (g⁻¹ * a * g).val) (𝓝 1) (𝓝 a.val) := by
    have h : Continuous (fun g : G => (g⁻¹ * a * g).val) :=
      Units.continuous_val.comp ((continuous_id.inv.mul continuous_const).mul continuous_id)
    simpa only [inv_one, one_mul, mul_one] using h.tendsto 1
  filter_upwards [ht.eventually (hs.isOpen_compl.mem_nhds (show a.val ∈ Sᶜ by simp [S]))]
    with g hg h
  have hp : (g⁻¹ * a * g).val.charpoly = a.val.charpoly := by
    rw [← polynomialOfCoefficients_coefficients, coefficients_conj,
      polynomialOfCoefficients_coefficients]
  have he : g⁻¹ * a * g = a := Units.ext (by
    by_contra hn
    exact hg ⟨⟨h.map (Units.coeHom _), hp⟩, hn⟩)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
  exact he.symm

/-- Nearby matrices with a common regular limit and equal characteristic
coefficients admit conjugators approaching the identity. -/
theorem near_conj {Z : Type} {L : Filter Z} {a : G} (ha : IsRegularSemisimple a)
    {s x : Z → G} (hs : Tendsto s L (𝓝 a)) (hx : Tendsto x L (𝓝 a))
    (he : ∀ᶠ z in L, coefficients (s z) = coefficients (x z)) :
    ∃ g : Z → G, Tendsto g L (𝓝 1) ∧ ∀ᶠ z in L, (g z)⁻¹ * s z * g z = x z := by
  have hn (y : G) : cyclicNorm (1 : E ≃ₐ[E] E) 1 y = y := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, cyclicNorm_succ, cyclicNorm_zero, pow_zero,
      entrywiseAut_one_apply, one_mul]
  obtain ⟨v, hv⟩ := regularCyclicBasis E n a.val ha
  have hp : ∀ᶠ z in L, (cyclicNorm (1 : E ≃ₐ[E] E) 1 (s z)).val.charpoly =
      (cyclicNorm (1 : E ≃ₐ[E] E) 1 (x z)).val.charpoly := by
    filter_upwards [he] with z hz
    rw [hn, hn, ← polynomialOfCoefficients_coefficients, hz, polynomialOfCoefficients_coefficients]
  have hv' : IsUnit (cyclicBasisMatrix (cyclicNorm (1 : E ≃ₐ[E] E) 1 a).val v) := by rwa [hn]
  obtain ⟨g, hg, h⟩ := exists_tendsto_twistedConjugator (one_pow 1) one_ne_zero hs hx hv' hp
  refine ⟨g, hg, ?_⟩
  filter_upwards [h] with z hz
  change (g z)⁻¹ * s z * entrywiseAut (1 : E ≃ₐ[E] E) n (g z) = x z at hz
  rwa [entrywiseAut_one_apply] at hz

/-- A local perturbation depending only on characteristic coefficients. -/
theorem perturb {a : G} (ha : IsRegularSemisimple a) :
    ∃ t : (Fin n → E) → G, t (coefficients a) = 1 ∧
      (∀ᶠ b in 𝓝 (coefficients a), ContinuousAt t b ∧ Commute (t b) a ∧
        coefficients (a * t b ^ 2) = b ∧ IsRegularSemisimple (a * t b ^ 2)) := by
  classical
  let : NontriviallyNormedField E := LocalGalois.localNormedField E
  let := LocalGalois.localNormedField_complete E
  obtain ⟨V, hV, s, ho, hs, h1, hc, hp⟩ := regularCoefficientSlice E n 2 a (by decide) ha
  let t (b : Fin n → E) := if h : b ∈ V then s ⟨b,h⟩ else 1
  have ht (b) (h : b ∈ V) : t b = s ⟨b,h⟩ := by simp [t, h]
  have he : t (coefficients a) = 1 := (ht _ hV).trans h1
  refine ⟨t, he, ?_⟩
  have hct : ContinuousOn t V := continuousOn_iff_continuous_domRestrict.mpr
    (hs.congr fun b => (ht _ b.property).symm)
  have hr := (isOpen_separable_polynomialOfCoefficients (F := E) n).mem_nhds
    ((isRegularSemisimple_iff_separable_coefficients a).mp ha)
  filter_upwards [ho.mem_nhds hV, hr] with b hb hb'
  refine ⟨hct.continuousAt (ho.mem_nhds hb), ?_⟩
  rw [ht _ hb]
  refine ⟨?_, hp _, (isRegularSemisimple_iff_separable_coefficients _).mpr ?_⟩
  · obtain ⟨c, h⟩ := hc ⟨b,hb⟩
    apply Units.ext
    change Commute (s ⟨b,hb⟩).val a.val
    rw [h]
    exact (Commute.one_left _).add_left (Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl a.val).pow_left (i : ℕ)).smul_left (c i))
  · rw [hp]; exact hb'

/-- The square map on matrices over a local field of characteristic zero
is locally invertible at one, even in residue characteristic two. -/
private theorem square_chart : ∃ S : OpenPartialHomeomorph M M,
    (1 : M) ∈ S.source ∧ ∀ x, S x = x * x := by
  let : NontriviallyNormedField E := LocalGalois.localNormedField E
  let := LocalGalois.localNormedField_complete E
  let : @CompleteSpace M
      (inferInstance : NormedAddCommGroup M).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
    FiniteDimensional.complete E M
  let e := (LinearEquiv.smulOfNeZero E M (2 : E) (by norm_num)).toContinuousLinearEquiv
  let f : M → M := fun y => y * y
  have hd : HasStrictFDerivAt f (e : M →L[E] M) 1 := by
    have h := (hasStrictFDerivAt_id (𝕜 := E) (1 : M)).mul' (hasStrictFDerivAt_id (1 : M))
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    symm
    change (2 : E) • y = 1 * y + y * 1
    rw [one_mul, mul_one, two_smul]
  exact ⟨hd.toOpenPartialHomeomorph f, hd.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

variable {Z : Type} {L : Filter Z}

theorem near_root {x : Z → G} (hx : Tendsto x L (𝓝 1)) :
    ∃ r : Z → G, Tendsto r L (𝓝 1) ∧ ∀ᶠ z in L, r z * r z = x z := by
  obtain ⟨S, h1, he⟩ := square_chart (E := E) (n := n)
  have hs : S 1 = 1 := (he 1).trans (one_mul _)
  have ht : (1 : M) ∈ S.target := hs ▸ S.map_source h1
  have hs' : S.symm 1 = 1 := by simpa only [hs] using S.left_inv h1
  have hv : Tendsto (fun z => (x z).val) L (𝓝 (1 : M)) :=
    (Units.continuous_val.tendsto 1).comp hx
  have hr : Tendsto (fun z => S.symm (x z).val) L (𝓝 (1 : M)) := by
    rw [← hs']
    exact (S.continuousAt_symm ht).tendsto.comp hv
  let : IsModuleTopology E M := inferInstanceAs (IsModuleTopology E (Fin n → Fin n → E))
  obtain ⟨r, hr', hr''⟩ := finiteAlgebra_exists_tendsto_unit (F := E) (a := (1 : G)) hr
  refine ⟨r, hr', ?_⟩
  filter_upwards [hr'', hv.eventually (S.open_target.mem_nhds ht)] with z hz hz'
  apply Units.ext
  rw [Units.val_mul, hz, ← he, S.right_inv hz']

theorem root_unique {x y : Z → G} (hx : Tendsto x L (𝓝 1)) (hy : Tendsto y L (𝓝 1)) :
    ∀ᶠ z in L, x z * x z = y z * y z → x z = y z := by
  obtain ⟨S, h1, he⟩ := square_chart (E := E) (n := n)
  have h {w : Z → G} (hw : Tendsto w L (𝓝 1)) : ∀ᶠ z in L, (w z).val ∈ S.source :=
    ((Units.continuous_val.tendsto 1).comp hw).eventually (S.open_source.mem_nhds h1)
  filter_upwards [h hx, h hy] with z h1 h2 hz
  refine Units.ext (S.injOn h1 h2 ?_)
  rw [he, he]
  exact congrArg Units.val hz

end Langlands.Shimura.ClozelPadicPlace.RegularSlice
