import Langlands.Shimura.PEL.HarrisShelstadUnitaryStableSums
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume
import Langlands.Shimura.Unitary.SignatureEllipticStandardFrame

/-!
# Stable class measures on the product of unitary groups

Orbit measures at finitely many points that meet every conjugacy class of a stable class give
stable class measures. On `∏_τ U(p_τ, n - p_τ)` with `p = harrisSignature n d`, take the images of
the normalized representatives of the Harris stable class. If the norm-one slice contains an
element outside the multiplier-one subgroup, also take the images of their conjugates by one
fixed such element. At an elliptic torus point the representatives can be conjugated into the
diagonal torus.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical ContDiff Topology TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura

section Cover

/-- Among finitely many elements of a group, some have pairwise non-conjugate values and meet
the conjugacy class of every other one. -/
theorem exists_conjClass_representatives {H : Type*} [Group H] {κ : Type*} [Fintype κ]
    (cand : κ → H) :
    ∃ (m : ℕ) (r : Fin m → κ), (Pairwise fun j l => ¬ IsConj (cand (r j)) (cand (r l))) ∧
      ∀ i, ∃ j, IsConj (cand (r j)) (cand i) := by
  let Q : Finset (ConjClasses H) := Finset.univ.image fun i => ConjClasses.mk (cand i)
  have hQ : ∀ q : Q, ∃ i, ConjClasses.mk (cand i) = q.val := fun q => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp q.property
    exact ⟨i, hi⟩
  choose r hr using hQ
  refine ⟨Q.card, fun j => r (Q.equivFin.symm j), fun j l hne hconj => hne ?_, fun i => ?_⟩
  · apply Q.equivFin.symm.injective
    apply Subtype.ext
    rw [← hr (Q.equivFin.symm j), ← hr (Q.equivFin.symm l)]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr hconj
  · have hi : ConjClasses.mk (cand i) ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine ⟨Q.equivFin ⟨_, hi⟩, ?_⟩
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    dsimp only
    rw [Equiv.symm_apply_apply, hr]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

omit [DecidableEq ι] in
/-- Orbit measures at finitely many points of a stable class that meet each of its conjugacy
classes give stable class measures. -/
theorem nonempty_stableClassMeasures_of_cover (μG : Measure (productUnitaryGroup ι n p))
    (y : productUnitaryGroup ι n p) (c : ℝ) {κ : Type*} [Fintype κ]
    (cand : κ → productUnitaryGroup ι n p) (hst : ∀ i, IsStablyConjugate ι n p y (cand i))
    (hcov : ∀ δ, IsStablyConjugate ι n p y δ → ∃ i, IsConj (cand i) δ)
    (horb : ∀ i, Nonempty (OrbitMeasures ι n p μG (cand i) c)) :
    Nonempty (StableClassMeasures ι n p μG y c) := by
  obtain ⟨m, r, hdist, hrep⟩ := exists_conjClass_representatives cand
  exact ⟨{
    size := m
    representatives := fun j => cand (r j)
    stablyConjugate := fun j => hst (r j)
    distinct := hdist
    exhaustive := fun δ hδ => by
      obtain ⟨i, hi⟩ := hcov δ hδ
      obtain ⟨j, hj⟩ := hrep i
      exact ⟨j, hj.trans hi⟩
    orbit := fun j => Classical.choice (horb (r j)) }⟩

omit [DecidableEq ι] in
/-- Orbit measures at finitely many torus points of the stable class of a torus point that
meet each of its conjugacy classes give torus stable class measures. -/
theorem nonempty_torusStableClassMeasures_of_cover (μG : Measure (productUnitaryGroup ι n p))
    (θ₀ : TorusAngles ι n) (c : ℝ) {κ : Type*} [Fintype κ] (cand : κ → TorusAngles ι n)
    (hst : ∀ i, IsStablyConjugate ι n p (torusPoint ι n p θ₀) (torusPoint ι n p (cand i)))
    (hcov : ∀ δ, IsStablyConjugate ι n p (torusPoint ι n p θ₀) δ →
      ∃ i, IsConj (torusPoint ι n p (cand i)) δ)
    (horb : ∀ i, Nonempty (OrbitMeasures ι n p μG (torusPoint ι n p (cand i)) c)) :
    Nonempty (TorusStableClassMeasures ι n p μG θ₀ c) := by
  obtain ⟨m, r, hdist, hrep⟩ :=
    exists_conjClass_representatives fun i => torusPoint ι n p (cand i)
  exact ⟨{
    size := m
    angles := fun j => cand (r j)
    stablyConjugate := fun j => hst (r j)
    distinct := hdist
    exhaustive := fun δ hδ => by
      obtain ⟨i, hi⟩ := hcov δ hδ
      obtain ⟨j, hj⟩ := hrep i
      exact ⟨j, hj.trans hi⟩
    orbit := fun j => Classical.choice (horb (r j)) }⟩

/-- Torus stable class measures, as stable class measures at the torus point. -/
def TorusStableClassMeasures.toStableClassMeasures {μG : Measure (productUnitaryGroup ι n p)}
    {θ₀ : TorusAngles ι n} {c : ℝ} (M : TorusStableClassMeasures ι n p μG θ₀ c) :
    StableClassMeasures ι n p μG (torusPoint ι n p θ₀) c where
  size := M.size
  representatives j := torusPoint ι n p (M.angles j)
  stablyConjugate := M.stablyConjugate
  distinct := M.distinct
  exhaustive := M.exhaustive
  orbit := M.orbit

omit [DecidableEq ι] [Fintype ι] in
/-- Torus points are elliptic. -/
theorem isEllipticPoint_torusPoint (θ : TorusAngles ι n) :
    IsEllipticPoint ι n p (torusPoint ι n p θ) := by
  intro i z hz
  change z ∈ (Matrix.diagonal fun k => circlePoint (θ (i, k))).charpoly.roots at hz
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _)] at hz
  simp_rw [Polynomial.roots_X_sub_C] at hz
  rw [Multiset.bind_singleton] at hz
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] [Fintype ι] in
/-- A semisimple elliptic point of `∏_i U(p_i, n - p_i)` with at most one negative coordinate
in each factor is conjugate to a point of the diagonal torus. -/
theorem exists_isConj_torusPoint_of_semisimple (hp : ∀ i, n ≤ p i + 1)
    (δ : productUnitaryGroup ι n p)
    (hss : ∀ i, Module.End.IsSemisimple (Matrix.toLin' (unitaryMatrices ι n p δ i)))
    (hell : IsEllipticPoint ι n p δ) : ∃ θ : TorusAngles ι n, IsConj (torusPoint ι n p θ) δ := by
  have hunit : ∀ i, unitaryMatrices ι n p δ i *
      signatureAdjoint n (p i) (unitaryMatrices ι n p δ i) = 1 := by
    have h := δ.property
    rw [AlgebraInvolution.mem_unitary_iff] at h
    intro i
    exact congrFun h i
  have hframe : ∀ i, ∃ (k : signatureUnitary n (p i)) (d : Fin n → ℂ),
      unitaryMatrices ι n p δ i * k.val.val = k.val.val * Matrix.diagonal d ∧
        ∀ a, Complex.normSq (d a) = 1 := by
    intro i
    refine signatureEllipticStandardFrame (n := n) (p i) (hp i) (unitaryMatrices ι n p δ i) 1
      one_ne_zero ?_ (hss i) ?_
    · rw [map_one]
      exact hunit i
    · intro z hz
      rw [Complex.normSq_eq_norm_sq, hell i z hz, one_pow]
  choose k d hkd hd using hframe
  have hkmem : ∀ i, (k i).val.val * signatureAdjoint n (p i) (k i).val.val = 1 := fun i => by
    exact (AlgebraInvolution.mem_unitary_iff (signatureAdjoint n (p i)) (k i).val).mp
      (k i).property
  let K : (ProductMatrices ι n)ˣ :=
    { val := fun i => (k i).val.val
      inv := fun i => ((k i).val⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val
      val_inv := funext fun i => (k i).val.mul_inv
      inv_val := funext fun i => (k i).val.inv_mul }
  have hK : K ∈ productUnitaryGroup ι n p := by
    rw [AlgebraInvolution.mem_unitary_iff]
    funext i
    exact hkmem i
  have hcd : ∀ i a, circlePoint (Complex.arg (d i a)) = d i a := by
    intro i a
    have hs : ‖d i a‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      exact hd i a
    have hn : ‖d i a‖ = 1 := by nlinarith [norm_nonneg (d i a)]
    simpa only [circlePoint, hn, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (d i a)
  refine ⟨fun r => Complex.arg (d r.1 r.2), isConj_iff.mpr ⟨⟨K, hK⟩, ?_⟩⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  funext i
  change (k i).val.val * Matrix.diagonal (fun a => circlePoint (Complex.arg (d i a))) =
    unitaryMatrices ι n p δ i * (k i).val.val
  rw [hkd i, show (fun a => circlePoint (Complex.arg (d i a))) = d i from funext (hcd i)]

end Cover

end Langlands.RealReductive

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "U" => normOneUnitary σ
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "p" => harrisSignature n C.distinguished

/-- The Harris chart with the product unitary group as its codomain. -/
private def normOneUnitaryChart : U ≃ₜ* productUnitaryGroup I n p :=
  D.harrisNormOneGroupChart C

local notation "unitaryChart" => normOneUnitaryChart D C

section Classes

/-- Stable conjugacy in `∏_τ U(p_τ, n - p_τ)` is Harris stable conjugacy of the preimages. -/
theorem isStablyConjugate_unitary_iff (y δ : productUnitaryGroup I n p) :
    Langlands.RealReductive.IsStablyConjugate I n p y δ ↔
      IsStablyConjugate D ((unitaryChart).symm y).val.val
        ((unitaryChart).symm δ).val.val := by
  have h : Langlands.RealReductive.IsStablyConjugate I n p
      (unitaryChart ((unitaryChart).symm y)) (unitaryChart ((unitaryChart).symm δ)) ↔ _ :=
    isStablyConjugate_harrisUnitaryChart_iff D C _ _
  simpa only [ContinuousMulEquiv.apply_symm_apply] using h

/-- The points of `∏_τ U(p_τ, n - p_τ)` stably conjugate to the image of the normalization of a
semisimple Harris point have semisimple preimages. -/
theorem isSemisimple_of_isStablyConjugate_unitary {γ : G} (hγ : IsSemisimple D C γ)
    (y : productUnitaryGroup I n p)
    (hy : ((unitaryChart).symm y : G₁) = normalized σ γ)
    (δ : productUnitaryGroup I n p)
    (h : Langlands.RealReductive.IsStablyConjugate I n p y δ) :
    IsSemisimple D C ((unitaryChart).symm δ).val.val := by
  rw [isStablyConjugate_unitary_iff D C, congrArg Subtype.val hy] at h
  exact isSemisimple_of_isStablyConjugate D C h (isSemisimple_normalized D C hγ)

/-- Ellipticity is a stable invariant on `∏_τ U(p_τ, n - p_τ)`. -/
theorem isEllipticPoint_of_isStablyConjugate_unitary (y δ : productUnitaryGroup I n p)
    (hy : IsEllipticPoint I n p y)
    (h : Langlands.RealReductive.IsStablyConjugate I n p y δ) :
    IsEllipticPoint I n p δ := by
  rw [isStablyConjugate_unitary_iff D C] at h
  have hy' : IsElliptic D C ((unitaryChart).symm y).val.val :=
    (isEllipticPoint_harrisUnitaryChart_iff D C _).mp
      (show IsEllipticPoint I n p (unitaryChart ((unitaryChart).symm y)) by
        simpa only [ContinuousMulEquiv.apply_symm_apply] using hy)
  have hδ : IsElliptic D C ((unitaryChart).symm δ).val.val := by
    intro τ z hz
    rw [← charpoly_eq_of_isStablyConjugate D C h τ] at hz
    rw [hy' τ z hz, multiplier_normOneUnitary, multiplier_normOneUnitary]
  have hδ' : IsEllipticPoint I n p (unitaryChart ((unitaryChart).symm δ)) :=
    (isEllipticPoint_harrisUnitaryChart_iff D C _).mpr hδ
  simpa only [ContinuousMulEquiv.apply_symm_apply] using hδ'

omit [IsScalarTower E F A] in
/-- The multiplier-one subgroup is normal in the norm-one slice. -/
theorem normOneUnitary_normal : (normOneUnitary σ).Normal :=
  show (normOneMultiplier σ).ker.Normal from MonoidHom.normal_ker _

/-- For a semisimple point `γ` of positive multiplier, take the normalized representatives of
its Harris stable class. If the norm-one slice contains an element outside `U`, also take
their conjugates by one fixed such element. Their images under the chart are stably conjugate to
the image `y` of the normalization of `γ` and meet every conjugacy class in the stable class of `y`.
-/
theorem exists_unitaryStableClass_cover [Module.Finite ℚ A] {γ : G} (hγ : IsSemisimple D C γ)
    (hpos : 0 < ((multiplier σ γ : ℝˣ) : ℝ)) (y : productUnitaryGroup I n p)
    (hy : ((unitaryChart).symm y : G₁) = normalized σ γ) :
    ∃ (m : ℕ) (cand : Fin m ⊕ Fin m → productUnitaryGroup I n p),
      (∀ i, Langlands.RealReductive.IsStablyConjugate I n p y (cand i)) ∧
      ∀ δ, Langlands.RealReductive.IsStablyConjugate I n p y δ →
        ∃ i, IsConj (cand i) δ := by
  obtain ⟨m, r, hst, -, hex⟩ := exists_stableClass_representatives D C γ hγ
  have hmult : ∀ i, multiplier σ (r i) = multiplier σ γ := fun i =>
    (multiplier_eq_of_isStablyConjugate D (hst i)).symm
  let u : Fin m → U := fun i => ⟨normalized σ (r i), normalized_mem_normOneUnitary D (by
    rw [hmult i]
    exact hpos)⟩
  let g₀ : G₁ := if h : ∃ g : G₁, g ∉ U then h.choose else 1
  let v : Fin m → U := fun i =>
    ⟨g₀ * (u i : G₁) * g₀⁻¹, (normOneUnitary_normal D).conj_mem _ (u i).property g₀⟩
  have hyγ : ((unitaryChart).symm y).val.val = (normalized σ γ).val :=
    congrArg Subtype.val hy
  have hsu : ∀ i, IsStablyConjugate D (normalized σ γ).val (u i).val.val := fun i =>
    isStablyConjugate_normalized D C (hst i)
  have huv : ∀ i, IsConj (u i : G₁) (v i : G₁) := fun i => isConj_iff.mpr ⟨g₀, rfl⟩
  have hsv : ∀ i, IsStablyConjugate D (normalized σ γ).val (v i).val.val := fun i =>
    isStablyConjugate_trans D (hsu i)
      (isStablyConjugate_of_isConj D ((normOne σ).subtype.map_isConj (huv i)))
  refine ⟨m, Sum.elim (fun i => unitaryChart (u i))
    (fun i => unitaryChart (v i)), ?_, ?_⟩
  · rintro (i | i)
    · rw [isStablyConjugate_unitary_iff D C, Sum.elim_inl, ContinuousMulEquiv.symm_apply_apply,
        hyγ]
      exact hsu i
    · rw [isStablyConjugate_unitary_iff D C, Sum.elim_inr, ContinuousMulEquiv.symm_apply_apply,
        hyγ]
      exact hsv i
  · intro δ hδ
    let x : U := (unitaryChart).symm δ
    let ρ : positiveRealScalars := ⟨scale σ γ, scale_mem_positiveRealScalars σ γ⟩
    have hsx : IsStablyConjugate D γ (scalarPoint σ ρ.1 * x.val.val) := by
      rw [isStablyConjugate_unitary_iff D C, hyγ] at hδ
      have h := (isStablyConjugate_scalarPoint_mul_iff D C ρ (normalized σ γ) x.val).mpr hδ
      rwa [show scalarPoint σ ρ.1 * (normalized σ γ).val = γ from
        scalarPoint_mul_normalized σ γ] at h
    obtain ⟨i, hi⟩ := hex _ hsx
    have hux : IsConj (u i : G₁) (x : G₁) := by
      have h := isConj_normalized_of_isConj D hi
      rw [normalized_scalarPoint_mul_normOne] at h
      exact h
    obtain ⟨g, hg⟩ := isConj_iff.mp hux
    have hconj : IsConj (u i) x ∨ IsConj (v i) x := by
      by_cases hgU : g ∈ U
      · exact Or.inl (isConj_iff.mpr ⟨⟨g, hgU⟩, Subtype.ext hg⟩)
      · right
        have hex' : ∃ g : G₁, g ∉ U := ⟨g, hgU⟩
        have hg₀ : g₀ ∉ U := by
          show (if h : ∃ g : G₁, g ∉ U then h.choose else 1) ∉ U
          rw [dite_eq_left hex']
          exact hex'.choose_spec
        refine isConj_iff.mpr ⟨⟨g * g₀⁻¹, mul_inv_mem_normOneUnitary_of_not_mem D hgU hg₀⟩,
          Subtype.ext ?_⟩
        change g * g₀⁻¹ * (g₀ * (u i : G₁) * g₀⁻¹) * (g * g₀⁻¹)⁻¹ = (x : G₁)
        rw [← hg]
        group
    have hxδ : unitaryChart x = δ := (unitaryChart).apply_symm_apply δ
    rcases hconj with h | h
    · refine ⟨Sum.inl i, ?_⟩
      rw [Sum.elim_inl, ← hxδ]
      exact (isConj_harrisUnitaryChart_iff D C _ _).mpr h
    · refine ⟨Sum.inr i, ?_⟩
      rw [Sum.elim_inr, ← hxδ]
      exact (isConj_harrisUnitaryChart_iff D C _ _).mpr h

end Classes

section Existence

variable [Module.Finite ℚ A]

private local instance : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
private local instance : T2Space G₁ := t2Space_normOne σ
private local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

private local instance (g : G₁) : MeasurableSpace (twistedCentralizer (MonoidHom.id G₁) g) := borel _
private local instance (g : G₁) : BorelSpace (twistedCentralizer (MonoidHom.id G₁) g) := ⟨rfl⟩
private local instance (g : G₁) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := borel _
private local instance (g : G₁) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := ⟨rfl⟩
private local instance (u : U) : MeasurableSpace (twistedCentralizer (MonoidHom.id U) u) := borel _
private local instance (u : U) : BorelSpace (twistedCentralizer (MonoidHom.id U) u) := ⟨rfl⟩
private local instance (u : U) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := borel _
private local instance (u : U) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := ⟨rfl⟩

/-- Orbit measures of every positive trace-density scale exist at the points of
`∏_τ U(p_τ, n - p_τ)` with semisimple preimage, for the transported Haar measure. -/
theorem nonempty_unitaryOrbitMeasures (μ : Measure G₁) [IsHaarMeasure μ]
    (y : productUnitaryGroup I n p)
    (hss : IsSemisimple D C ((unitaryChart).symm y).val.val) {c : ℝ} (hc : 0 < c) :
    Nonempty (OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) := by
  let x : U := (unitaryChart).symm y
  have hpos : 0 < ((multiplier σ x.val.val : ℝˣ) : ℝ) := by
    rw [multiplier_normOneUnitary, Units.val_one]
    exact one_pos
  obtain ⟨O⟩ := nonempty_orbitalMeasures D C μ x.val.val hss hc
  have := O.haar
  have := O.rightInvariant
  let δ : U := ⟨normalized σ x.val.val, normalized_mem_normOneUnitary D hpos⟩
  have hδ : δ = x := Subtype.ext (normalized_normOne D x.val)
  have hne : ((scale σ x.val.val : ℝˣ) : ℝ) ≠ 0 := Units.ne_zero _
  refine (exists_unitaryOrbitMeasures D C μ δ O.centralizer (fun X => ?hV)
    O.normalizedDensity).elim fun _ h => ?main
  case main =>
    obtain ⟨-, N, -, -⟩ := h
    have hy : unitaryChart δ = y := by
      rw [hδ]
      exact (unitaryChart).apply_symm_apply y
    change OrbitMeasures I n p (unitaryAmbientMeasure D C μ) (unitaryChart δ) c at N
    rw [hy] at N
    exact ⟨N⟩
  case hV =>
    rw [hδ]
    exact Iff.rfl

/-- Stable class measures of every positive trace-density scale exist on
`∏_τ U(p_τ, n - p_τ)` at the image of the normalization of a semisimple Harris point of positive
multiplier. -/
theorem nonempty_unitaryStableClassMeasures (μ : Measure G₁) [IsHaarMeasure μ] {γ : G}
    (hγ : IsSemisimple D C γ) (hpos : 0 < ((multiplier σ γ : ℝˣ) : ℝ))
    (y : productUnitaryGroup I n p)
    (hy : ((unitaryChart).symm y : G₁) = normalized σ γ) {c : ℝ} (hc : 0 < c) :
    Nonempty (Langlands.RealReductive.StableClassMeasures I n p
      (unitaryAmbientMeasure D C μ) y c) := by
  obtain ⟨m, cand, hst, hcov⟩ := exists_unitaryStableClass_cover D C hγ hpos y hy
  exact nonempty_stableClassMeasures_of_cover _ y c cand hst hcov fun i =>
    nonempty_unitaryOrbitMeasures D C μ (cand i)
      (isSemisimple_of_isStablyConjugate_unitary D C hγ y hy (cand i) (hst i)) hc

/-- Torus stable class measures of every positive trace-density scale exist on
`∏_τ U(p_τ, n - p_τ)` at a torus point that is the image of the normalization of a semisimple
elliptic Harris point. -/
theorem nonempty_unitaryTorusStableClassMeasures (μ : Measure G₁) [IsHaarMeasure μ] {γ : G}
    (hγ : IsSemisimple D C γ) (he : IsElliptic D C γ) (θ₀ : TorusAngles I n)
    (hy : ((unitaryChart).symm (torusPoint I n p θ₀) : G₁) = normalized σ γ)
    {c : ℝ} (hc : 0 < c) :
    Nonempty (TorusStableClassMeasures I n p (unitaryAmbientMeasure D C μ) θ₀ c) := by
  have hpos := multiplier_pos_of_isElliptic D C he
  obtain ⟨m, cand, hst, hcov⟩ := exists_unitaryStableClass_cover D C hγ hpos _ hy
  have hell₀ : IsEllipticPoint I n p (torusPoint I n p θ₀) := isEllipticPoint_torusPoint θ₀
  have hp : ∀ τ, n ≤ p τ + 1 := fun τ => by
    show n ≤ (if τ = C.distinguished then n - 1 else n) + 1
    split_ifs <;> omega
  have hθ : ∀ i, ∃ θ, IsConj (torusPoint I n p θ) (cand i) := fun i => by
    refine exists_isConj_torusPoint_of_semisimple hp (cand i) (fun τ => ?_)
      (isEllipticPoint_of_isStablyConjugate_unitary D C _ _ hell₀ (hst i))
    rw [← pointMatrices_harrisUnitaryChart_symm D C]
    exact isSemisimple_of_isStablyConjugate_unitary D C hγ _ hy _ (hst i) τ
  choose θ hθ using hθ
  have hst' : ∀ i, Langlands.RealReductive.IsStablyConjugate I n p
      (torusPoint I n p θ₀) (torusPoint I n p (θ i)) := fun i =>
    IsConj.trans (hst i) ((productUnitaryGroup I n p).subtype.map_isConj (hθ i).symm)
  refine nonempty_torusStableClassMeasures_of_cover _ θ₀ c θ hst' (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨i, hi⟩ := hcov δ hδ
    exact ⟨i, (hθ i).trans hi⟩
  · exact nonempty_unitaryOrbitMeasures D C μ _
      (isSemisimple_of_isStablyConjugate_unitary D C hγ _ hy _ (hst' i)) hc

end Existence

end Langlands.Shimura.KottwitzReal
