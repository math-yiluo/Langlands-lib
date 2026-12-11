import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningFactorization
import Langlands.BaseChange.Unitary.PrincipalSeriesCellModulus

/-!
# Covariance of the spherical intertwining integral

Let `B` be Borel data `(M, U, P)` of a nonarchimedean group `G` with the Iwasawa decomposition
`G = P K`, let `n` be a Weyl representative in `K` and write `U_n = U ∩ n Ū n⁻¹` for the
intertwining radical, with Haar measure giving `U_n ∩ K` volume one. For an unramified
character `χ` let `φ_χ` be the right `K`-invariant function with `φ_χ(p k) = δ_B^{1/2} χ(p)`.
The spherical intertwining integral is `J(g) = ∫_{U_n} φ_χ(n⁻¹ x g) dx`.

This module shows that `J` transforms on the left under `P` by the character `δ_B^{1/2} (n χ)`,
so that `J(g) = J(1) φ_{nχ}(g)` as soon as `J(1)` converges (Casselman, *The unramified
principal series of p-adic groups I*, Compositio Math. 40 (1980), §3):

* `J` is right `K`-invariant (`sphericalIntegrand_mul_level`);
* if `U = N U_n` with `n⁻¹ (x N x⁻¹) n ⊆ U` for `x ∈ U_n`, and `U_n` is unimodular, then `J` is
  left `U`-invariant (`sphericalIntegrand_unipotent`);
* if `M` normalizes `Ū` and `δ_B^{1/2}(n⁻¹ m n) δ_{U_n}(m) = δ_B^{1/2}(m)`, where `δ_{U_n}` is
  the Haar modulus of conjugation by `M` on `U_n` (`radicalModulus`), then
  `J(m g) = δ_B^{1/2}(m) χ(n⁻¹ m n) J(g)` (`sphericalIntegrand_torus`).

The conclusion is `hasSphericalIntegral_of_covariant`. The modulus hypothesis of the third
point follows from the Haar modulus identity of the Bruhat cells
(`modulus_mul_leviConj_eq_cellModulus_sq`) together with `δ_B = δ_{U ∩ n U n⁻¹} δ_{U_n}`
(`halfModulus_leviConj_mul_radicalModulus`).
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl
open Langlands.ClosedSemidirect

universe u

namespace PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- The intertwining radical of `n` is `U ∩ n Ū n⁻¹`. -/
theorem intertwiningRadical_eq_conjInter (n : B.WeylRepresentative) :
    B.intertwiningRadical n = conjInter B.borel.U B.opposite (n.element : G) := by
  ext h
  rw [mem_conjInter]
  change h ∈ B.borel.U ∧ (MulAut.conj (n.element : G)⁻¹) h ∈ B.opposite ↔ _
  rw [MulAut.conj_apply, inv_inv]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- If `M` normalizes `Ū`, then `M` normalizes every intertwining radical. -/
theorem le_normalizer_intertwiningRadical
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G)) (n : B.WeylRepresentative) :
    B.borel.M ≤ Subgroup.normalizer (B.intertwiningRadical n : Set G) := by
  rw [intertwiningRadical_eq_conjInter]
  exact le_normalizer_conjInter B.borel.normalizes hMop n.element.2

/-- The Haar modulus of the conjugation action `x ↦ m x m⁻¹` of the torus on the intertwining
radical of `n`. -/
def radicalModulus (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (n : B.WeylRepresentative) : B.borel.M →* ℝ≥0ˣ :=
  HaarModulus.closedRestrictCharacter (B.intertwiningRadical n)
    (B.isClosed_intertwiningRadical n) B.borel.M (le_normalizer_intertwiningRadical hMop n)

/-- Precomposition with conjugation by an element of the normalizer preserves integrability for
a Haar measure on a closed subgroup. -/
theorem integrable_comp_normalizerConj_symm_iff {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular] (g : Subgroup.normalizer (H : Set G))
    (f : H → ℂ) :
    Integrable (fun x => f ((HaarModulus.normalizerConj H g).symm x)) μ ↔ Integrable f μ := by
  have := locallyCompactSpace_of_isClosed hH
  have hcomp : ∀ h : H → ℂ,
      Integrable (h ∘ HaarModulus.normalizerConj H g) μ ↔ Integrable h μ := by
    intro h
    have hemb := (HaarModulus.normalizerConj H g).toHomeomorph.measurableEmbedding
    have key : Integrable h (μ.map (HaarModulus.normalizerConj H g)) ↔
        Integrable (h ∘ HaarModulus.normalizerConj H g) μ := hemb.integrable_map_iff
    rw [← key]
    conv_rhs => rw [← HaarModulus.normalizerCharacter_smul_map H g μ]
    rw [ENNReal.smul_def, integrable_smul_measure]
    · simpa using HaarModulus.normalizerCharacter_ne_zero H g
    · exact ENNReal.coe_ne_top
  rw [← hcomp]
  congr! 1
  funext x
  simp

omit [NonarchimedeanGroup G] in
/-- The restricted Haar modulus depends only on the subgroup. -/
theorem closedRestrictCharacter_congr [IsTopologicalGroup G] {H H' : Subgroup G} (h : H = H')
    (hH : IsClosed (H : Set G)) (hH' : IsClosed (H' : Set G)) (M : Subgroup G)
    (hMH : M ≤ Subgroup.normalizer (H : Set G)) (hMH' : M ≤ Subgroup.normalizer (H' : Set G)) :
    HaarModulus.closedRestrictCharacter H hH M hMH =
      HaarModulus.closedRestrictCharacter H' hH' M hMH' := by
  subst h
  rfl

/-- The modulus of the intertwining radical `U ∩ n Ū n⁻¹` is the modulus of `U ∩ n Ū n⁻¹`
written as `conjInter`. -/
theorem radicalModulus_eq (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (n : B.WeylRepresentative) :
    B.radicalModulus hMop n =
      HaarModulus.closedRestrictCharacter (conjInter B.borel.U B.opposite (n.element : G))
        (isClosed_conjInter B.borel.closed_U B.closed_opposite _) B.borel.M
        (le_normalizer_conjInter B.borel.normalizes hMop n.element.2) :=
  closedRestrictCharacter_congr (intertwiningRadical_eq_conjInter n) _ _ _ _ _

/-- **The modulus identity of the intertwining radical.** Under the hypotheses of the Haar
modulus identity of the Bruhat cells (`modulus_mul_leviConj_eq_cellModulus_sq`),
`δ_B^{1/2}(n⁻¹ m n) δ_{U ∩ n Ū n⁻¹}(m) = δ_B^{1/2}(m)`. -/
theorem halfModulus_leviConj_mul_radicalModulus [T2Space G] [SecondCountableTopology G]
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (hunimod : Aubert.General.IsUnimodularModulus B.borel.U B.borel.closed_U)
    (hdec : ∀ x : normalizer B.borel.M,
      ∃ e : B.cellRadical x × conjInter B.borel.U B.opposite x ≃ₜ B.borel.U,
        ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹)
    (θ : G ≃ₜ* G) (hθU : ∀ g, g ∈ B.opposite ↔ θ g ∈ B.borel.U)
    (hθop : ∀ g, g ∈ B.borel.U ↔ θ g ∈ B.opposite)
    (hθM : ∀ g, g ∈ B.borel.M ↔ θ g ∈ B.borel.M)
    (hθinv : ∀ m ∈ B.borel.M, θ m = m⁻¹)
    (hθx : ∀ x ∈ normalizer B.borel.M, x⁻¹ * θ x ∈ B.borel.M)
    (n : B.WeylRepresentative) (m : B.borel.M) :
    (B.borel.halfModulus (B.leviConj n.element m) : ℂ) *
      (((B.radicalModulus hMop n m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m := by
  have hcell := B.modulus_mul_leviConj_eq_cellModulus_sq hMop hunimod hdec θ hθU hθop hθM
    hθinv hθx n.element m
  obtain ⟨e, he⟩ := hdec n.element
  have hprod := HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition B.borel.closed_U
    (B.isClosed_cellRadical _) (isClosed_conjInter B.borel.closed_U B.closed_opposite _)
    inf_le_left inf_le_left B.borel.normalizes (B.le_normalizer_cellRadical n.element)
    (le_normalizer_conjInter B.borel.normalizes hMop n.element.2) hunimod e he m
  rw [Triple.halfModulus_apply, Triple.halfModulus_apply, radicalModulus_eq]
  set a : ℝ≥0 := (B.borel.modulus m : ℝ≥0)
  set b : ℝ≥0 := (B.borel.modulus (B.leviConj n.element m) : ℝ≥0)
  set I : ℝ≥0 := (B.cellModulus n.element m : ℝ≥0)
  set V : ℝ≥0 := (HaarModulus.closedRestrictCharacter
    (conjInter B.borel.U B.opposite (n.element : G))
    (isClosed_conjInter B.borel.closed_U B.closed_opposite _) B.borel.M
    (le_normalizer_conjInter B.borel.normalizes hMop n.element.2) m : ℝ≥0)
  have hI : I ≠ 0 := Units.ne_zero _
  have hab : a * b = I ^ 2 := hcell
  have haIV : a = I * V := hprod
  have key : a = b * V ^ 2 := by
    have h : I * (V * b) = I * I := by rw [← mul_assoc, ← haIV, hab, sq]
    have hVb : V * b = I := mul_left_cancel₀ hI h
    rw [haIV, ← hVb]
    ring
  have hsq : NNReal.sqrt a = NNReal.sqrt b * V := by
    rw [key, NNReal.sqrt_mul, NNReal.sqrt_sq]
  rw [hsq]
  push_cast
  ring

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

/-- The integrand `x ↦ φ_χ(n⁻¹ x g)` of the spherical intertwining integral along `n` at
the point `g`. -/
def sphericalIntegrand (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter) (g : G)
    (x : B.intertwiningRadical n) : ℂ :=
  hB.iwasawaFunction (sphericalCharacter χ) ((n.element : G)⁻¹ * x * g)

/-- The spherical integrand is right `K`-invariant in the point. -/
theorem sphericalIntegrand_mul_level (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (g : G) {k : G} (hk : k ∈ B.level.subgroup) :
    hB.sphericalIntegrand n χ (g * k) = hB.sphericalIntegrand n χ g := by
  funext x
  simp only [sphericalIntegrand, ← mul_assoc]
  exact hB.iwasawaFunction_mul_level _ (fun _ hm => sphericalCharacter_eq_one χ hm) _ hk

/-- Left translation of the point by `v c` with `c ∈ U_n` and `n⁻¹ (x v x⁻¹) n ∈ U` is
right translation of the integrand by `c`. -/
theorem sphericalIntegrand_mul_unipotent (n : B.WeylRepresentative)
    (χ : B.UnramifiedCharacter) {N : Subgroup G}
    (hconj : ∀ x ∈ B.intertwiningRadical n, ∀ v ∈ N,
      (n.element : G)⁻¹ * (x * v * x⁻¹) * n.element ∈ B.borel.U)
    {v c : G} (hv : v ∈ N) (hc : c ∈ B.intertwiningRadical n) (g : G) :
    hB.sphericalIntegrand n χ (v * c * g) =
      fun x => hB.sphericalIntegrand n χ g (x * ⟨c, hc⟩) := by
  funext x
  have hw := hconj x x.2 v hv
  have key : (n.element : G)⁻¹ * x * (v * c * g) =
      (B.borel.sectionU ⟨_, hw⟩ : G) *
        ((n.element : G)⁻¹ * ((x * ⟨c, hc⟩ : B.intertwiningRadical n) : G) * g) := by
    simp only [Triple.sectionU_val, Subgroup.coe_mul]
    group
  simp only [sphericalIntegrand]
  rw [key, hB.iwasawaFunction_mul_borel _ (fun _ hm => sphericalCharacter_eq_one χ hm),
    Triple.projection_sectionU, map_one, Units.val_one, one_mul]

/-- **Left `U`-invariance.** Under the decomposition hypotheses, the spherical integral at
`v c g` converges exactly when it converges at `g`, with the same value. -/
theorem sphericalIntegrand_unipotent (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    {N : Subgroup G}
    (hconj : ∀ x ∈ B.intertwiningRadical n, ∀ v ∈ N,
      (n.element : G)⁻¹ * (x * v * x⁻¹) * n.element ∈ B.borel.U)
    (hUn : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical n))
    {v c : G} (hv : v ∈ N) (hc : c ∈ B.intertwiningRadical n) (g : G) :
    (Integrable (hB.sphericalIntegrand n χ (v * c * g)) (radicalHaar n) ↔
      Integrable (hB.sphericalIntegrand n χ g) (radicalHaar n)) ∧
    ∫ x, hB.sphericalIntegrand n χ (v * c * g) x ∂(radicalHaar n) =
      ∫ x, hB.sphericalIntegrand n χ g x ∂(radicalHaar n) := by
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
  have : Fact (Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical n)) :=
    ⟨hUn⟩
  rw [hB.sphericalIntegrand_mul_unipotent n χ hconj hv hc g]
  refine ⟨⟨fun h => ?_, fun h => h.comp_mul_right _⟩,
    integral_mul_right_eq_self (hB.sphericalIntegrand n χ g) _⟩
  have h' := h.comp_mul_right (⟨c, hc⟩ : B.intertwiningRadical n)⁻¹
  simpa only [inv_mul_cancel_right] using h'

/-- Left translation of the point by `m ∈ M` is conjugation of the integration variable by
`m`, up to the factor `δ_B^{1/2} χ(n⁻¹ m n)`. -/
theorem sphericalIntegrand_torus_mul
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter) (m : B.borel.M) (g : G) :
    hB.sphericalIntegrand n χ ((m : G) * g) = fun x =>
      (sphericalCharacter χ (B.leviConj n.element m) : ℂ) *
        hB.sphericalIntegrand n χ g ((HaarModulus.normalizerConj (B.intertwiningRadical n)
          ⟨m, le_normalizer_intertwiningRadical hMop n m.2⟩).symm x) := by
  funext x
  have key : (n.element : G)⁻¹ * x * ((m : G) * g) =
      (B.borel.sectionM (B.leviConj n.element m) : G) *
        ((n.element : G)⁻¹ * ((HaarModulus.normalizerConj (B.intertwiningRadical n)
          ⟨m, le_normalizer_intertwiningRadical hMop n m.2⟩).symm x : G) * g) := by
    simp only [Triple.sectionM_val, leviConj_apply, HaarModulus.normalizerConj_symm_apply]
    group
  simp only [sphericalIntegrand]
  rw [key, hB.iwasawaFunction_mul_borel _ (fun _ hm => sphericalCharacter_eq_one χ hm),
    Triple.projection_sectionM]

/-- **Left `M`-covariance.** If `δ_B^{1/2}(n⁻¹ m n) δ_{U_n}(m) = δ_B^{1/2}(m)`, the spherical
integral at `m g` converges exactly when it converges at `g`, and then it is
`δ_B^{1/2}(m) χ(n⁻¹ m n)` times the integral at `g`. -/
theorem sphericalIntegrand_torus
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj n.element m) : ℂ) *
      (((B.radicalModulus hMop n m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (m : B.borel.M) (g : G) :
    (Integrable (hB.sphericalIntegrand n χ ((m : G) * g)) (radicalHaar n) ↔
      Integrable (hB.sphericalIntegrand n χ g) (radicalHaar n)) ∧
    ∫ x, hB.sphericalIntegrand n χ ((m : G) * g) x ∂(radicalHaar n) =
      (sphericalCharacter (n.translate χ) m : ℂ) *
        ∫ x, hB.sphericalIntegrand n χ g x ∂(radicalHaar n) := by
  have hH := B.isClosed_intertwiningRadical n
  have := locallyCompactSpace_of_isClosed hH
  have hmn := le_normalizer_intertwiningRadical hMop n m.2
  rw [hB.sphericalIntegrand_torus_mul hMop n χ m g]
  have ha : (sphericalCharacter χ (B.leviConj n.element m) : ℂ) ≠ 0 := Units.ne_zero _
  constructor
  · rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ha)]
    exact integrable_comp_normalizerConj_symm_iff hH (radicalHaar n) ⟨m, hmn⟩
      (hB.sphericalIntegrand n χ g)
  · have hint := HaarModulus.integral_normalizerConj_symm (B.intertwiningRadical n) ⟨m, hmn⟩
      (radicalHaar n) (hB.sphericalIntegrand n χ g)
    rw [integral_const_mul, hint, NNReal.smul_def, Complex.real_smul, ← mul_assoc]
    congr 1
    have hmod : ((HaarModulus.normalizerCharacter (B.intertwiningRadical n) ⟨m, hmn⟩ : ℝ≥0) :
        ℝ) = ((B.radicalModulus hMop n m : ℝ≥0) : ℝ) := rfl
    have htr : ((n.translate χ).toMonoidHom m : ℂ) = χ.toMonoidHom (B.leviConj n.element m) := by
      change (χ.weylCharacter (QuotientGroup.mk n.element) m : ℂ) = _
      rw [B.weylCharacter_mk χ n.element]
      rfl
    rw [hmod]
    simp only [sphericalCharacter, MonoidHom.mul_apply, Units.val_mul]
    rw [htr, ← hδ m]
    ring

/-- **The spherical intertwining integral is a multiple of the spherical function.** Under the
hypotheses giving left `U`-invariance and left `M`-covariance, convergence of the integral at
the identity gives convergence everywhere and `J(g) = J(1) φ_{nχ}(g)`. -/
theorem hasSphericalIntegral_of_covariant
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj n.element m) : ℂ) *
      (((B.radicalModulus hMop n m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (N : Subgroup G)
    (hdec : ∀ u ∈ B.borel.U, ∃ v ∈ N, ∃ c ∈ B.intertwiningRadical n, u = v * c)
    (hconj : ∀ x ∈ B.intertwiningRadical n, ∀ v ∈ N,
      (n.element : G)⁻¹ * (x * v * x⁻¹) * n.element ∈ B.borel.U)
    (hUn : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical n))
    (h1 : Integrable (hB.sphericalIntegrand n χ 1) (radicalHaar n)) :
    hB.HasSphericalIntegral n χ (∫ x, hB.sphericalIntegrand n χ 1 x ∂(radicalHaar n)) := by
  have hU : ∀ u ∈ B.borel.U, ∀ g : G,
      (Integrable (hB.sphericalIntegrand n χ (u * g)) (radicalHaar n) ↔
        Integrable (hB.sphericalIntegrand n χ g) (radicalHaar n)) ∧
      ∫ x, hB.sphericalIntegrand n χ (u * g) x ∂(radicalHaar n) =
        ∫ x, hB.sphericalIntegrand n χ g x ∂(radicalHaar n) := by
    intro u hu g
    obtain ⟨v, hv, c, hc, rfl⟩ := hdec u hu
    exact hB.sphericalIntegrand_unipotent n χ hconj hUn hv hc g
  have hM := fun (m : B.borel.M) (g : G) => hB.sphericalIntegrand_torus hMop n χ hδ m g
  have hP : ∀ (p : B.borel.P) (g : G), (p : G) * g =
      ((B.borel.decomposition p).1 : G) * (((B.borel.decomposition p).2 : G) * g) := by
    intro p g
    rw [← mul_assoc, Triple.decomposition_val]
  intro g
  show Integrable (hB.sphericalIntegrand n χ g) (radicalHaar n) ∧
    ∫ x, hB.sphericalIntegrand n χ g x ∂(radicalHaar n) = _
  constructor
  · rw [← hB.sphericalIntegrand_mul_level n χ g (hB.iwasawaLevel_mem g)]
    let p : B.borel.P := ⟨g * hB.iwasawaLevel g, hB.mul_iwasawaLevel_mem g⟩
    rw [show g * hB.iwasawaLevel g = (p : G) * 1 by simp [p], hP,
      (hU _ (B.borel.decomposition p).1.2 _).1, (hM _ 1).1]
    exact h1
  · refine hB.eq_iwasawaFunction (sphericalCharacter (n.translate χ))
      (fun g => ∫ x, hB.sphericalIntegrand n χ g x ∂(radicalHaar n)) ?_ ?_ g
    · intro p g
      rw [hP, (hU _ (B.borel.decomposition p).1.2 _).2, (hM _ g).2, Triple.projection_apply]
    · intro g k hk
      rw [hB.sphericalIntegrand_mul_level n χ g hk]

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
