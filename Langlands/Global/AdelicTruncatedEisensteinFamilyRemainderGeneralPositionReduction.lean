import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumStatement
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Analysis.PolynomialExponentialCoordinateLimit

/-! # Truncated Eisenstein families: the remainder in general position, by the first limit

`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` follows from five inputs, by
the first limit argument of Lapid 2011, §7 (pp.323–324):

* `Langlands.Analysis.PolynomialExponentialLimitStatement` (Lapid's Lemma 1);
* `RegularizedTruncatedInnerProductBasicStatement` (uniqueness, openness and holomorphy of the
  values of the regularized integrals `I_Q`, and their sesquilinearity);
* `RegularizedTruncatedInnerProductAlternatingSumStatement` (Lapid's Lemma 5 (1));
* `RegularizedTruncatedInnerProductPolyExpStatement` (Lapid's Lemma 5 (2));
* `LocalTruncatedEisensteinFamilyMainTermSplittingStatement` (Lapid's (12), Corollary 2 and the
  value `J_1(T, 0) = M(T)`).

* `exists_linearForm_ne_zero_of_finset`: a real linear form that vanishes at no vector of a
  finite set of nonzero vectors.
* `abs_linearForm_le`: a bound for a real linear form in the coordinates of a basis.
* `tendsto_comp_add_smul_of_isHolomorphicInCoordinatesOn`: continuity of a function holomorphic in
  linear coordinates along a complex line through a point of its domain.
* `LocalTruncatedEisensteinFamilyRemainderGeneralPositionReductionStatement`, with its proof
  `localTruncatedEisensteinFamilyRemainderGeneralPositionReduction`: the reduction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter Topology
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Analysis

section LinearForms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real vector space is not the union of the kernels of the evaluations at finitely many
nonzero vectors: some real linear form vanishes at none of them. -/
theorem exists_linearForm_ne_zero_of_finset (N : Finset V) (hN : ∀ X ∈ N, X ≠ 0) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ X ∈ N, f X ≠ 0 := by
  classical
  let p : V → Subspace ℝ (Module.Dual ℝ V) := fun X => LinearMap.ker (Module.Dual.eval ℝ V X)
  have htop : (⊤ : Subspace ℝ (Module.Dual ℝ V)) ∉ N.image p := by
    intro h
    obtain ⟨X, hX, hpX⟩ := Finset.mem_image.mp h
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ (hN X hX)
    have hf' : f ∈ p X := by rw [hpX]; trivial
    exact hf (by simpa [p] using hf')
  have hne := Subspace.biUnion_ne_univ_of_top_notMem htop
  obtain ⟨f, hf⟩ : ∃ f, f ∉ ⋃ q ∈ N.image p, (q : Set (Module.Dual ℝ V)) := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  refine ⟨f, fun X hX hfX => hf ?_⟩
  exact Set.mem_biUnion (Finset.mem_image_of_mem p hX) (by simp [p, hfX])

/-- A real linear form is bounded by the coordinates of a basis:
`|f w| ≤ (∑_k |b^*_k(w)|) · ∑_k |f(b_k)|`. -/
theorem abs_linearForm_le {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ V) (f : V →ₗ[ℝ] ℝ)
    (w : V) : |f w| ≤ (∑ k, |b.repr w k|) * ∑ k, |f (b k)| := by
  have hw : f w = ∑ k, b.repr w k * f (b k) := by
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hw, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k => |f (b k)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)) (abs_nonneg _)

end LinearForms

section PolyExp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem isPolyExpWithin_zero' (A : Set (V →ₗ[ℝ] ℂ)) :
    IsPolyExpWithin A 0 (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp,
    fun v => by simp⟩

private theorem IsPolyExpWithin.add' {A : Set (V →ₗ[ℝ] ℂ)} {l l' : ℕ} {f g : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hg : IsPolyExpWithin A l' g) :
    IsPolyExpWithin A (l + l') (fun v => f v + g v) := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfe⟩ := hf
  obtain ⟨m', lam', d', P', hlam', hP', hd', hge⟩ := hg
  refine ⟨m + m', Fin.append lam lam', Fin.append d d', Fin.append P P', ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]; exact hlam k
    · rw [Fin.append_right]; exact hlam' k
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left, Fin.append_left]; exact hP k
    · rw [Fin.append_right, Fin.append_right]; exact hP' k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact add_le_add hd hd'
  · intro v
    show f v + g v = _
    rw [Fin.sum_univ_add, hfe v, hge v]
    simp only [Fin.append_left, Fin.append_right]

private theorem IsPolyExpWithin.sum' {A : Set (V →ₗ[ℝ] ℂ)} {κ : Type*} (s : Finset κ)
    (l : κ → ℕ) (f : κ → V → ℂ) (hf : ∀ k ∈ s, IsPolyExpWithin A (l k) (f k)) :
    IsPolyExpWithin A (∑ k ∈ s, l k) (fun v => ∑ k ∈ s, f k v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyExpWithin_zero' A
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add'
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem IsPolyExpWithin.const_mul' {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (a : ℂ) (hf : IsPolyExpWithin A l f) : IsPolyExpWithin A l (fun v => a * f v) := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfe⟩ := hf
  refine ⟨m, lam, d, fun k => a • P k, hlam, fun k => Submodule.smul_mem _ a (hP k), hd,
    fun v => ?_⟩
  show a * f v = _
  rw [hfe v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end PolyExp

section Holomorphy

open scoped Manifold
open Langlands.Analysis.Meromorphic

/-- A function holomorphic in linear coordinates on a set `E` that is open in linear coordinates
is continuous at every point `x₀ ∈ E` along every complex line: `f(x₀ + t_n y) → f(x₀)` when
`t_n → 0`. -/
theorem tendsto_comp_add_smul_of_isHolomorphicInCoordinatesOn {X : Type*} [AddCommGroup X]
    [Module ℂ X] {f : X → ℂ} {E : Set X}
    (hopen : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' E))
    (hf : IsHolomorphicInCoordinatesOn f E) {x₀ : X} (hx₀ : x₀ ∈ E) (y : X) {t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => f (x₀ + t n • y)) atTop (𝓝 (f x₀)) := by
  obtain ⟨hfin, hhol⟩ := hf
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  have hcont : ContinuousAt (f ∘ e) (e.symm x₀) := by
    have h1 := hhol _ e (ContinuousLinearMap.id ℂ ℂ)
    have h2 : DifferentiableOn ℂ (f ∘ e) (e ⁻¹' E) := by
      rw [← mdifferentiableOn_iff_differentiableOn]
      simpa [Function.comp_def] using h1
    exact h2.continuousOn.continuousAt ((hopen _ e).mem_nhds (by simpa using hx₀))
  have hlim : Tendsto (fun n => e.symm x₀ + t n • e.symm y) atTop (𝓝 (e.symm x₀)) := by
    simpa using tendsto_const_nhds.add (ht.smul_const (e.symm y))
  have := hcont.tendsto.comp hlim
  simpa [Function.comp_def, map_add, map_smul] using this

end Holomorphy

end Langlands.Analysis

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Lapid 2011, §7 (pp.323–324): the remainder in general position follows from Lemma 1,
Lemma 5 and the splitting of the main term.**

If Lapid's Lemma 1 (`Langlands.Analysis.PolynomialExponentialLimitStatement`), the basic
properties of the regularized integrals `I_Q` (`RegularizedTruncatedInnerProductBasicStatement`),
Lapid's Lemma 5 (1) (`RegularizedTruncatedInnerProductAlternatingSumStatement`) and (2)
(`RegularizedTruncatedInnerProductPolyExpStatement`) and the splitting of the constant terms into
main parts and remainders (`LocalTruncatedEisensteinFamilyMainTermSplittingStatement`) hold, then
`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` holds: at every pair `x ∈ C`
outside the excluded set `Z` at which no denominator of the main term vanishes, the inner product
of the truncated Eisenstein series minus the main term is a polynomial exponential function of `T`
on a translate of the positive chamber, with exponents whose real parts lie in a fixed finite set
of nonzero forms `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0` and whose imaginary parts are bounded
uniformly. -/
def LocalTruncatedEisensteinFamilyRemainderGeneralPositionReductionStatement : Prop :=
  Langlands.Analysis.PolynomialExponentialLimitStatement →
  RegularizedTruncatedInnerProductBasicStatement →
  RegularizedTruncatedInnerProductAlternatingSumStatement →
  RegularizedTruncatedInnerProductPolyExpStatement →
  LocalTruncatedEisensteinFamilyMainTermSplittingStatement →
  LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement

set_option maxHeartbeats 4000000 in
/-- The reduction of the remainder in general position to Lemma 1, Lemma 5 and the splitting of
the main term, by Lapid's first limit argument. -/
theorem localTruncatedEisensteinFamilyRemainderGeneralPositionReduction :
    LocalTruncatedEisensteinFamilyRemainderGeneralPositionReductionStatement := by
  intro hLemma hBasic hAlt hPE hSplit F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨K, hKmax, hK₀', hK', hpos, hrest⟩ := hSplit F G T i ν hG hi hν
  refine ⟨K, hKmax, hK₀', hK', hpos, ?_⟩
  intro D hρ hK₀ hK N d rho hsmooth hcalc hclosed π hπ μM hμM n e β hβ m c hc hspan μ₁ hμ₁ s hs
    hmeas J q v b E DE hv hb hE hER Ω _ w cw hw hcwinj hcwsurj kk ψ coeff DM hψ hcoeff hint
    J' q' v' b' E' DE' hv' hb' hE' hER' Ω' _ w' cw' hw' hcwinj' hcwsurj' kk' ψ' coeff' DM' hψ'
    hcoeff' hint' C hC hCx μQ ΛE ΛE' Λ denom mainTerm
  obtain ⟨A₀, hA₀, bnd, nd, cS, bound₀, Z, hZ, hmain⟩ := hrest D hρ hK₀ hK rho hsmooth hcalc
    hclosed π hπ μM hμM n e β hβ m c hc hspan μ₁ hμ₁ s hs hmeas J q v b E DE hv hb hE hER Ω w cw
    hw hcwinj hcwsurj kk ψ coeff DM hψ hcoeff hint J' q' v' b' E' DE' hv' hb' hE' hER' Ω' w' cw'
    hw' hcwinj' hcwsurj' kk' ψ' coeff' DM' hψ' hcoeff' hint' C hC hCx
  obtain ⟨cA, hAlt'⟩ := hAlt F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hclosed μ₁ hμ₁
  obtain ⟨cP, Hfun, hHfun0, hPE'⟩ :=
    hPE F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hclosed μ₁ hμ₁
  obtain ⟨l₀, hl₀⟩ := hPE' bnd nd
  obtain ⟨cB, hB⟩ := hBasic F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hclosed μ₁ hμ₁
  have hfin : Module.Finite ℝ (V T) := hi.1.1.finite_realCocharacterSpace
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let b0 := Module.finBasis ℝ (V T)
  let L : Finset (characterLattice T) → V T →ₗ[ℝ] V T := fun SQ =>
    ArthurRelative.levelProjection hG hi ν D (SQ : Set (characterLattice T)) -
      ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)
  let bound : V T → ℝ := fun X =>
    bound₀ X + ∑ SQ ∈ (simpleFinset ν hG hi).powerset, ∑ k, |b0.repr (L SQ X) k|
  let B : Set (V T →ₗ[ℝ] ℂ) :=
    {ℓ | (∃ a ∈ A₀, ∀ X, (ℓ X).re = a X) ∧ ∀ X, |(ℓ X).im| ≤ bound X}
  have finsetIndex_mono : ∀ {SQ' SQ : Finset (characterLattice T)}, SQ' ⊆ SQ →
      𝓕.finsetIndex SQ' ≤ 𝓕.finsetIndex SQ := fun h =>
    Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  -- Lemma 5 (2) for one pair of families, at all standard parabolics at once
  have hpairH : ∀ (k₁ k₂ : Finset (characterLattice T) → StandardIndex F G i ν → ℕ)
      (l₁ : ∀ SQ S, Fin (k₁ SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (l₂ : ∀ SQ S, Fin (k₂ SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (f₁ : ∀ SQ S, Fin (k₁ SQ S) → AdelicGroupPoints F G → ℂ)
      (f₂ : ∀ SQ S, Fin (k₂ SQ S) → AdelicGroupPoints F G → ℂ)
      (φ ψ : Finset (characterLattice T) → AdelicGroupPoints F G → ℂ),
      (∀ SQ ∈ (simpleFinset ν hG hi).powerset, (∀ S, k₁ SQ S ≤ bnd) ∧ (∀ S, k₂ SQ S ≤ bnd) ∧
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φ SQ) ∧
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (ψ SQ) ∧
        ∀ S, S ≤ 𝓕.finsetIndex SQ →
          (∀ j, 𝓕.HasPolynomialOrbit S (l₁ SQ S j) nd (f₁ SQ S j)) ∧
          (∀ j, 𝓕.HasPolynomialOrbit S (l₂ SQ S j) nd (f₂ SQ S j)) ∧
          𝓕.constantTerm S (φ SQ) = ∑ j, f₁ SQ S j ∧
          𝓕.constantTerm S (ψ SQ) = ∑ j, f₂ SQ S j) →
      ∃ H : Finset (V T × ℂ), (∀ h ∈ H, h.1 ≠ 0) ∧
        ∀ ω₀ : V T →ₗ[ℝ] ℂ, (∀ h ∈ H, ω₀ h.1 ≠ h.2) →
        ∀ SQ ∈ (simpleFinset ν hG hi).powerset,
          (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) →
            HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀
              (regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀)) ∧
          ((∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j j',
              (∃ a ∈ A₀, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
                (l₁ SQ S j) (l₂ SQ S j') X).re = a X) ∧
              ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S
                (l₁ SQ S j) (l₂ SQ S j') X).im| ≤ bound₀ X) →
            (∀ X, (ω₀ X).re = 0 ∧ |(ω₀ X).im| ≤ ∑ k, |b0.repr X k|) →
            ∃ p : V T → ℂ, Langlands.Analysis.IsPolyExpWithin B l₀ p ∧
              ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) →
                regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀ =
                  p Tp) := by
    intro k₁ k₂ l₁ l₂ f₁ f₂ φ ψ hdat
    have hex : ∀ SQ : Finset (characterLattice T), ∃ H : Finset (V T × ℂ),
        SQ ∈ (simpleFinset ν hG hi).powerset → (∀ h ∈ H, h.1 ≠ 0) ∧
        ∀ ω₀ : V T →ₗ[ℝ] ℂ, (∀ h ∈ H, ω₀ h.1 ≠ h.2) →
          (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) →
            HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀
              (regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀)) ∧
          ((∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j j',
              (∃ a ∈ A₀, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
                (l₁ SQ S j) (l₂ SQ S j') X).re = a X) ∧
              ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S
                (l₁ SQ S j) (l₂ SQ S j') X).im| ≤ bound₀ X) →
            (∀ X, (ω₀ X).re = 0 ∧ |(ω₀ X).im| ≤ ∑ k, |b0.repr X k|) →
            ∃ p : V T → ℂ, Langlands.Analysis.IsPolyExpWithin B l₀ p ∧
              ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) →
                regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φ SQ) (ψ SQ) ω₀ =
                  p Tp) := by
      intro SQ
      by_cases hSQ : SQ ∈ (simpleFinset ν hG hi).powerset
      · have hsub := Finset.mem_powerset.mp hSQ
        obtain ⟨hk1, hk2, ha1, ha2, hS⟩ := hdat SQ hSQ
        refine ⟨Hfun SQ (k₁ SQ) (k₂ SQ) (l₁ SQ) (l₂ SQ), fun _ =>
          ⟨hHfun0 SQ (k₁ SQ) (k₂ SQ) (l₁ SQ) (l₂ SQ), fun ω₀ hω₀ => ?_⟩⟩
        obtain ⟨hvals, p, hp, hpeq⟩ := hl₀ SQ hsub (k₁ SQ) (k₂ SQ) hk1 hk2 (l₁ SQ) (l₂ SQ)
          (φ SQ) (ψ SQ) ha1 ha2 (f₁ SQ) (f₂ SQ)
          (fun S hS' => (hS S hS').1) (fun S hS' => (hS S hS').2.1)
          (fun S hS' => (hS S hS').2.2.1) (fun S hS' => (hS S hS').2.2.2) ω₀ hω₀
        refine ⟨fun Tp hTp => ?_, fun hcross hω => ⟨p, hp.mono_exponents ?_, hpeq⟩⟩
        · obtain ⟨v0, hv0⟩ := hvals Tp hTp
          obtain ⟨huniq, -, -, -⟩ := (hB SQ hsub Tp).1 (φ SQ) (ψ SQ) ha1 ha2
          rw [huniq ω₀ v0 hv0]
          exact hv0
        · rintro ℓ ⟨SQ', hSQ', S, hS', j, j', rfl⟩
          have hSS : S ≤ 𝓕.finsetIndex SQ := le_trans hS' (finsetIndex_mono hSQ')
          obtain ⟨⟨a, ha, hre⟩, him⟩ := hcross S hSS j j'
          have hSQ'mem : SQ' ∈ (simpleFinset ν hG hi).powerset :=
            Finset.mem_powerset.mpr (hSQ'.trans hsub)
          refine ⟨⟨a, ha, fun X => ?_⟩, fun X => ?_⟩
          · show (ω₀ (L SQ' X) + _).re = a X
            rw [Complex.add_re, (hω (L SQ' X)).1, hre X, zero_add]
          · show |(ω₀ (L SQ' X) + _).im| ≤ bound X
            rw [Complex.add_im]
            calc _ ≤ |(ω₀ (L SQ' X)).im| + |(truncatedInnerProductExponent F i ν hG hi hν D S
                  (l₁ SQ S j) (l₂ SQ S j') X).im| := abs_add_le _ _
              _ ≤ ∑ k, |b0.repr (L SQ' X) k| + bound₀ X := add_le_add (hω _).2 (him X)
              _ ≤ bound X := by
                rw [add_comm]
                exact add_le_add le_rfl (Finset.single_le_sum
                  (f := fun SQ => ∑ k, |b0.repr (L SQ X) k|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hSQ'mem)
      · exact ⟨∅, fun h => absurd h hSQ⟩
    choose Hf hHf using hex
    refine ⟨(simpleFinset ν hG hi).powerset.biUnion Hf, ?_, ?_⟩
    · intro h hh
      obtain ⟨SQ, hSQ, hh'⟩ := Finset.mem_biUnion.mp hh
      exact (hHf SQ hSQ).1 h hh'
    · intro ω₀ hω₀ SQ hSQ
      exact (hHf SQ hSQ).2 ω₀ (fun h hh => hω₀ h (Finset.mem_biUnion.mpr ⟨SQ, hSQ, hh⟩))
  -- the data at a pair `x` in general position
  refine ⟨A₀, hA₀, ∑ _SQ ∈ (simpleFinset ν hG hi).powerset, (l₀ + l₀ + l₀),
    max cA (max cP (max cS cB)), bound, Z, hZ, ?_⟩
  intro x hxC hxZ hden
  obtain ⟨hautE, hautE', φM, φE, ψM, ψE, kM, kE, kM', kE', lamM, lamE, lamM', lamE', fM, fE, fM',
    fE', hSQ, hval⟩ := hmain x hxC hxZ hden
  obtain ⟨H1, hH1, hP1⟩ := hpairH kM kM' lamM lamM' fM fM' φM ψM fun SQ hSQ' => by
    obtain ⟨hk, a1, -, a3, -, -, -, hS⟩ := hSQ SQ hSQ'
    exact ⟨fun S => (hk S).1, fun S => (hk S).2.2.1, a1, a3, fun S hS' => by
      obtain ⟨o1, -, o3, -, c1, -, c3, -, -⟩ := hS S hS'
      exact ⟨o1, o3, c1, c3⟩⟩
  obtain ⟨H2, hH2, hP2⟩ := hpairH kM kE' lamM lamE' fM fE' φM ψE fun SQ hSQ' => by
    obtain ⟨hk, a1, -, -, a4, -, -, hS⟩ := hSQ SQ hSQ'
    exact ⟨fun S => (hk S).1, fun S => (hk S).2.2.2, a1, a4, fun S hS' => by
      obtain ⟨o1, -, -, o4, c1, -, -, c4, -⟩ := hS S hS'
      exact ⟨o1, o4, c1, c4⟩⟩
  obtain ⟨H3, hH3, hP3⟩ := hpairH kE kM' lamE lamM' fE fM' φE ψM fun SQ hSQ' => by
    obtain ⟨hk, -, a2, a3, -, -, -, hS⟩ := hSQ SQ hSQ'
    exact ⟨fun S => (hk S).2.1, fun S => (hk S).2.2.1, a2, a3, fun S hS' => by
      obtain ⟨-, o2, o3, -, -, c2, c3, -, -⟩ := hS S hS'
      exact ⟨o2, o3, c2, c3⟩⟩
  obtain ⟨H4, hH4, hP4⟩ := hpairH kE kE' lamE lamE' fE fE' φE ψE fun SQ hSQ' => by
    obtain ⟨hk, -, a2, -, a4, -, -, hS⟩ := hSQ SQ hSQ'
    exact ⟨fun S => (hk S).2.1, fun S => (hk S).2.2.2, a2, a4, fun S hS' => by
      obtain ⟨-, o2, -, o4, -, c2, -, c4, -⟩ := hS S hS'
      exact ⟨o2, o4, c2, c4⟩⟩
  -- Corollary 2 for the three cross pairs
  have hcross2 : ∀ SQ ∈ (simpleFinset ν hG hi).powerset, ∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j j',
      (∃ a ∈ A₀, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
        (lamM SQ S j) (lamE' SQ S j') X).re = a X) ∧
      ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S
        (lamM SQ S j) (lamE' SQ S j') X).im| ≤ bound₀ X := by
    intro SQ hSQ' S hS' j j'
    obtain ⟨-, -, -, -, -, -, -, hS⟩ := hSQ SQ hSQ'
    obtain ⟨-, -, -, -, -, -, -, -, hx⟩ := hS S hS'
    exact hx _ _ (Or.inl ⟨⟨j, rfl⟩, j', rfl⟩)
  have hcross3 : ∀ SQ ∈ (simpleFinset ν hG hi).powerset, ∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j j',
      (∃ a ∈ A₀, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
        (lamE SQ S j) (lamM' SQ S j') X).re = a X) ∧
      ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S
        (lamE SQ S j) (lamM' SQ S j') X).im| ≤ bound₀ X := by
    intro SQ hSQ' S hS' j j'
    obtain ⟨-, -, -, -, -, -, -, hS⟩ := hSQ SQ hSQ'
    obtain ⟨-, -, -, -, -, -, -, -, hx⟩ := hS S hS'
    exact hx _ _ (Or.inr (Or.inl ⟨⟨j, rfl⟩, j', rfl⟩))
  have hcross4 : ∀ SQ ∈ (simpleFinset ν hG hi).powerset, ∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j j',
      (∃ a ∈ A₀, ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
        (lamE SQ S j) (lamE' SQ S j') X).re = a X) ∧
      ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S
        (lamE SQ S j) (lamE' SQ S j') X).im| ≤ bound₀ X := by
    intro SQ hSQ' S hS' j j'
    obtain ⟨-, -, -, -, -, -, -, hS⟩ := hSQ SQ hSQ'
    obtain ⟨-, -, -, -, -, -, -, -, hx⟩ := hS S hS'
    exact hx _ _ (Or.inr (Or.inr ⟨⟨j, rfl⟩, j', rfl⟩))
  -- a sequence `ω_n → 0` of imaginary parameters avoiding all exceptional hyperplanes
  have hHall : ∀ h ∈ H1 ∪ H2 ∪ H3 ∪ H4, h.1 ≠ 0 := by
    intro h hh
    simp only [Finset.mem_union] at hh
    rcases hh with ((hh | hh) | hh) | hh
    exacts [hH1 h hh, hH2 h hh, hH3 h hh, hH4 h hh]
  obtain ⟨ωr, hωr⟩ := Langlands.Analysis.exists_linearForm_ne_zero_of_finset
    ((H1 ∪ H2 ∪ H3 ∪ H4).image Prod.fst) (by
      intro X hX
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hX
      exact hHall h hh)
  let S0 : ℝ := ∑ k, |ωr (b0 k)|
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := 1 / (1 + S0)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hεS : ε * S0 ≤ 1 := by
    show 1 / (1 + S0) * S0 ≤ 1
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  let ωc : V T →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ωr
  have hωc : ∀ X, ωc X = (ωr X : ℂ) := fun X => Complex.ofRealCLM_apply _
  let t : ℕ → ℂ := fun n => Complex.I * ((ε / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have h1 := ((Complex.continuous_ofReal.tendsto 0).comp h0).const_mul Complex.I
    rw [Complex.ofReal_zero, mul_zero] at h1
    exact h1
  have htval : ∀ n X, (t n • ωc) X = t n * (ωr X : ℂ) := fun n X => by
    rw [LinearMap.smul_apply, hωc, smul_eq_mul]
  have hev : ∀ h ∈ H1 ∪ H2 ∪ H3 ∪ H4, ∀ᶠ n in atTop, (t n • ωc) h.1 ≠ h.2 := by
    intro h hh
    have ha : (ωr h.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hωr h.1 (Finset.mem_image_of_mem _ hh))
    by_cases h2 : h.2 = 0
    · refine Filter.Eventually.of_forall fun n => ?_
      rw [htval, h2]
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) ha
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hε.ne' (by positivity))
    · have h3 := ht.mul_const (ωr h.1 : ℂ)
      rw [zero_mul] at h3
      exact (h3.eventually_ne (Ne.symm h2)).mono fun n hn => by rw [htval]; exact hn
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset (H1 ∪ H2 ∪ H3 ∪ H4)).mpr hev)
  have hoff : ∀ n, ∀ h ∈ H1 ∪ H2 ∪ H3 ∪ H4, (t (n + N₀) • ωc) h.1 ≠ h.2 :=
    fun n => hN₀ (n + N₀) (Nat.le_add_left _ _)
  have hoff1 : ∀ n, ∀ h ∈ H1, (t (n + N₀) • ωc) h.1 ≠ h.2 := fun n h hh =>
    hoff n h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hh)))
  have hoff2 : ∀ n, ∀ h ∈ H2, (t (n + N₀) • ωc) h.1 ≠ h.2 := fun n h hh =>
    hoff n h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh)))
  have hoff3 : ∀ n, ∀ h ∈ H3, (t (n + N₀) • ωc) h.1 ≠ h.2 := fun n h hh =>
    hoff n h (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hoff4 : ∀ n, ∀ h ∈ H4, (t (n + N₀) • ωc) h.1 ≠ h.2 := fun n h hh =>
    hoff n h (Finset.mem_union_right _ hh)
  have ht' : Tendsto (fun n => t (n + N₀)) atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N₀)
  have key : ∀ r w : ℝ, (Complex.I * (r : ℂ) * (w : ℂ)).re = 0 ∧
      (Complex.I * (r : ℂ) * (w : ℂ)).im = r * w := by
    intro r w
    constructor <;> simp [Complex.mul_re, Complex.mul_im]
  have hωbd : ∀ n X, ((t (n + N₀) • ωc) X).re = 0 ∧
      |((t (n + N₀) • ωc) X).im| ≤ ∑ k, |b0.repr X k| := by
    intro n X
    obtain ⟨k1, k2⟩ := key (ε / (((n + N₀ : ℕ) : ℝ) + 1)) (ωr X)
    have hr0 : 0 ≤ ε / (((n + N₀ : ℕ) : ℝ) + 1) := div_nonneg hε.le (by positivity)
    have hrε : ε / (((n + N₀ : ℕ) : ℝ) + 1) ≤ ε := div_le_self hε.le (by
      have := Nat.cast_nonneg (α := ℝ) (n + N₀)
      linarith)
    rw [htval]
    refine ⟨k1, ?_⟩
    have k2' : (t (n + N₀) * (ωr X : ℂ)).im = ε / (((n + N₀ : ℕ) : ℝ) + 1) * ωr X := k2
    rw [k2', abs_mul, abs_of_nonneg hr0]
    calc ε / (((n + N₀ : ℕ) : ℝ) + 1) * |ωr X| ≤ ε * |ωr X| :=
          mul_le_mul_of_nonneg_right hrε (abs_nonneg _)
      _ ≤ ε * ((∑ k, |b0.repr X k|) * S0) :=
          mul_le_mul_of_nonneg_left (Langlands.Analysis.abs_linearForm_le b0 ωr X) hε.le
      _ = (∑ k, |b0.repr X k|) * (ε * S0) := by ring
      _ ≤ (∑ k, |b0.repr X k|) * 1 :=
          mul_le_mul_of_nonneg_left hεS (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = ∑ k, |b0.repr X k| := mul_one _
  -- the cone `T ∈ c₀ + 𝔞_0^+`
  have hcone : ∀ Tp : V T,
      (∀ α ∈ simpleRelativeRoots i ν, max cA (max cP (max cS cB)) < eval T α Tp) →
      (∀ α ∈ simpleRelativeRoots i ν, cA < eval T α Tp) ∧
      (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) ∧
      (∀ α ∈ simpleRelativeRoots i ν, cS < eval T α Tp) ∧
      (∀ α ∈ simpleRelativeRoots i ν, cB < eval T α Tp) := fun Tp hTp =>
    ⟨fun α hα => lt_of_le_of_lt (le_max_left _ _) (hTp α hα),
     fun α hα => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hTp α hα),
     fun α hα => lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)) (hTp α hα),
     fun α hα => lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)) (hTp α hα)⟩
  have hcone' : ∀ Tp : V T,
      (∀ a ∈ (simpleFinset ν hG hi).image (eval T), max cA (max cP (max cS cB)) < a Tp) →
      ∀ α ∈ simpleRelativeRoots i ν, max cA (max cP (max cS cB)) < eval T α Tp :=
    fun Tp hTp α hα => hTp _ (Finset.mem_image_of_mem _ (by simpa using hα))
  -- `J(T) = J_1(T, ω_n) + J_2(T, ω_n)`, by Lemma 5 (1) and sesquilinearity
  let J1 : ℕ → V T → ℂ := fun n Tp => ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
    (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) *
      regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ) (t (n + N₀) • ωc)
  let J2 : ℕ → V T → ℂ := fun n Tp => ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
    (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) *
      (regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
          (t (n + N₀) • ωc) +
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
          (t (n + N₀) • ωc) +
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
          (t (n + N₀) • ωc))
  let Jf : V T → ℂ := fun Tp => ∫ q, ΛE Tp (imaginaryParameter F _ (e J x.1)) q *
      (starRingEnd ℂ) (ΛE' Tp (imaginaryParameter F _ (e J' x.2)) q) ∂μQ
  have hsplit : ∀ n Tp, (∀ α ∈ simpleRelativeRoots i ν, max cA (max cP (max cS cB)) < eval T α Tp) →
      Jf Tp = J1 n Tp + J2 n Tp := by
    intro n Tp hTp
    obtain ⟨hTA, hTP, -, hTB⟩ := hcone Tp hTp
    have hval4 : ∀ SQ ∈ (simpleFinset ν hG hi).powerset,
        HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp
          (𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ (e J x.1))))
          (𝓕.constantTerm (𝓕.finsetIndex SQ) (E' (imaginaryParameter F _ (e J' x.2))))
          (t (n + N₀) • ωc)
          (regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ)
              (t (n + N₀) • ωc) +
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
              (t (n + N₀) • ωc) +
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
              (t (n + N₀) • ωc) +
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
              (t (n + N₀) • ωc)) := by
      intro SQ hSQ'
      have hsub := Finset.mem_powerset.mp hSQ'
      obtain ⟨-, a1, a2, a3, a4, hCT, hCT', -⟩ := hSQ SQ hSQ'
      have h11 := (hP1 _ (hoff1 n) SQ hSQ').1 Tp hTP
      have h12 := (hP2 _ (hoff2 n) SQ hSQ').1 Tp hTP
      have h21 := (hP3 _ (hoff3 n) SQ hSQ').1 Tp hTP
      have h22 := (hP4 _ (hoff4 n) SQ hSQ').1 Tp hTP
      have hsum := (hB SQ hsub Tp).2 hTB 2 2 ![φM SQ, φE SQ] ![ψM SQ, ψE SQ]
        (Fin.forall_fin_two.mpr ⟨a1, a2⟩) (Fin.forall_fin_two.mpr ⟨a3, a4⟩)
        (fun _ => 1) (fun _ => 1) (t (n + N₀) • ωc)
        ![![regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ)
              (t (n + N₀) • ωc),
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
              (t (n + N₀) • ωc)],
          ![regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
              (t (n + N₀) • ωc),
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
              (t (n + N₀) • ωc)]]
        (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h11, h12⟩,
          Fin.forall_fin_two.mpr ⟨h21, h22⟩⟩)
      convert hsum using 1
      · refine hCT.trans ?_
        funext y
        simp [Fin.sum_univ_two]
      · refine hCT'.trans ?_
        funext y
        simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two, add_assoc]
    have halt := hAlt' (E (imaginaryParameter F _ (e J x.1)))
      (E' (imaginaryParameter F _ (e J' x.2))) hautE hautE' Tp hTA (t (n + N₀) • ωc)
      (fun SQ hSQ' => ⟨_, hval4 SQ hSQ'⟩)
    have huniq4 : ∀ SQ ∈ (simpleFinset ν hG hi).powerset,
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp
          (𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ (e J x.1))))
          (𝓕.constantTerm (𝓕.finsetIndex SQ) (E' (imaginaryParameter F _ (e J' x.2))))
          (t (n + N₀) • ωc) =
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ)
            (t (n + N₀) • ωc) +
          regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
            (t (n + N₀) • ωc) +
          regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
            (t (n + N₀) • ωc) +
          regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
            (t (n + N₀) • ωc) := by
      intro SQ hSQ'
      have hsub := Finset.mem_powerset.mp hSQ'
      have hautCT := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hclosed 𝓕.top
        (𝓕.finsetIndex SQ) (𝓕.le_top _) _ hautE
      have hautCT' := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hclosed 𝓕.top
        (𝓕.finsetIndex SQ) (𝓕.le_top _) _ hautE'
      obtain ⟨huniq, -, -, -⟩ := (hB SQ hsub Tp).1 _ _ hautCT hautCT'
      exact huniq _ _ (hval4 SQ hSQ')
    calc Jf Tp = ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
          (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) *
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp
              (𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ (e J x.1))))
              (𝓕.constantTerm (𝓕.finsetIndex SQ) (E' (imaginaryParameter F _ (e J' x.2))))
              (t (n + N₀) • ωc) := halt.symm
      _ = ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
          (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) *
            (regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ)
                (t (n + N₀) • ωc) +
              regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
                (t (n + N₀) • ωc) +
              regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
                (t (n + N₀) • ωc) +
              regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
                (t (n + N₀) • ωc)) :=
          Finset.sum_congr rfl fun SQ hSQ' => by rw [huniq4 SQ hSQ']
      _ = J1 n Tp + J2 n Tp := by
          simp only [J1, J2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun SQ _ => by ring
  -- `J_1(T, ω_n) → J_1(T, 0) = M(T)`, by holomorphy at `ω = 0` and Proposition 5
  have hJ1 : ∀ Tp, (∀ α ∈ simpleRelativeRoots i ν, max cA (max cP (max cS cB)) < eval T α Tp) →
      Tendsto (fun n => J1 n Tp) atTop (𝓝 (mainTerm Tp (imaginaryParameter F _ (e J x.1))
        (imaginaryParameter F _ (e J' x.2)))) := by
    intro Tp hTp
    obtain ⟨-, -, hTS, -⟩ := hcone Tp hTp
    obtain ⟨vM, hvM, hvMsum⟩ := hval Tp hTS
    have hlim : Tendsto (fun n => J1 n Tp) atTop (𝓝 (∑ SQ ∈ (simpleFinset ν hG hi).powerset,
        (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) * vM SQ)) := by
      refine tendsto_finsetSum _ fun SQ hSQ' => Tendsto.const_mul _ ?_
      have hsub := Finset.mem_powerset.mp hSQ'
      obtain ⟨-, a1, -, a3, -, -, -, -⟩ := hSQ SQ hSQ'
      obtain ⟨huniq, hopen, hhol, -⟩ := (hB SQ hsub Tp).1 (φM SQ) (ψM SQ) a1 a3
      have h0 := Langlands.Analysis.tendsto_comp_add_smul_of_isHolomorphicInCoordinatesOn
        hopen hhol (x₀ := 0) ⟨vM SQ, hvM SQ hSQ'⟩ ωc ht'
      rw [huniq 0 (vM SQ) (hvM SQ hSQ')] at h0
      simpa only [zero_add] using h0
    rw [hvMsum] at hlim
    exact hlim
  have hJ2 : ∀ Tp, (∀ α ∈ simpleRelativeRoots i ν, max cA (max cP (max cS cB)) < eval T α Tp) →
      Tendsto (fun n => J2 n Tp) atTop (𝓝 (Jf Tp - mainTerm Tp
        (imaginaryParameter F _ (e J x.1)) (imaginaryParameter F _ (e J' x.2)))) := by
    intro Tp hTp
    refine ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Jf Tp) atTop (𝓝 (Jf Tp))).sub
      (hJ1 Tp hTp)).congr fun n => ?_
    rw [hsplit n Tp hTp]
    ring
  -- `J_2(T, ω_n)` is polynomial exponential, by Lemma 5 (2) for the three cross pairs
  have hJ2pe : ∀ n, ∃ (p : ℕ) (lam : Fin p → V T →ₗ[ℝ] ℂ) (deg : Fin p → ℕ)
      (P : Fin p → V T → ℂ),
      (∀ j, ∃ a ∈ A₀, ∀ v, (lam j v).re = a v) ∧ (∀ j v, |(lam j v).im| ≤ bound v) ∧
      (∀ j, P j ∈ polynomialFunctions (V T) (deg j)) ∧
      ∑ j, (deg j + 1) ≤ ∑ _SQ ∈ (simpleFinset ν hG hi).powerset, (l₀ + l₀ + l₀) ∧
      ∀ v, (∀ a ∈ (simpleFinset ν hG hi).image (eval T), max cA (max cP (max cS cB)) < a v) →
        J2 n v = ∑ j, P j v * Complex.exp (lam j v) := by
    intro n
    have hex : ∀ SQ ∈ (simpleFinset ν hG hi).powerset, ∃ p : V T → ℂ,
        Langlands.Analysis.IsPolyExpWithin B (l₀ + l₀ + l₀) p ∧
        ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, cP < eval T α Tp) →
          regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψE SQ)
              (t (n + N₀) • ωc) +
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψM SQ)
              (t (n + N₀) • ωc) +
            regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φE SQ) (ψE SQ)
              (t (n + N₀) • ωc) = p Tp := by
      intro SQ hSQ'
      obtain ⟨p2, hp2, hq2⟩ := (hP2 _ (hoff2 n) SQ hSQ').2 (hcross2 SQ hSQ') (hωbd n)
      obtain ⟨p3, hp3, hq3⟩ := (hP3 _ (hoff3 n) SQ hSQ').2 (hcross3 SQ hSQ') (hωbd n)
      obtain ⟨p4, hp4, hq4⟩ := (hP4 _ (hoff4 n) SQ hSQ').2 (hcross4 SQ hSQ') (hωbd n)
      refine ⟨fun v => p2 v + p3 v + p4 v, (hp2.add' hp3).add' hp4, fun Tp hTp => ?_⟩
      rw [hq2 Tp hTp, hq3 Tp hTp, hq4 Tp hTp]
    choose! pf hpf hpfeq using hex
    obtain ⟨mm, lam, deg, P, hlam, hP, hd, hfe⟩ := Langlands.Analysis.IsPolyExpWithin.sum'
      (simpleFinset ν hG hi).powerset (fun _ => l₀ + l₀ + l₀)
      (fun SQ v => (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SQ.card) * pf SQ v)
      (fun SQ hSQ' => (hpf SQ hSQ').const_mul' _)
    refine ⟨mm, lam, deg, P, fun j => (hlam j).1, fun j v => (hlam j).2 v, hP, hd,
      fun v hv => ?_⟩
    rw [← hfe v]
    have hvP : ∀ α ∈ simpleRelativeRoots i ν, cP < eval T α v := (hcone v (hcone' v hv)).2.1
    exact Finset.sum_congr rfl fun SQ hSQ' => by rw [hpfeq SQ hSQ' v hvP]
  -- the first limit, by Lemma 1
  obtain ⟨p, lam, deg, P, h1, h2, h3, h4, h5⟩ :=
    Langlands.Analysis.exists_polyExp_of_tendsto_on_cone hLemma A₀ bound
      (∑ _SQ ∈ (simpleFinset ν hG hi).powerset, (l₀ + l₀ + l₀))
      ((simpleFinset ν hG hi).image (eval T)) (max cA (max cP (max cS cB))) J2
      (fun Tp => Jf Tp - mainTerm Tp (imaginaryParameter F _ (e J x.1))
        (imaginaryParameter F _ (e J' x.2))) hJ2pe (fun Tp hTp => hJ2 Tp (hcone' Tp hTp))
  refine ⟨p, lam, deg, P, h1, h2, h3, h4, fun Tp hTp => h5 Tp ?_⟩
  intro a ha
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
  exact hTp α (by simpa using hα)

end Langlands.Global
