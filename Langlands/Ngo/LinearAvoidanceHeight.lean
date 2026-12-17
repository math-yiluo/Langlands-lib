import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-! # Height of a closed cone avoiding a linear subspace

Let `W` be a finite-dimensional vector space over a field `k` and `Z` a closed subset of
`Spec (Sym_k W)`, stable under nonzero scaling of points with values in field extensions. If
`Z` meets the span of `v_1, …, v_m ∈ W^*` only at the origin, then every point of `Z` has
height at least `m` (`le_height_of_avoids`, `three_le_height_of_avoids`).

The proof cuts the cone over the line through a point by the `dim W` equations
`w_j = ∑ i, t_i v_i(w_j)` in `(Sym_k W ⧸ Q)[t_1, …, t_m]` and compares Krull's height
theorem with the dimension formula for domains of finite type over a field.
-/

noncomputable section

universe u

open Polynomial

namespace Langlands.Ngo

section

variable (k : Type u) [Field k] (W : Type u) [AddCommGroup W] [Module k W]

/-- The point of `Spec (Sym_k W)` given by a point `φ : W →ₗ[k] K` of the dual with values in
a field extension: the kernel of the evaluation `Sym_k W → K` extending `φ`. -/
abbrev evalPoint {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) :
    PrimeSpectrum (SymmetricAlgebra k W) :=
  ⟨RingHom.ker (SymmetricAlgebra.lift φ), RingHom.ker_isPrime _⟩

variable {k W}

/-- Every algebra map out of the symmetric algebra is the evaluation at its restriction. -/
theorem lift_comp_ι_eq {A : Type*} [CommRing A] [Algebra k A]
    (χ : SymmetricAlgebra k W →ₐ[k] A) :
    SymmetricAlgebra.lift (χ.toLinearMap ∘ₗ SymmetricAlgebra.ι k W) = χ :=
  SymmetricAlgebra.algHom_ext (by rw [SymmetricAlgebra.lift_comp_ι]; rfl)

/-- The point given by the restriction of an algebra map to a field is its kernel. -/
theorem evalPoint_asIdeal_comp_ι {K : Type u} [Field K] [Algebra k K]
    (χ : SymmetricAlgebra k W →ₐ[k] K) :
    (evalPoint k W (χ.toLinearMap ∘ₗ SymmetricAlgebra.ι k W)).asIdeal = RingHom.ker χ := by
  change RingHom.ker (SymmetricAlgebra.lift (χ.toLinearMap ∘ₗ SymmetricAlgebra.ι k W)) = _
  rw [lift_comp_ι_eq]

variable (k W) [Module.Finite k W]

instance : Algebra.FiniteType k (SymmetricAlgebra k W) :=
  Algebra.FiniteType.equiv inferInstance
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis k W)).symm

instance : IsNoetherianRing (SymmetricAlgebra k W) :=
  Algebra.FiniteType.isNoetherianRing k _

/-- The coordinate ring of a finite-dimensional vector space has dimension its dimension. -/
theorem ringKrullDim_symmetricAlgebra :
    ringKrullDim (SymmetricAlgebra k W) = Module.finrank k W := by
  rw [ringKrullDim_eq_of_ringEquiv
      (SymmetricAlgebra.equivMvPolynomial (Module.finBasis k W)).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

end

section Line

variable {k : Type u} [Field k] {W : Type u} [AddCommGroup W] [Module k W]

/-- Evaluation commutes with composition by algebra maps. -/
theorem lift_comp_eq {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (φ : W →ₗ[k] A) :
    SymmetricAlgebra.lift (g.toLinearMap ∘ₗ φ) = g.comp (SymmetricAlgebra.lift φ) :=
  SymmetricAlgebra.algHom_ext (by
    ext w
    simp [SymmetricAlgebra.lift_ι_apply])

/-- Points do not change under an injective algebra map of the values. -/
theorem evalPoint_comp_injective {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
    (g : K →ₐ[k] L) (φ : W →ₗ[k] K) :
    evalPoint k W (g.toLinearMap ∘ₗ φ) = evalPoint k W φ := by
  ext1
  change RingHom.ker (SymmetricAlgebra.lift (g.toLinearMap ∘ₗ φ)) = _
  rw [lift_comp_eq]
  exact RingHom.ker_comp_of_injective _ g.toRingHom.injective

/-- The line through a point `φ`: the evaluation `Sym_k W → K[X]` at `w ↦ X · φ w`. -/
def lineMap {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) :
    SymmetricAlgebra k W →ₐ[k] K[X] :=
  SymmetricAlgebra.lift ((X : K[X]) • ((IsScalarTower.toAlgHom k K K[X]).toLinearMap ∘ₗ φ))

theorem lineMap_ι {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) (w : W) :
    lineMap φ (SymmetricAlgebra.ι k W w) = X * C (φ w) := by
  simp [lineMap, SymmetricAlgebra.lift_ι_apply]

/-- At `X = 1` the line passes through `φ`. -/
theorem ker_lineMap_le {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) :
    RingHom.ker (lineMap φ) ≤ (evalPoint k W φ).asIdeal := by
  have h : ((Polynomial.aeval (1 : K)).restrictScalars k).comp (lineMap φ) =
      SymmetricAlgebra.lift φ :=
    SymmetricAlgebra.algHom_ext (by ext w; simp [lineMap_ι])
  intro f hf
  change SymmetricAlgebra.lift φ f = 0
  rw [← h]
  simp only [AlgHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero]

/-- At `X = 0` the line passes through the origin. -/
theorem ker_lineMap_le_ker_algebraMapInv {K : Type u} [Field K] [Algebra k K]
    (φ : W →ₗ[k] K) :
    RingHom.ker (lineMap φ) ≤ RingHom.ker (SymmetricAlgebra.algebraMapInv (R := k) (M := W)) := by
  have h : ((Polynomial.aeval (0 : K)).restrictScalars k).comp (lineMap φ) =
      (Algebra.ofId k K).comp SymmetricAlgebra.algebraMapInv :=
    SymmetricAlgebra.algHom_ext (by ext w; simp [lineMap_ι, SymmetricAlgebra.algebraMapInv_ι])
  intro f hf
  have h1 : (Algebra.ofId k K) (SymmetricAlgebra.algebraMapInv f) = 0 := by
    rw [← AlgHom.comp_apply, ← h]
    simp only [AlgHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero]
  exact (RingHom.mem_ker).2 ((map_eq_zero_iff _ (Algebra.ofId k K).toRingHom.injective).1 h1)

/-- The kernel of the line map, a point of `Spec (Sym_k W)`. -/
abbrev linePoint {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) :
    PrimeSpectrum (SymmetricAlgebra k W) :=
  ⟨RingHom.ker (lineMap φ), RingHom.ker_isPrime _⟩

/-- A set stable under nonzero scaling contains the generic point of the line through each of
its points. -/
theorem linePoint_mem {Z : Set (PrimeSpectrum (SymmetricAlgebra k W))}
    (hscale : ∀ (K : Type u) [Field K] [Algebra k K] (φ : W →ₗ[k] K) (c : K), c ≠ 0 →
      evalPoint k W φ ∈ Z → evalPoint k W (c • φ) ∈ Z)
    {K : Type u} [Field K] [Algebra k K] (φ : W →ₗ[k] K) (hφ : evalPoint k W φ ∈ Z) :
    linePoint φ ∈ Z := by
  let L := FractionRing K[X]
  let g : K[X] →ₐ[k] L := IsScalarTower.toAlgHom k K[X] L
  have hg : Function.Injective g := IsFractionRing.injective K[X] L
  let c : L := g X
  have hc : c ≠ 0 := (map_ne_zero_iff _ hg).2 X_ne_zero
  have h1 : evalPoint k W ((g.comp (IsScalarTower.toAlgHom k K K[X])).toLinearMap ∘ₗ φ) ∈ Z := by
    rwa [evalPoint_comp_injective]
  have h2 := hscale L _ c hc h1
  have h3 : c • ((g.comp (IsScalarTower.toAlgHom k K K[X])).toLinearMap ∘ₗ φ) =
      g.toLinearMap ∘ₗ ((X : K[X]) • ((IsScalarTower.toAlgHom k K K[X]).toLinearMap ∘ₗ φ)) := by
    ext w
    simp only [c, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, smul_eq_mul, map_mul]
  rw [h3] at h2
  convert h2 using 1
  ext1
  change _ = RingHom.ker (SymmetricAlgebra.lift (g.toLinearMap ∘ₗ _))
  rw [lift_comp_eq]
  exact (RingHom.ker_comp_of_injective _ hg).symm

end Line

section Cut

variable {k : Type u} [Field k] {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k W]
  {A : Type u} [CommRing A] [Algebra k A] {m : ℕ}

omit [Module.Finite k W] in
/-- Evaluation of `A[t_1, …, t_m]` at the origin, along an augmentation `ε : A → k`. -/
abbrev cutOrigin (m : ℕ) (ε : A →ₐ[k] k) : MvPolynomial (Fin m) A →+* k :=
  MvPolynomial.eval₂Hom ε.toRingHom 0

/-- The equations `w_j = ∑ i, t_i v_i(w_j)` in `A[t_1, …, t_m]` for the basis vectors `w_j` of
`W`, where `ρ : Sym_k W → A` interprets the coordinates. -/
abbrev cutGen (ρ : SymmetricAlgebra k W →ₐ[k] A) (v : Fin m → (W →ₗ[k] k))
    (j : Fin (Module.finrank k W)) : MvPolynomial (Fin m) A :=
  MvPolynomial.C (ρ (SymmetricAlgebra.ι k W (Module.finBasis k W j))) -
    ∑ i, MvPolynomial.C (algebraMap k A (v i (Module.finBasis k W j))) * MvPolynomial.X i

theorem cutGen_mem_ker (ρ : SymmetricAlgebra k W →ₐ[k] A) (ε : A →ₐ[k] k)
    (hε : ε.comp ρ = SymmetricAlgebra.algebraMapInv) (v : Fin m → (W →ₗ[k] k))
    (j : Fin (Module.finrank k W)) :
    cutGen ρ v j ∈ RingHom.ker (cutOrigin m ε) := by
  have h : ε (ρ (SymmetricAlgebra.ι k W (Module.finBasis k W j))) = 0 := by
    rw [← AlgHom.comp_apply, hε, SymmetricAlgebra.algebraMapInv_ι]
  simp [RingHom.mem_ker, cutGen, h]

omit [Module.Finite k W] in
theorem cutOrigin_surjective (ε : A →ₐ[k] k) : Function.Surjective (cutOrigin m ε) := fun c =>
  ⟨MvPolynomial.C (algebraMap k A c), by simp⟩

/-- Every prime containing the equations `w_j = ∑ i, t_i v_i(w_j)` contains the ideal of the
origin, provided every point specializing from `ker ρ` lies in a set `Z` that meets the span of the
`v_i` only at the origin. -/
theorem ker_cutOrigin_le {Z : Set (PrimeSpectrum (SymmetricAlgebra k W))}
    (v : Fin m → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin m → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    (ρ : SymmetricAlgebra k W →ₐ[k] A) (hρ : Function.Surjective ρ)
    (hρZ : ∀ x : PrimeSpectrum (SymmetricAlgebra k W), RingHom.ker ρ ≤ x.asIdeal → x ∈ Z)
    (ε : A →ₐ[k] k) (hε : ε.comp ρ = SymmetricAlgebra.algebraMapInv)
    (q : Ideal (MvPolynomial (Fin m) A)) [q.IsPrime]
    (hq : Ideal.span (Set.range (cutGen ρ v)) ≤ q) :
    RingHom.ker (cutOrigin m ε) ≤ q := by
  classical
  let π : MvPolynomial (Fin m) A →ₐ[k] q.ResidueField :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin m) A) q.ResidueField
  let χ : SymmetricAlgebra k W →ₐ[k] q.ResidueField :=
    π.comp ((IsScalarTower.toAlgHom k A (MvPolynomial (Fin m) A)).comp ρ)
  have hgen : ∀ j, π (cutGen ρ v j) = 0 := fun j =>
    Ideal.algebraMap_residueField_eq_zero.2 (hq (Ideal.subset_span ⟨j, rfl⟩))
  have hχ : χ.toLinearMap ∘ₗ SymmetricAlgebra.ι k W =
      ∑ i, π (MvPolynomial.X i) • (Algebra.linearMap k q.ResidueField).comp (v i) := by
    refine (Module.finBasis k W).ext fun j => ?_
    have h := hgen j
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul]
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, mul_comm]
    congr 1
  have hmem : evalPoint k W (χ.toLinearMap ∘ₗ SymmetricAlgebra.ι k W) ∈ Z := by
    refine hρZ _ ?_
    rw [evalPoint_asIdeal_comp_ι]
    intro f hf
    simp [χ, RingHom.mem_ker, (RingHom.mem_ker).1 hf]
  rw [hχ] at hmem
  have hX : ∀ i, π (MvPolynomial.X i) = 0 := congrFun (havoid _ _ hmem)
  have hχ0 : χ = (Algebra.ofId k q.ResidueField).comp SymmetricAlgebra.algebraMapInv := by
    apply SymmetricAlgebra.algHom_ext
    ext w
    have h := LinearMap.congr_fun hχ w
    simp only [hX, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply] at h
    simpa [SymmetricAlgebra.algebraMapInv_ι] using h
  have hπ : (π : MvPolynomial (Fin m) A →+* q.ResidueField) =
      (algebraMap k q.ResidueField).comp (cutOrigin m ε) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨s, rfl⟩ := hρ a
      have h1 := congrArg (fun F => F s) hχ0
      have h2 : ε (ρ s) = SymmetricAlgebra.algebraMapInv s := by rw [← AlgHom.comp_apply, hε]
      simpa [χ, h2] using h1
    · intro i
      simp [hX]
  intro f hf
  rw [← Ideal.ker_algebraMap_residueField q, RingHom.mem_ker]
  change (π : MvPolynomial (Fin m) A →+* q.ResidueField) f = 0
  rw [hπ, RingHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero]

/-- The ideal of the origin is a minimal prime over the `dim W` equations
`w_j = ∑ i, t_i v_i(w_j)`, so its height is at most `dim W` by Krull's height theorem. -/
theorem height_ker_cutOrigin_le {Z : Set (PrimeSpectrum (SymmetricAlgebra k W))}
    (v : Fin m → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin m → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    (ρ : SymmetricAlgebra k W →ₐ[k] A) (hρ : Function.Surjective ρ)
    (hρZ : ∀ x : PrimeSpectrum (SymmetricAlgebra k W), RingHom.ker ρ ≤ x.asIdeal → x ∈ Z)
    (ε : A →ₐ[k] k) (hε : ε.comp ρ = SymmetricAlgebra.algebraMapInv) [IsNoetherianRing A] :
    (RingHom.ker (cutOrigin m ε)).height ≤ Module.finrank k W := by
  classical
  have hmax : (RingHom.ker (cutOrigin m ε)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (cutOrigin_surjective ε)
  have hspan : Ideal.span (Set.range (cutGen ρ v)) ≤ RingHom.ker (cutOrigin m ε) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 (cutGen_mem_ker ρ ε hε v))
  have hmin : RingHom.ker (cutOrigin m ε) ∈
      (Ideal.span ((Finset.univ.image (cutGen (m := m) ρ v) :
        Finset (MvPolynomial (Fin m) A)) : Set (MvPolynomial (Fin m) A))).minimalPrimes := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨⟨hmax.isPrime, hspan⟩, fun q hq _ => ?_⟩
    have := hq.1
    exact ker_cutOrigin_le v havoid ρ hρ hρZ ε hε q hq.2
  calc (RingHom.ker (cutOrigin m ε)).height ≤ (Finset.univ.image (cutGen (m := m) ρ v)).card :=
        Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ Module.finrank k W := by
        exact_mod_cast (Finset.card_image_le.trans (by simp))

end Cut

section Main

/-- Arithmetic of the dimension count: from `n = ht Q + d`, `d + m = ht M` and `ht M ≤ n`
conclude `m ≤ ht Q`. -/
theorem natCast_le_of_dimension_count {n m : ℕ} {hQ hM : ℕ∞} {d : WithBot ℕ∞}
    (h1 : (n : WithBot ℕ∞) = hQ + d) (h2 : d + m = hM) (h3 : hM ≤ n) : (m : ℕ∞) ≤ hQ := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h1
  | coe e =>
    induction hQ using ENat.recTopCoe with
    | top => exact le_top
    | coe a =>
      induction e using ENat.recTopCoe with
      | top =>
        have : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_add, add_top] at h1
          exact_mod_cast h1
        exact absurd (WithBot.coe_injective this) (ENat.natCast_ne_top n)
      | coe b =>
        have h1' : n = a + b := by exact_mod_cast h1
        have h2' : ((b + m : ℕ) : ℕ∞) = hM := by exact_mod_cast h2
        rw [← h2'] at h3
        have h3' : b + m ≤ n := by exact_mod_cast h3
        exact_mod_cast (by omega : m ≤ a)

variable {k : Type u} [Field k] {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The dimension count in `A[t_1, …, t_m]`: `dim A + m = ht 𝔪 ≤ dim W` for the ideal `𝔪` of the
origin. -/
theorem ringKrullDim_add_le {Z : Set (PrimeSpectrum (SymmetricAlgebra k W))} {m : ℕ}
    (v : Fin m → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin m → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (ρ : SymmetricAlgebra k W →ₐ[k] A) (hρ : Function.Surjective ρ)
    (hρZ : ∀ x : PrimeSpectrum (SymmetricAlgebra k W), RingHom.ker ρ ≤ x.asIdeal → x ∈ Z)
    (ε : A →ₐ[k] k) (hε : ε.comp ρ = SymmetricAlgebra.algebraMapInv) :
    ∃ hM : ℕ∞, ringKrullDim A + m = hM ∧ hM ≤ Module.finrank k W := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType k (MvPolynomial (Fin m) A) := Algebra.FiniteType.trans
    (S := A) inferInstance inferInstance
  have hmax : (RingHom.ker (cutOrigin m ε)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (cutOrigin_surjective ε)
  refine ⟨(RingHom.ker (cutOrigin m ε)).height, ?_,
    height_ker_cutOrigin_le v havoid ρ hρ hρZ ε hε⟩
  have e := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k (MvPolynomial (Fin m) A) (RingHom.ker (cutOrigin m ε))
  rw [ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax), add_zero,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card,
    Fintype.card_fin] at e
  exact e

variable (k W)

/-- **Height of a closed cone avoiding a linear subspace.** Let `Z` be a closed subset of the
affine space `Spec (Sym_k W)` attached to a finite-dimensional vector space `W`, stable under
nonzero scaling of points with values in any field extension, and let `v_1, …, v_m` be points of
the dual `W →ₗ[k] k` such that the only point of `Z` (with values in any field extension) on their
span is the origin. Then every point of `Z` has height at least `m`. -/
theorem le_height_of_avoids {m : ℕ} (Z : Set (PrimeSpectrum (SymmetricAlgebra k W)))
    (hZ : IsClosed Z)
    (hscale : ∀ (K : Type u) [Field K] [Algebra k K] (φ : W →ₗ[k] K) (c : K), c ≠ 0 →
      evalPoint k W φ ∈ Z → evalPoint k W (c • φ) ∈ Z)
    (v : Fin m → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin m → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    (P : PrimeSpectrum (SymmetricAlgebra k W)) (hP : P ∈ Z) :
    (m : ℕ∞) ≤ P.asIdeal.height := by
  let φ : W →ₗ[k] P.asIdeal.ResidueField :=
    (IsScalarTower.toAlgHom k (SymmetricAlgebra k W) P.asIdeal.ResidueField).toLinearMap ∘ₗ
      SymmetricAlgebra.ι k W
  have hφ : evalPoint k W φ = P := by
    ext1
    rw [evalPoint_asIdeal_comp_ι]
    ext x
    rw [RingHom.mem_ker, IsScalarTower.coe_toAlgHom', Ideal.algebraMap_residueField_eq_zero]
  have hQZ : linePoint φ ∈ Z := linePoint_mem hscale φ (by rw [hφ]; exact hP)
  have hQP : RingHom.ker (lineMap φ) ≤ P.asIdeal := by
    have h := ker_lineMap_le φ
    rwa [hφ] at h
  have hQ0 := ker_lineMap_le_ker_algebraMapInv φ
  set Q := RingHom.ker (lineMap φ) with hQ
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Algebra.FiniteType k (SymmetricAlgebra k W ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have hρZ : ∀ x : PrimeSpectrum (SymmetricAlgebra k W),
      RingHom.ker (Ideal.Quotient.mkₐ k Q) ≤ x.asIdeal → x ∈ Z := by
    intro x hx
    have hx' : Q ≤ x.asIdeal := fun a ha => hx (by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha)
    exact hZ.stableUnderSpecialization ((PrimeSpectrum.le_iff_specializes _ _).1
      (show (linePoint φ).asIdeal ≤ x.asIdeal from hx')) hQZ
  obtain ⟨hM, h2, h3⟩ := ringKrullDim_add_le v havoid (Ideal.Quotient.mkₐ k Q)
    (Ideal.Quotient.mkₐ_surjective k Q) hρZ
    (Ideal.Quotient.liftₐ Q SymmetricAlgebra.algebraMapInv fun _ ha => (RingHom.mem_ker).1 (hQ0 ha))
    (Ideal.Quotient.liftₐ_comp _ _ _)
  have h1 := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k (SymmetricAlgebra k W) Q
  rw [ringKrullDim_symmetricAlgebra] at h1
  exact (natCast_le_of_dimension_count h1 h2 h3).trans (Ideal.height_mono hQP)

/-- The case of three vectors: a closed cone meeting a three-dimensional linear subspace only at
the origin has codimension at least three at each of its points. -/
theorem three_le_height_of_avoids (Z : Set (PrimeSpectrum (SymmetricAlgebra k W)))
    (hZ : IsClosed Z)
    (hscale : ∀ (K : Type u) [Field K] [Algebra k K] (φ : W →ₗ[k] K) (c : K), c ≠ 0 →
      evalPoint k W φ ∈ Z → evalPoint k W (c • φ) ∈ Z)
    (v : Fin 3 → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin 3 → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    (P : PrimeSpectrum (SymmetricAlgebra k W)) (hP : P ∈ Z) :
    3 ≤ P.asIdeal.height :=
  le_height_of_avoids k W Z hZ hscale v havoid P hP

/-- The local ring at a point of such a cone has dimension at least three. -/
theorem three_le_ringKrullDim_localization_of_avoids
    (Z : Set (PrimeSpectrum (SymmetricAlgebra k W))) (hZ : IsClosed Z)
    (hscale : ∀ (K : Type u) [Field K] [Algebra k K] (φ : W →ₗ[k] K) (c : K), c ≠ 0 →
      evalPoint k W φ ∈ Z → evalPoint k W (c • φ) ∈ Z)
    (v : Fin 3 → (W →ₗ[k] k))
    (havoid : ∀ (K : Type u) [Field K] [Algebra k K] (a : Fin 3 → K),
      evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z → a = 0)
    (P : PrimeSpectrum (SymmetricAlgebra k W)) (hP : P ∈ Z) :
    3 ≤ ringKrullDim (Localization.AtPrime P.asIdeal) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)]
  have h' : ((3 : ℕ∞) : WithBot ℕ∞) ≤ (P.asIdeal.height : WithBot ℕ∞) :=
    WithBot.coe_le_coe.2 (three_le_height_of_avoids k W Z hZ hscale v havoid P hP)
  simpa using h'

end Main

end Langlands.Ngo
