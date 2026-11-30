import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import Langlands.Correspondence.Laumon.PlaceValuationLocalization
import Langlands.Galois.Local.ResidueProjectionIntegers
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Conjugate completion choices at a point

Two completion choices `c` and `c'` at a point `z` of an integral scheme `C` induce valuations
of the separable closure of `K(C)`. If the ring of sections of the chart of `c` is a Dedekind
domain and the prime of `z` in it is nonzero, the two valuations differ by an automorphism `τ`
of `K(C)^sep` over `K(C)`: the valuation ring of `c` moved by `τ` is that of `c'`
(`PointCompletionChoice.exists_conj`). Such a `τ` carries the decomposition field of `c` onto
that of `c'`, so the completion datum of `c` transports along `τ` to a completion datum at the
place of `c'`, and the Swan conductor does not change
(`PointCompletionChoice.exists_datum_completionSwan_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Pointwise NNReal

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Valuations

variable {L : Type*} [Field L] {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂]

/-- Two valuations of a field with the same valuation ring have the same elements of value
less than one. -/
theorem valuation_lt_one_iff_of_le_one_iff {v₁ : Valuation L Γ₁} {v₂ : Valuation L Γ₂}
    (h : ∀ x, v₁ x ≤ 1 ↔ v₂ x ≤ 1) (x : L) : v₁ x < 1 ↔ v₂ x < 1 :=
  (Valuation.isEquiv_iff_val_le_one.mpr fun {y} => h y).lt_one_iff_lt_one

end Valuations

section Generic

variable {R K Ω : Type*} [CommRing R] [Field K] [Algebra R K] [Field Ω] [Algebra K Ω]
  [Algebra R Ω] [IsScalarTower R K Ω] {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂]

/-- An automorphism of `Ω` over `K` that preserves the valuation ring of a valuation `v` fixes
the centre `Q = {b | v b < 1}` of `v` on the integral closure of `R` in `Ω`. -/
theorem mem_stabilizer_of_valuation_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (Q : Ideal (integralClosure R Ω))
    (hv : ∀ b : integralClosure R Ω, v b ≤ 1 ∧ (b ∈ Q ↔ v b < 1)) (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ x, v (g x) ≤ 1 ↔ v x ≤ 1) : g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) Q := by
  have hlt : ∀ x, v (g x) < 1 ↔ v x < 1 :=
    valuation_lt_one_iff_of_le_one_iff (v₁ := v.comap (g : Ω →+* Ω)) (v₂ := v) hg
  rw [MulAction.mem_stabilizer_iff]
  ext b
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, (hv _).2, (hv b).2]
  have hb : ((g⁻¹ • b : integralClosure R Ω) : Ω) = g.symm b := rfl
  rw [hb, ← hlt, AlgEquiv.apply_symm_apply]

variable [IsDedekindDomain R] [IsFractionRing R K]

set_option maxHeartbeats 400000 in
/-- **Conjugate valuations.** Let `Ω` be a separable closure of the fraction field `K` of a
Dedekind domain `R`, `v` a valuation of `Ω` at most one on the integral closure `B` of `R` with
centre `Q`, and `v'` a valuation of `Ω` at most one on `R` with the same centre `Q ∩ R ≠ 0` on
`R`. Then `v ∘ τ⁻¹` and `v'` have the same valuation ring for some `τ ∈ Gal(Ω/K)`. -/
theorem exists_algEquiv_valuation_le_one_iff [IsSepClosure K Ω]
    (v : Valuation Ω Γ₁) (v' : Valuation Ω Γ₂) (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hv : ∀ b : integralClosure R Ω, v b ≤ 1 ∧ (b ∈ Q ↔ v b < 1))
    (hv' : ∀ a : R, v' (algebraMap R Ω a) ≤ 1 ∧
      (v' (algebraMap R Ω a) < 1 ↔ algebraMap R (integralClosure R Ω) a ∈ Q))
    {r : R} (hr : r ≠ 0) (hrQ : algebraMap R (integralClosure R Ω) r ∈ Q) :
    ∃ τ : Ω ≃ₐ[K] Ω, ∀ x, v (τ.symm x) ≤ 1 ↔ v' x ≤ 1 := by
  let B := integralClosure R Ω
  let S := v'.valuationSubring
  let fS : R →+* S := (algebraMap R Ω).codRestrict S.toSubring fun a ↦ (hv' a).1
  have hiB (b : B) : v' (b : Ω) ≤ 1 := by
    apply (Valuation.valuationSubring.integers v').isIntegral_iff_v_le_one.mp
    exact IsIntegral.map_of_comp_eq fS (RingHom.id Ω) (RingHom.ext fun a ↦ rfl) b.property
  let g : B →+* S := B.val.toRingHom.codRestrict S.toSubring hiB
  let P := (maximalIdeal S).comap g
  have : P.IsPrime := Ideal.comap_isPrime g _
  have hP (b : B) : b ∈ P ↔ v' (b : Ω) < 1 := v'.mem_maximalIdeal_iff
  have hQP : Q.comap (algebraMap R B) = P.comap (algebraMap R B) := by
    ext a
    change algebraMap R B a ∈ Q ↔ algebraMap R B a ∈ P
    rw [hP]
    exact (hv' a).2.symm
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/K) B := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro b
    have heq : MulAction.stabilizer Gal(Ω/K) b = MulAction.stabilizer Gal(Ω/K) (b : Ω) := by
      ext σ
      exact Subtype.ext_iff
    rw [heq]
    exact stabilizer_isOpen_of_isIntegral (b : Ω)
  have : Algebra.IsInvariant R B Gal(Ω/K) := by
    constructor
    intro b hb
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : Ω)).mpr
      (fun σ ↦ congrArg Subtype.val (hb σ))
    have ha' : IsIntegral R a :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K Ω) (algebraMap K Ω).injective).mp
        (ha ▸ b.property)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha'
    refine ⟨r, Subtype.ext ?_⟩
    exact (IsScalarTower.algebraMap_apply R K Ω r).trans
      ((congrArg (algebraMap K Ω) hr).trans ha)
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := R) (G := Gal(Ω/K)) Q P hQP
  refine ⟨τ, fun x => ?_⟩
  have hw : ∀ b : B, (v.comap (τ.symm : Ω →+* Ω)) b ≤ 1 ∧
      (b ∈ P ↔ (v.comap (τ.symm : Ω →+* Ω)) b < 1) := by
    intro b
    have hb : ((τ⁻¹ • b : B) : Ω) = τ.symm b := rfl
    refine ⟨?_, ?_⟩
    · show v (τ.symm b) ≤ 1
      rw [← hb]
      exact (hv _).1
    · show b ∈ P ↔ v (τ.symm b) < 1
      rw [hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hb]
      exact (hv _).2
  have hv'P : ∀ b : B, v' b ≤ 1 ∧ (b ∈ P ↔ v' b < 1) := fun b => ⟨hiB b, hP b⟩
  have hrP : algebraMap R B r ∈ P := (hP _).2 ((hv' r).2.2 hrQ)
  exact (valuation_isEquiv_of_integral_center (K := K) (v.comap (τ.symm : Ω →+* Ω)) v' P hw hv'P
    hr hrP).le_one_iff_le_one

end Generic

section Localization

/-- **Comparing two presentations of a local ring.** If a local ring `S` is the localization of
`A` at `p` and of `A'` at `p'`, compatibly with maps to a field `L`, every `a ∈ A` is `a' / s'`
in `L` for some `a', s' ∈ A'` with `s' ∉ p'`, and `a ∈ p` exactly when `a' ∈ p'`. -/
theorem exists_mul_eq_and_mem_iff_of_isLocalization {A A' S L : Type*} [CommRing A]
    [CommRing A'] [CommRing S] [Field L] [Algebra A S] [Algebra A' S] [Algebra S L]
    [Algebra A L] [Algebra A' L] [IsScalarTower A S L] [IsScalarTower A' S L]
    (p : Ideal A) [p.IsPrime] (p' : Ideal A') [p'.IsPrime] [IsLocalization.AtPrime S p]
    [IsLocalization.AtPrime S p'] (a : A) :
    ∃ a' s' : A', s' ∉ p' ∧ algebraMap A L a * algebraMap A' L s' = algebraMap A' L a' ∧
      (a ∈ p ↔ a' ∈ p') := by
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p
  obtain ⟨⟨a', s'⟩, hs⟩ := IsLocalization.surj p'.primeCompl (algebraMap A S a)
  refine ⟨a', s', s'.2, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply A S L, IsScalarTower.algebraMap_apply A' S L,
      IsScalarTower.algebraMap_apply A' S L, ← map_mul, hs]
  · have hu : IsUnit (algebraMap A' S s') := IsLocalization.map_units S s'
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff S p a,
      ← IsLocalization.AtPrime.to_map_mem_maximal_iff S p' a', ← hs]
    exact (Ideal.mul_unit_mem_iff_mem _ hu).symm

end Localization

section Datum

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois.SepClosed (closureValuation closureValuation_algEquiv_apply)

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
  {W' : C.Opens} [Nonempty W']
  {Q' : Ideal (integralClosure Γ(C, W') (SeparableClosure C.functionField))}

theorem PlaceCompletionDatum.valuation_apply (D : PlaceCompletionDatum C W Q)
    (x : SeparableClosure C.functionField) :
    D.sepValuation x =
      closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) (D.ι x) :=
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- The valuation of a completion datum at `Q` is invariant under the stabilizer of `Q`. -/
theorem PlaceCompletionDatum.valuation_apply_of_mem_stabilizer (D : PlaceCompletionDatum C W Q)
    {g : Gal(SeparableClosure C.functionField/C.functionField)}
    (hg : g ∈ MulAction.stabilizer Gal(SeparableClosure C.functionField/C.functionField) Q)
    (x : SeparableClosure C.functionField) : D.sepValuation (g x) = D.sepValuation x := by
  let g' : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) :=
    AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun a =>
      (IntermediateField.mem_fixedField_iff _ _).mp a.2 g hg
  have h1 : D.ι (g' x) = D.φ.symm g' (D.ι x) := by
    have h := D.ι_φ (D.φ.symm g') x
    rwa [ContinuousMulEquiv.apply_symm_apply] at h
  rw [valuation_apply, valuation_apply]
  change closureValuation _ _ (D.ι (g' x)) = _
  rw [h1]
  exact closureValuation_algEquiv_apply _ _ _ _

set_option synthInstance.maxHeartbeats 400000 in
/-- The stabilizer of `Q` consists of the automorphisms preserving the valuation ring of a
completion datum at `Q`. -/
theorem PlaceCompletionDatum.mem_stabilizer_iff (D : PlaceCompletionDatum C W Q)
    (g : Gal(SeparableClosure C.functionField/C.functionField)) :
    g ∈ MulAction.stabilizer Gal(SeparableClosure C.functionField/C.functionField) Q ↔
      ∀ x, D.sepValuation (g x) ≤ 1 ↔ D.sepValuation x ≤ 1 :=
  ⟨fun hg x => by rw [D.valuation_apply_of_mem_stabilizer hg],
    fun hg => mem_stabilizer_of_valuation_le_one_iff D.sepValuation Q
      (fun b => by rw [D.valuation_apply]; exact D.integral b) g hg⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- If `τ` carries the valuation ring of a datum at `Q` onto that of a datum at `Q'`, it carries
the decomposition field of `Q` onto that of `Q'`. -/
theorem placeDecompositionField_iff_of_valuation (D : PlaceCompletionDatum C W Q)
    (D' : PlaceCompletionDatum C W' Q') (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (h : ∀ x, D.sepValuation (τ.symm x) ≤ 1 ↔ D'.sepValuation x ≤ 1)
    (x : SeparableClosure C.functionField) :
    τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q := by
  have h' : ∀ y, D'.sepValuation (τ y) ≤ 1 ↔ D.sepValuation y ≤ 1 := fun y => by
    rw [← h, AlgEquiv.symm_apply_apply]
  unfold placeDecompositionField
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx g hg
    have hg' : τ * g * τ⁻¹ ∈
        MulAction.stabilizer Gal(SeparableClosure C.functionField/C.functionField) Q' := by
      rw [D'.mem_stabilizer_iff]
      intro y
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, h',
        (D.mem_stabilizer_iff g).mp hg, h]
    have h2 := hx _ hg'
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply] at h2
    exact τ.injective h2
  · intro hx g hg
    have hg' : τ⁻¹ * g * τ ∈
        MulAction.stabilizer Gal(SeparableClosure C.functionField/C.functionField) Q := by
      rw [D.mem_stabilizer_iff]
      intro y
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, h,
        (D'.mem_stabilizer_iff g).mp hg, h']
    have h2 := hx _ hg'
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h2
    exact h2

/-- If `τ` carries the valuation ring of a datum `D` at `Q` onto that of a datum `D'` at `Q'`,
the valuation `v ∘ D.ι ∘ τ⁻¹` satisfies the integrality clause of a completion datum at `Q'`. -/
theorem integral_of_valuation_le_one_iff (D : PlaceCompletionDatum C W Q)
    (D' : PlaceCompletionDatum C W' Q') (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (h : ∀ x, D.sepValuation (τ.symm x) ≤ 1 ↔ D'.sepValuation x ≤ 1)
    (b : integralClosure Γ(C, W') (SeparableClosure C.functionField)) :
    closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
        (D.ι (τ.symm b)) ≤ 1 ∧
      (b ∈ Q' ↔ closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
        (D.ι (τ.symm b)) < 1) := by
  have hlt := valuation_lt_one_iff_of_le_one_iff
    (v₁ := D.sepValuation.comap (τ.symm : SeparableClosure C.functionField →+*
      SeparableClosure C.functionField)) (v₂ := D'.sepValuation) h
  have hD' : D'.sepValuation b ≤ 1 ∧ (b ∈ Q' ↔ D'.sepValuation b < 1) := by
    rw [D'.valuation_apply]
    exact D'.integral b
  refine ⟨(h b).2 hD'.1, ?_⟩
  rw [hD'.2]
  exact (hlt b).symm

end Datum

section Point

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {z : C}

set_option synthInstance.maxHeartbeats 400000 in
/-- **Chart comparison.** For completion choices `c` and `c'` at `z`, the valuation of `c'` is
at most one on the sections over the chart of `c`, and less than one exactly on the prime of `z`
there: both charts present the local ring of `C` at `z`. -/
theorem PointCompletionChoice.valuation_algebraMap (c c' : PointCompletionChoice C z)
    (a : Γ(C, c.W)) :
    c'.datum.sepValuation (algebraMap Γ(C, c.W) (SeparableClosure C.functionField) a) ≤ 1 ∧
      (c'.datum.sepValuation (algebraMap Γ(C, c.W) (SeparableClosure C.functionField) a) < 1 ↔
        algebraMap Γ(C, c.W) (integralClosure Γ(C, c.W) (SeparableClosure C.functionField)) a ∈
          c.Q) := by
  let : Algebra Γ(C, c.W) (C.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨z, c.mem⟩ : c.W)
  let : Algebra Γ(C, c'.W) (C.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨z, c'.mem⟩ : c'.W)
  have : IsScalarTower Γ(C, c.W) (C.presheaf.stalk z) C.functionField :=
    functionField_isScalarTower C c.W ⟨z, c.mem⟩
  have : IsScalarTower Γ(C, c'.W) (C.presheaf.stalk z) C.functionField :=
    functionField_isScalarTower C c'.W ⟨z, c'.mem⟩
  have : IsLocalization.AtPrime (C.presheaf.stalk z)
      (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal :=
    c.isAffineOpen.isLocalization_stalk ⟨z, c.mem⟩
  have : IsLocalization.AtPrime (C.presheaf.stalk z)
      (c'.isAffineOpen.primeIdealOf ⟨z, c'.mem⟩).asIdeal :=
    c'.isAffineOpen.isLocalization_stalk ⟨z, c'.mem⟩
  obtain ⟨a', s', hs', heq, hiff⟩ := exists_mul_eq_and_mem_iff_of_isLocalization
    (S := C.presheaf.stalk z) (L := C.functionField)
    (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal
    (c'.isAffineOpen.primeIdealOf ⟨z, c'.mem⟩).asIdeal a
  have hD' (t : Γ(C, c'.W)) :
      c'.datum.sepValuation (algebraMap Γ(C, c'.W) (SeparableClosure C.functionField) t) ≤ 1 ∧
        (c'.datum.sepValuation (algebraMap Γ(C, c'.W) (SeparableClosure C.functionField) t) < 1 ↔
          t ∈ (c'.isAffineOpen.primeIdealOf ⟨z, c'.mem⟩).asIdeal) := by
    have h := c'.datum.integral (algebraMap Γ(C, c'.W)
      (integralClosure Γ(C, c'.W) (SeparableClosure C.functionField)) t)
    rw [Subalgebra.coe_algebraMap] at h
    rw [← c'.comap_eq, Ideal.mem_comap, c'.datum.valuation_apply]
    exact ⟨h.1, h.2.symm⟩
  have hmem : algebraMap Γ(C, c.W) (integralClosure Γ(C, c.W)
      (SeparableClosure C.functionField)) a ∈ c.Q ↔
        a ∈ (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal := by
    rw [← c.comap_eq, Ideal.mem_comap]
  have heq' : c'.datum.sepValuation (algebraMap Γ(C, c.W) (SeparableClosure C.functionField) a) *
      c'.datum.sepValuation (algebraMap Γ(C, c'.W) (SeparableClosure C.functionField) s') =
        c'.datum.sepValuation (algebraMap Γ(C, c'.W) (SeparableClosure C.functionField) a') := by
    rw [← map_mul, IsScalarTower.algebraMap_apply Γ(C, c.W) C.functionField,
      IsScalarTower.algebraMap_apply Γ(C, c'.W) C.functionField
        (SeparableClosure C.functionField),
      IsScalarTower.algebraMap_apply Γ(C, c'.W) C.functionField
        (SeparableClosure C.functionField), ← map_mul, heq]
  have hs1 : c'.datum.sepValuation
      (algebraMap Γ(C, c'.W) (SeparableClosure C.functionField) s') = 1 :=
    le_antisymm (hD' s').1 (not_lt.mp fun h => hs' ((hD' s').2.1 h))
  rw [hs1, mul_one] at heq'
  rw [heq', hmem, hiff]
  exact hD' a'

set_option synthInstance.maxHeartbeats 400000 in
/-- **Conjugating two completion choices.** If the sections over the chart of `c` form a
Dedekind domain in which the prime of `z` is nonzero, some `τ ∈ Gal(K(C)^sep/K(C))` carries the
valuation ring of `c` onto that of `c'`. -/
theorem PointCompletionChoice.exists_conj (c c' : PointCompletionChoice C z)
    [IsDedekindDomain Γ(C, c.W)] (hp : (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal ≠ ⊥) :
    ∃ τ : Gal(SeparableClosure C.functionField/C.functionField),
      ∀ x, c.datum.sepValuation (τ.symm x) ≤ 1 ↔ c'.datum.sepValuation x ≤ 1 := by
  have := functionField_isFractionRing_of_isAffineOpen C c.W c.isAffineOpen
  have := c.isMaximal
  obtain ⟨r, hrp, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hrQ : algebraMap Γ(C, c.W) (integralClosure Γ(C, c.W)
      (SeparableClosure C.functionField)) r ∈ c.Q := by
    rw [← Ideal.mem_comap, c.comap_eq]
    exact hrp
  exact exists_algEquiv_valuation_le_one_iff c.datum.sepValuation c'.datum.sepValuation c.Q
    (fun b => by rw [c.datum.valuation_apply]; exact c.datum.integral b)
    (c.valuation_algebraMap c') hr hrQ

set_option synthInstance.maxHeartbeats 400000 in
/-- **Moving a completion choice to the place of another.** Under the hypotheses of
`PointCompletionChoice.exists_conj`, if the local monodromies at the places of `c` and `c'` are
the restrictions of the generic monodromy, there is a completion datum at the place of `c'`
with the Swan conductor computed by `c`. -/
theorem PointCompletionChoice.exists_datum_completionSwan_eq (c c' : PointCompletionChoice C z)
    [IsDedekindDomain Γ(C, c.W)] (hp : (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal ≠ ⊥)
    (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime] (F : ProEtale.LisseSheaf ℓ U)
    (hQ : Nonempty (FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ c.W F c.Q)
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F))))
    (hQ' : Nonempty (FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ c'.W F c'.Q)
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F)))) :
    ∃ D : PlaceCompletionDatum C c'.W c'.Q,
      completionSwan U ℓ F D = completionSwan U ℓ F c.datum := by
  obtain ⟨τ, hτ⟩ := c.exists_conj c' hp
  exact ⟨c.datum.transport τ (placeDecompositionField_iff_of_valuation c.datum c'.datum τ hτ)
    (integral_of_valuation_le_one_iff c.datum c'.datum τ hτ),
    completionSwan_transport U ℓ F c.datum τ _ _ hQ hQ'⟩

end Point

end Langlands.Henniart.Laumon
