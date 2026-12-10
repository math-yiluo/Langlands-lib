import Langlands.Algebra.HarishChandra.RankOneChartValue
import Mathlib.Algebra.CharP.Algebra

/-!
# Polynomial reconstruction from a formal Cartan chart
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart.Data

open RootExponentialChart GenericRootArc RootArcLocalization
open IsLocalization
open scoped Matrix

noncomputable section

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [Fintype ι] [DecidableEq ι] (C : Data k L ι)

local notation "U" => MvPolynomial ι k
local notation "Δ" => denominator C.matrix C.roots

/-- An opposite-root chart omits all factors associated to its chosen root
factor and evaluates a polynomial invariant under the corresponding reflection. -/
def HasReflectionCharts (q : U) : Prop :=
  ∀ i ∈ C.roots, ∃ (j : ι) (R : RootPair C i j),
    (∀ l ∈ R.active,
      ¬ Associated (rootFactor C.matrix C.roots i) (rootFactor C.matrix C.roots l)) ∧
    ∀ v : ι → k,
      q.eval (RankOneSlice.reflection (RingHom.id k) (C.weight i) (C.basis.repr R.coroot) v) =
        q.eval v

variable {V S : Type*} [AddCommGroup V] [Module k V]
  [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra ℚ S]
  [Away (denominator C.matrix C.roots C.roots) S]

private theorem coeff_mem_range_sliceValue
    (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [Algebra U K] [IsFractionRing U K]
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    {q : U} (hpairs : C.HasReflectionCharts q)
    {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix (algebraMap U S)) C.exponent C.roots
      (base C.roots (algebraMap U S)) (arc C.roots (algebraMap U S)) z) :
    ∀ n : ℕ, PowerSeries.coeff n (sliceValue C.roots (algebraMap U S) q C.roots z) ∈
      Set.range (algebraMap U S) := by
  let f := algebraMap U S
  let _ : Algebra k K := Algebra.compHom K (MvPolynomial.C : k →+* U)
  have hprime (i : ι) (hi : i ∈ C.roots) := C.prime_rootFactor hi
  have hden := isUnit_denominator (K := K) C.matrix C.roots C.roots hprime
  let g : S →+* K := Away.lift (Δ C.roots) hden
  have hg : g.comp f = algebraMap U K := RingHom.ext fun p => Away.lift_eq _ hden p
  have hzK := map_solves C.matrix C.exponent C.roots f g C.roots hz
  rw [hg] at hzK
  let F := sliceValue C.roots f q C.roots z
  apply coeff_mem_range_of_partial_arcs (K := K) C.matrix C.roots hprime F
  intro i hi
  obtain ⟨j, R, havoid, href⟩ := hpairs i hi
  have hsub (l : ι) (hl : l ∈ R.active) := ((R.mem_active l).mp hl).1
  have hsubset : R.active.toFinset ⊆ C.roots.toFinset := fun l hl =>
    List.mem_toFinset.mpr (hsub l (List.mem_toFinset.mp hl))
  let A := Localization.Away (Δ R.active)
  let fA := algebraMap U A
  let _ : Algebra k A := Algebra.compHom A (MvPolynomial.C : k →+* U)
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  have hdenA := isUnit_denominator (K := K) C.matrix C.roots R.active
    (fun l hl => hprime l (hsub l hl))
  let gA : A →ₐ[k] K :=
    { toRingHom := Away.lift (Δ R.active) hdenA
      commutes' := fun c => Away.lift_eq _ hdenA (MvPolynomial.C c) }
  have hgA : gA.toRingHom.comp fA = algebraMap U K :=
    RingHom.ext fun p => Away.lift_eq _ hdenA p
  have hunit : IsUnit ((gA.toRingHom.comp fA) (rootFactor C.matrix C.roots i)) := by
    rw [hgA, isUnit_iff_ne_zero]
    exact fun he => (hprime i hi).ne_zero ((IsFractionRing.injective U K)
      (he.trans (map_zero (algebraMap U K)).symm))
  obtain ⟨zA, hzA, _⟩ := C.existsUnique_chart fA R.active R.active_nodup hsub
    (Away.algebraMap_isUnit (S := A) (Δ R.active))
  have hFull : Solves (matrices C.matrix (gA.toRingHom.comp fA)) C.exponent C.roots
      (base C.roots (gA.toRingHom.comp fA)) (arc C.roots (gA.toRingHom.comp fA))
      (PowerSeries.map g ∘ z) := by
    rw [hgA]
    exact hzK
  have he := R.map_partialValue τ hτ hsep fA rfl gA hunit q href hzA hFull
  rw [hgA, ← hg, ← map_sliceValue] at he
  exact ⟨R.active, hsubset, havoid, R.partialValue q fA zA, he⟩

/-- Opposite-root charts remove every root denominator from the evaluation of
a reflection-invariant Cartan polynomial. The two scalings then recover a
homogeneous polynomial on all the Lie algebra coordinates. -/
theorem exists_homogeneousPolynomial
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (q : U) {d : ℕ} (hq : q.IsHomogeneous d) (hpairs : C.HasReflectionCharts q)
    {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix (algebraMap U S)) C.exponent C.roots
      (base C.roots (algebraMap U S)) (arc C.roots (algebraMap U S)) z) :
    ∃ Q : U, Q.IsHomogeneous d ∧
      Q.eval₂ (PowerSeries.C.comp ((algebraMap U S).comp MvPolynomial.C))
        (arc C.roots (algebraMap U S)) =
      sliceValue C.roots (algebraMap U S) q C.roots z := by
  let f := algebraMap U S
  let F := sliceValue C.roots f q C.roots z
  have hprime (i : ι) (hi : i ∈ C.roots) := C.prime_rootFactor hi
  have hdne := denominator_ne_zero C.matrix C.roots C.roots hprime
  have hf : Function.Injective f :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hdne)
  have hunit (i : ι) (hi : i ∈ C.roots) : IsUnit (f (rootFactor C.matrix C.roots i)) := by
    have h := Away.algebraMap_isUnit (S := S) (Δ C.roots)
    rw [denominator, map_prod] at h
    exact IsUnit.prod_iff.mp h i (List.mem_toFinset.mpr hi)
  let u (i : ι) : Sˣ := if hi : i ∈ C.roots then (hunit i hi).unit else 1
  have hdiag (i : ι) (hi : i ∈ C.roots) (j : ι) :
      (matrices C.matrix f i *ᵥ base C.roots f) j = if j = i then (u i : S) else 0 := by
    rw [← map_rootColumn, C.rootColumn_generic i hi, Pi.single_apply]
    split_ifs with h
    · simp [u, hi]
    · exact map_zero f
  obtain ⟨sTotal, hsTotal⟩ := exists_scaleVariables_away (S := S) C.matrix C.roots
    C.roots (w := fun _ => 1) (a := 2) (by norm_num) (fun _ _ => pow_one _)
  obtain ⟨sTransverse, hsTransverse⟩ := exists_scaleVariables_away (S := S) C.matrix C.roots
    C.roots (w := transverseWeight C.roots) (a := 1) one_ne_zero
    (fun i hi => by simp [transverseWeight, hi])
  have : CharZero (FractionRing U) := IsFractionRing.charZero_of_isFractionRing U
  exact PolynomialArc.exists_polynomial_of_scaled_series f hf (transverseWeight C.roots)
    (fun i => by by_cases hi : i ∈ C.roots <;> simp [transverseWeight, hi]) d F
    sTotal sTransverse hsTotal hsTransverse
    (map_sliceValue_total C.matrix C.exponent C.roots f C.nodup u hdiag hz sTotal hsTotal hq)
    (map_sliceValue_transverse C.matrix C.exponent C.roots f C.nodup u hdiag hz
      sTransverse hsTransverse q)
    (C.coeff_mem_range_sliceValue (FractionRing U) τ hτ hsep hpairs hz)

end
end Langlands.Algebra.HarishChandra.LieRootChart.Data
