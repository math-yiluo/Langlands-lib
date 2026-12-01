import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.CurveConstantField
import Langlands.Correspondence.Laumon.CurveConstantCohomology
import Langlands.Correspondence.Laumon.CurveConstantEulerCharacteristicProof
import WeilConjectures.ZetaFunction.CohomologicalFamily
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch

/-!
# The compactly supported Euler characteristic of a curve and its constant field

Let `k` be a finite field, `ℓ` a prime different from the characteristic of `k` (every
cohomological result of this file assumes `[Fact (ringChar k ≠ ℓ)]`; the tower lemmas also
assume `ringChar κ ≠ ℓ`, which holds since `κ` has the characteristic of `k`; the algebraic
lemma `coe_expand` holds over any commutative ring), and `X` a scheme over
`k` that is proper and smooth of relative dimension `e` over a finite separable extension `κ`
of `k`, through `q : X ⟶ Spec κ`. The Euler
characteristic of the cohomology of `X_k̄` with constant coefficients `ℚ̄_ℓ` is `[κ : k]` times
that of `X ⊗_κ κ̄` (`compactEulerCharacteristic_unit_comp_specMap`). The proof compares
degrees of the determinant factors of the zeta functions: `Z(X/k, T) = Z(X/κ, T^{[κ:k]})`
(`Langlands.AlgebraicGeometry.zetaSeries_comp_specMap`), and the Grothendieck–Lefschetz trace
formula writes each zeta function as an alternating product of the polynomials
`det(1 - T F | H^i)`, of degree `dim H^i`.

For a smooth proper integral curve `X` over `k`, applied with the constant field
`κ = Γ(X, 𝒪_X)` over which `X` is geometrically connected, this gives
`χ_c(X_k̄, ℚ̄_ℓ) = 2 χ(X, 𝒪_X)` with `χ(X, 𝒪_X) = dim_k H^0(X, 𝒪_X) - dim_k H^1(X, 𝒪_X)`
(`compactEulerCharacteristic_unit_eq_two_mul_eulerChar`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section FrobeniusProduct

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  [QuasiSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The polynomial `det(1 - T F | H^i(X_k̄, ℚ̄_ℓ))` is nonzero: its constant coefficient is `1`. -/
theorem frobeniusCharpolyRev_ne_zero (i : ℤ) : Scheme.frobeniusCharpolyRev k ℓ X i ≠ 0 := by
  intro h
  have h1 := Scheme.coeff_zero_frobeniusCharpolyRev k ℓ X i
  rw [h, Polynomial.coeff_zero] at h1
  exact zero_ne_one h1

/-- The degree of a product of the polynomials `det(1 - T F | H^i)` is the sum of the
dimensions of the `H^i`. -/
theorem natDegree_prod_frobeniusCharpolyRev (s : Finset ℕ) :
    (∏ i ∈ s, Scheme.frobeniusCharpolyRev k ℓ X i).natDegree =
      ∑ i ∈ s, Module.finrank (PadicAlgCl ℓ)
        ((WeilSheaf.adicConstant k ℓ X).cohomology i).carrier := by
  rw [Polynomial.natDegree_prod s (fun i : ℕ ↦ Scheme.frobeniusCharpolyRev k ℓ X i)
    fun i _ ↦ frobeniusCharpolyRev_ne_zero k ℓ X i]
  exact Finset.sum_congr rfl fun i _ ↦ Scheme.natDegree_frobeniusCharpolyRev k ℓ X i

/-- The products of the even and of the odd determinant factors are nonzero. -/
theorem prod_frobeniusCharpolyRev_ne_zero (s : Finset ℕ) :
    ∏ i ∈ s, Scheme.frobeniusCharpolyRev k ℓ X i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ frobeniusCharpolyRev_ne_zero k ℓ X i

/-- The alternating sum `Σ_{i ≤ 2e} (-1)^i dim H^i(X_k̄, ℚ̄_ℓ)` is the degree of the even
product `∏_{i even} det(1 - T F | H^i)` minus that of the odd product. -/
theorem sum_negOnePow_finrank_cohomology_adicConstant (e : ℕ) :
    ∑ i ∈ Finset.range (2 * e + 1), ((i : ℤ).negOnePow : ℤ) *
        (Module.finrank (PadicAlgCl ℓ) ((WeilSheaf.adicConstant k ℓ X).cohomology i).carrier : ℤ) =
      ((Scheme.evenFrobeniusProduct k ℓ X e).natDegree : ℤ) -
        (Scheme.oddFrobeniusProduct k ℓ X e).natDegree := by
  unfold Scheme.evenFrobeniusProduct Scheme.oddFrobeniusProduct
  rw [natDegree_prod_frobeniusCharpolyRev, natDegree_prod_frobeniusCharpolyRev,
    ← Finset.sum_filter_add_sum_filter_not _ Even,
    Finset.filter_congr (p := fun i : ℕ ↦ ¬Even i) (q := Odd) fun i _ ↦ Nat.not_even_iff_odd]
  push_cast
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Int.negOnePow_even _ ((Int.even_coe_nat i).mpr (Finset.mem_filter.mp hi).2),
      Units.val_one, one_mul]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Int.negOnePow_odd _ ((Int.odd_coe_nat i).mpr (Finset.mem_filter.mp hi).2),
      Units.val_neg, Units.val_one, neg_one_mul]

end FrobeniusProduct

section Tower

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [Finite k] [Finite κ]
  [FiniteDimensional k κ] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar κ ≠ ℓ)]

/-- For a commutative ring `R` and `d > 0`, the power series of the polynomial `p(T^d)` is the
expansion `T ↦ T^d` of the power series of `p`. -/
theorem coe_expand {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) (p : Polynomial R) :
    ((Polynomial.expand R d p : Polynomial R) : PowerSeries R) =
      PowerSeries.expand d hd.ne' (p : PowerSeries R) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand hd, PowerSeries.coeff_expand,
    Polynomial.coeff_coe]

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.Over (Spec (.of κ))] (e : ℕ)
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension e (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of κ))] [SmoothOfRelativeDimension e (X ↘ Spec (.of κ))]

/-- **Constant `ℓ`-adic cohomology in a tower.** Let `X` be proper and smooth of relative
dimension `e` over `k` and over a finite extension `κ` of `k`, compatibly. Then
`Σ_i (-1)^i dim H^i(X_k̄, ℚ̄_ℓ) = [κ : k] Σ_i (-1)^i dim H^i(X ⊗_κ κ̄, ℚ̄_ℓ)`. -/
theorem sum_negOnePow_finrank_cohomology_adicConstant_comp_specMap
    (h : (X ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = X ↘ Spec (.of k)) :
    ∑ i ∈ Finset.range (2 * e + 1), ((i : ℤ).negOnePow : ℤ) *
        (Module.finrank (PadicAlgCl ℓ) ((WeilSheaf.adicConstant k ℓ X).cohomology i).carrier : ℤ) =
      Module.finrank k κ * ∑ i ∈ Finset.range (2 * e + 1), ((i : ℤ).negOnePow : ℤ) *
        (Module.finrank (PadicAlgCl ℓ) ((WeilSheaf.adicConstant κ ℓ X).cohomology i).carrier :
          ℤ) := by
  have hd : 0 < Module.finrank k κ := Module.finrank_pos
  rw [sum_negOnePow_finrank_cohomology_adicConstant, sum_negOnePow_finrank_cohomology_adicConstant]
  set Ek := Scheme.evenFrobeniusProduct k ℓ X e
  set Ok := Scheme.oddFrobeniusProduct k ℓ X e
  set Eκ := Scheme.evenFrobeniusProduct κ ℓ X e
  set Oκ := Scheme.oddFrobeniusProduct κ ℓ X e
  have hZ : (X ↘ Spec (.of k)).zetaSeries =
      PowerSeries.expand (Module.finrank k κ) hd.ne' (X ↘ Spec (.of κ)).zetaSeries := by
    rw [← Langlands.AlgebraicGeometry.zetaSeries_comp_specMap (k := k) (X ↘ Spec (.of κ)), h]
  have hk := Scheme.map_zetaSeries_mul_evenFrobeniusProduct k ℓ X e
  have hκ := Scheme.map_zetaSeries_mul_evenFrobeniusProduct κ ℓ X e
  have hpoly : Ok * Polynomial.expand _ (Module.finrank k κ) Eκ =
      Ek * Polynomial.expand _ (Module.finrank k κ) Oκ := by
    rw [← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_mul, coe_expand hd,
      coe_expand hd, ← hk, ← hκ, hZ, PowerSeries.map_expand, map_mul]
    ring
  have hdeg := congrArg Polynomial.natDegree hpoly
  have hEk : Ek ≠ 0 := prod_frobeniusCharpolyRev_ne_zero k ℓ X _
  have hOk : Ok ≠ 0 := prod_frobeniusCharpolyRev_ne_zero k ℓ X _
  have hEκ : Eκ ≠ 0 := prod_frobeniusCharpolyRev_ne_zero κ ℓ X _
  have hOκ : Oκ ≠ 0 := prod_frobeniusCharpolyRev_ne_zero κ ℓ X _
  rw [Polynomial.natDegree_mul hOk ((Polynomial.expand_ne_zero hd).mpr hEκ),
    Polynomial.natDegree_mul hEk ((Polynomial.expand_ne_zero hd).mpr hOκ),
    Polynomial.natDegree_expand, Polynomial.natDegree_expand] at hdeg
  have hdeg' : (Ok.natDegree : ℤ) + Eκ.natDegree * Module.finrank k κ =
      Ek.natDegree + Oκ.natDegree * Module.finrank k κ := by exact_mod_cast hdeg
  linear_combination -hdeg'

end Tower

section Unit

/-- `Over.mk q` is proper when `q` is. -/
local instance isProper_overMk {S Z : Scheme.{u}} (q : Z ⟶ S) [IsProper q] :
    IsProper (Over.mk q).hom :=
  ‹IsProper q›

/-- `Over.mk q` is smooth of relative dimension `e` when `q` is. -/
local instance smoothOfRelativeDimension_overMk {S Z : Scheme.{u}} (q : Z ⟶ S) (e : ℕ)
    [SmoothOfRelativeDimension e q] : SmoothOfRelativeDimension e (Over.mk q).hom :=
  ‹SmoothOfRelativeDimension e q›

set_option synthInstance.maxHeartbeats 400000 in
/-- For `X` proper and smooth of relative dimension `e` over the finite field `k`, the
compact-support Euler characteristic of the unit is the alternating sum
`Σ_{i ≤ 2e} (-1)^i dim H^i(X_k̄, ℚ̄_ℓ)` of the constant `ℓ`-adic cohomology. -/
theorem compactEulerCharacteristic_unit_eq_sum (k : Type u) [Field k] [Fintype k] (ℓ : ℕ)
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [IsProper X.hom] (e : ℕ)
    [SmoothOfRelativeDimension e X.hom] :
    compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
      letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
        inferInstanceAs (LocallyOfFiniteType X.hom)
      letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
      letI : QuasiSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated X.hom)
      ∑ i ∈ Finset.range (2 * e + 1), ((i : ℤ).negOnePow : ℤ) *
        (Module.finrank (PadicAlgCl ℓ) ((WeilSheaf.adicConstant k ℓ X.left).cohomology i).carrier :
          ℤ) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  have : QuasiSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated X.hom)
  have : SmoothOfRelativeDimension e (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension e X.hom)
  unfold compactEulerCharacteristic
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (2 * e + 1)).map Nat.castEmbedding) _ ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.castEmbedding_apply, compactCohomologyDimension_unit_of_isProper]
  · intro i hi
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Nat.castEmbedding_apply]
    by_contra hne
    apply hi
    have hi' : i < 0 ∨ 2 * (e : ℤ) < i := by
      by_contra h'
      push Not at h'
      exact hne ⟨i.toNat, by omega, by omega⟩
    have := WeilSheaf.subsingleton_cohomology_adicConstant k ℓ X.left e (i := i) (by omega)
    dsimp only
    rw [compactCohomologyDimension_unit_of_isProper, Module.finrank_zero_of_subsingleton]
    simp

set_option synthInstance.maxHeartbeats 400000 in
/-- **Compact-support Euler characteristic of the unit in a tower.** Let `X` be proper and
smooth of relative dimension `e` over a finite field `k`, through a proper morphism
`q : X ⟶ Spec κ`, smooth of relative dimension `e`, to a finite extension `κ` of `k`. Then
`χ_c(X_k̄, ℚ̄_ℓ) = [κ : k] χ_c(X ⊗_κ κ̄, ℚ̄_ℓ)`. -/
theorem compactEulerCharacteristic_unit_comp_specMap {k κ : Type u} [Field k] [Fintype k]
    [Field κ] [Fintype κ] [Algebra k κ] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar κ ≠ ℓ)] (X : Over (Spec (.of k))) (e : ℕ) [IsProper X.hom]
    [SmoothOfRelativeDimension e X.hom] (q : X.left ⟶ Spec (.of κ)) [IsProper q]
    [SmoothOfRelativeDimension e q]
    (hq : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = X.hom) :
    compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
      Module.finrank k κ *
        compactEulerCharacteristic κ ℓ (Over.mk q)
          (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) := by
  rw [compactEulerCharacteristic_unit_eq_sum k ℓ X e]
  refine Eq.trans ?_ (congrArg ((Module.finrank k κ : ℤ) * ·)
    (compactEulerCharacteristic_unit_eq_sum κ ℓ (Over.mk q) e).symm)
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : X.left.Over (Spec (.of κ)) := ⟨q⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : SmoothOfRelativeDimension e (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension e X.hom)
  have : IsProper (X.left ↘ Spec (.of κ)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension e (X.left ↘ Spec (.of κ)) :=
    inferInstanceAs (SmoothOfRelativeDimension e q)
  exact sum_negOnePow_finrank_cohomology_adicConstant_comp_specMap (k := k) (κ := κ) (X := X.left)
    ℓ e hq

set_option synthInstance.maxHeartbeats 400000 in
/-- **The compact-support Euler characteristic of a smooth proper curve.** Let `X` be an
integral curve, proper and smooth of relative dimension `1` over the finite field `k`. Then
`χ_c(X_k̄, ℚ̄_ℓ) = 2 χ(X, 𝒪_X)`, where `χ(X, 𝒪_X) = dim_k H^0(X, 𝒪_X) - dim_k H^1(X, 𝒪_X)`.
`X` need not be geometrically connected: with `κ = Γ(X, 𝒪_X)`, both sides are `[κ : k]` times
the corresponding invariants over `κ`, over which `X` is geometrically connected of genus `g`
with `χ_c = 2 - 2g` and `χ(𝒪_X) = 1 - g`. -/
theorem compactEulerCharacteristic_unit_eq_two_mul_eulerChar (k : Type u) [Field k] [Fintype k]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [IsIntegral X.left]
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] :
    compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
      letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      2 * Scheme.Modules.eulerChar (X := X.left) k (SheafOfModules.unit X.left.ringCatSheaf) := by
  obtain ⟨κ, _, _, q, _, _, hq, _, _, _, hbij⟩ :=
    Langlands.AlgebraicGeometry.exists_constantField k X.left X.hom 1
  have : Finite κ := Module.finite_of_finite k
  let : Fintype κ := Fintype.ofFinite κ
  have : Fact (ringChar κ ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k κ]; exact Fact.out⟩
  rw [compactEulerCharacteristic_unit_comp_specMap (k := k) (κ := κ) ℓ X 1 q hq]
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : X.left.Over (Spec (.of κ)) := ⟨q⟩
  have : IsProper (X.left ↘ Spec (.of κ)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of κ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : GeometricallyConnected (Over.mk q).hom := inferInstanceAs (GeometricallyConnected q)
  have : Scheme.GlobalSectionsBijective κ X.left := ⟨hbij⟩
  let O : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf
  have h1 : Scheme.Modules.eulerChar (X := X.left) k O =
      Module.finrank k κ * Scheme.Modules.eulerChar (X := X.left) κ O :=
    Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul hq O
  have h2 : Scheme.Modules.eulerChar (X := X.left) κ O = 1 - (Scheme.arithmeticGenus κ X.left : ℤ) :=
    Scheme.eulerChar_unit_eq
  have h3 : (Over.mk q).hom.genus = Scheme.arithmeticGenus κ X.left :=
    Scheme.genus_eq_arithmeticGenus (k := κ) (X := X.left)
  have h4 : compactEulerCharacteristic κ ℓ (Over.mk q)
      (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) = 2 - 2 * ((Over.mk q).hom.genus : ℤ) :=
    ((curveConstantEulerCharacteristic κ (Over.mk q)).2 ℓ).2
  change _ = 2 * Scheme.Modules.eulerChar (X := X.left) k O
  rw [h4, h3, h1, h2]
  ring

end Unit

end Langlands.Henniart.Laumon
