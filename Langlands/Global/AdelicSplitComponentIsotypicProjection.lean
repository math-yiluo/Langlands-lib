import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Global.AdelicWeakConstantTermComponentExtraction
import Langlands.Global.AdelicNestedExponentRestriction

/-! # Isotypic projection along a positive split component

Let `Q` be a standard parabolic subgroup of a compatible family, `𝔄_Q` its positive split
component, and `κ` a complex parameter of `Q`. Finitely many generalized exponents along `Q` are
separated by one point `a ∈ 𝔄_Q`, and a polynomial in the left translation by `a` is the
projection to the `κ`-isotypic part.

* `StandardParabolicFamily.exists_isotypicProjector`: for a finite set `s` of parameters not
  containing `κ` and a degree bound `n`, an element `D` of the group algebra of `𝔄_Q` fixes the
  functions with polynomial orbits of degree at most `n` for the exponent `κ` and kills those
  with an exponent in `s`.
* `StandardParabolicFamily.exists_isotypicComponent`: for an automorphic function `φ` along `Q`
  whose constant terms along the standard `S ⊆ Q` are finite sums of functions `f_{S,j}` with
  polynomial orbits for exponents `λ_{S,j}`, an element `D` of the group algebra of `𝔄_Q` such
  that the constant term of `D φ` along every `S ⊆ Q` is the sum of the `f_{S,j}` with
  `λ_{S,j}|_{𝔞_Q} = κ`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.HarmonicAnalysis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)

attribute [local instance] positiveSplitComponentCommGroup

/-- The shift operator of a point of `𝔄_Q` is the left translation by its image in `G(𝔸)`. -/
theorem shiftAlgHom_of_eq_leftFunctions_self (Q : Idx) (a : 𝓕.positiveSplitComponent Q) :
    𝓕.shiftAlgHom Q (MonoidAlgebra.of ℂ _ a) =
      GroupAction.leftFunctions (map F (𝓕.P Q) G (𝓕.p Q) a)⁻¹ := by
  apply LinearMap.ext
  intro φ
  funext g
  rw [shiftAlgHom_of, GroupAction.leftFunctions_apply, inv_inv]
  rfl

/-- **The isotypic projector.** For a parameter `κ` of `Q`, a finite set `s` of parameters of `Q`
not containing `κ` and a degree bound `n`, some element `D` of the group algebra of `𝔄_Q` fixes
every function with polynomial orbits of degree at most `n` for the exponent `κ` along `Q` and
kills every function with polynomial orbits of degree at most `n` for an exponent in `s`. -/
theorem exists_isotypicProjector (Q : Idx) (κ : ComplexCharacterParameter F (𝓕.P Q))
    (s : Finset (ComplexCharacterParameter F (𝓕.P Q))) (hκ : κ ∉ s) (n : ℕ) :
    ∃ D : MonoidAlgebra ℂ (𝓕.positiveSplitComponent Q),
      (∀ φ : Fun, 𝓕.HasPolynomialOrbit Q κ n φ → 𝓕.shiftAlgHom Q D φ = φ) ∧
      (∀ mu ∈ s, ∀ φ : Fun, 𝓕.HasPolynomialOrbit Q mu n φ → 𝓕.shiftAlgHom Q D φ = 0) := by
  classical
  obtain ⟨a, ha⟩ := 𝓕.exists_positiveSplitComponent_parameterPower_ne Q κ s hκ
  let z (mu : ComplexCharacterParameter F (𝓕.P Q)) : ℂ := parameterPower F (𝓕.P Q) mu a.val
  let T := 𝓕.shiftAlgHom Q (MonoidAlgebra.of ℂ _ a)
  have hkill (mu : ComplexCharacterParameter F (𝓕.P Q)) (φ : Fun)
      (hφ : 𝓕.HasPolynomialOrbit Q mu n φ) : aeval T ((X - C (z mu)) ^ (n + 1)) φ = 0 := by
    have h := 𝓕.isTranslationPolynomialSolution_pow_of_polynomialOrbit Q hφ a
    rw [isTranslationPolynomialSolution_iff_aeval] at h
    change aeval (𝓕.shiftAlgHom Q (MonoidAlgebra.of ℂ _ a)) _ φ = 0
    rw [𝓕.shiftAlgHom_of_eq_leftFunctions_self Q a]
    exact h
  let Lp : ℂ[X] := (X - C (z κ)) ^ (n + 1)
  let Rp : ℂ[X] := ∏ mu ∈ s, (X - C (z mu)) ^ (n + 1)
  have hcop : IsCoprime Lp Rp := by
    refine IsCoprime.prod_right fun mu hmu => ?_
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (ha mu hmu).symm).isUnit).pow
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨aeval (MonoidAlgebra.of ℂ _ a) (v * Rp), fun φ hφ => ?_, fun mu hmu φ hφ => ?_⟩
  · rw [← Polynomial.aeval_algHom_apply]
    change aeval T (v * Rp) φ = φ
    have hvR : v * Rp = 1 - u * Lp := by rw [← huv]; ring
    rw [hvR, map_sub, map_one, map_mul, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, hkill κ φ hφ, map_zero, sub_zero]
  · rw [← Polynomial.aeval_algHom_apply]
    change aeval T (v * Rp) φ = 0
    have hR : aeval T Rp φ = 0 := by
      change aeval T (∏ mu ∈ s, (X - C (z mu)) ^ (n + 1)) φ = 0
      rw [← Finset.prod_erase_mul _ _ hmu, map_mul, Module.End.mul_apply, hkill mu φ hφ,
        map_zero]
    rw [map_mul, Module.End.mul_apply, hR, map_zero]

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))

/-- **The isotypic component of an automorphic function along `Q`.** Let `φ` be automorphic on
`U_Q(𝔸) M_Q(F) \ G(𝔸)`, with constant terms `φ_S = ∑_j f_{S,j}` along the standard `S ⊆ Q`, where
`f_{S,j}` has polynomial orbits of degree at most `n` for the exponent `λ_{S,j}` along `S`. For
every parameter `κ` of `Q` some element `D` of the group algebra of `𝔄_Q` has
`(D φ)_S = ∑_{j : λ_{S,j}|_{𝔞_Q} = κ} f_{S,j}` for all `S ⊆ Q`; the restriction of an exponent
to `𝔞_Q` is `nestedExponentRestrict`. -/
theorem exists_isotypicComponent {Q : Idx} {φ : Fun}
    (hφ : 𝓕.IsAutomorphicOn hsmooth Kinf rho Q φ) (n : ℕ) (k : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (f : ∀ S : Idx, Fin (k S) → Fun)
    (hf : ∀ S, S ≤ Q → ∀ j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j))
    (hct : ∀ S, S ≤ Q → 𝓕.constantTerm S φ = ∑ j, f S j)
    (κ : ComplexCharacterParameter F (𝓕.P Q)) :
    ∃ D : MonoidAlgebra ℂ (𝓕.positiveSplitComponent Q),
      ∀ S (hS : S ≤ Q), 𝓕.constantTerm S (𝓕.shiftAlgHom Q D φ) =
        ∑ j, if 𝓕.nestedExponentRestrict hS (lam S j) = κ then f S j else 0 := by
  classical
  have : Finite Idx :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  let all : Finset (ComplexCharacterParameter F (𝓕.P Q)) :=
    Finset.univ.biUnion fun S : Idx =>
      if hS : S ≤ Q then Finset.univ.image fun j => 𝓕.nestedExponentRestrict hS (lam S j) else ∅
  obtain ⟨D, hfix, hkill⟩ :=
    𝓕.exists_isotypicProjector Q κ (all.erase κ) (Finset.notMem_erase _ _) n
  refine ⟨D, fun S hS => ?_⟩
  rw [𝓕.constantTerm_shiftAlgHom hS
    (𝓕.mem_radicalIntegrableSubmodule_of_automorphicOn hsmooth Kinf rho hS le_rfl hφ) D,
    hct S hS, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have horb := 𝓕.nestedPolynomialOrbitRestriction S Q hS (lam S j) n (f S j) (hf S hS j)
  split_ifs with h
  · exact hfix _ (h ▸ horb)
  · refine hkill _ (Finset.mem_erase.mpr ⟨h, ?_⟩) _ horb
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, ?_⟩
    simp only [hS, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

omit [Field F] [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] in
/-- **Re-indexing of a filtered finite family.** For a predicate `p` on `Fin k` there are
`k' ≤ k` and `e : Fin k' → Fin k` with values in `p` such that
`∑_{j < k'} g(e j) = ∑_{j < k, p j} g(j)` for every family `g`. -/
theorem exists_fin_reindex_filter {M : Type*} [AddCommMonoid M] {k : ℕ} (p : Fin k → Prop) :
    ∃ (k' : ℕ) (e : Fin k' → Fin k), k' ≤ k ∧ (∀ j, p (e j)) ∧
      ∀ g : Fin k → M, ∑ j, g (e j) = ∑ j, if p j then g j else 0 := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter p
  refine ⟨s.card, fun j => (s.equivFin.symm j).1, ?_, fun j => ?_, fun g => ?_⟩
  · exact (Finset.card_le_univ s).trans (by simp)
  · exact (Finset.mem_filter.mp (s.equivFin.symm j).2).2
  · rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter p) g]
    exact Fintype.sum_equiv s.equivFin.symm _ _ fun j => rfl

/-- **The isotypic component with its constant-term data.** Let `φ` be automorphic on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` with `φ = ∑_j f_{Q,j}` and constant terms `φ_S = ∑_{j < k_S} f_{S,j}` along
the standard `S ⊆ Q`, where `f_{S,j}` has polynomial orbits of degree at most `n` for the exponent
`λ_{S,j}` along `S`. For every parameter `κ` of `Q` there are an automorphic function `φ^κ` on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` and families `k^κ_S ≤ k_S`, `λ^κ_{S,j}`, `f^κ_{S,j}` such that
`φ^κ_S = ∑_{j < k^κ_S} f^κ_{S,j}` for `S ⊆ Q`, with `f^κ_{S,j}` of polynomial orbits of degree at
most `n` for `λ^κ_{S,j}`, every `λ^κ_{S,j}` is one of the `λ_{S,j₀}` with `λ_{S,j₀}|_{𝔞_Q} = κ`,
and `φ^κ = φ^κ_Q = ∑_{j : λ_{Q,j}|_{𝔞_Q} = κ} f_{Q,j}`. -/
theorem exists_isotypicFamilies {Q : Idx} {φ : Fun}
    (hφ : 𝓕.IsAutomorphicOn hsmooth Kinf rho Q φ) (n : ℕ) (k : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (f : ∀ S : Idx, Fin (k S) → Fun)
    (hf : ∀ S, S ≤ Q → ∀ j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j))
    (hct : ∀ S, S ≤ Q → 𝓕.constantTerm S φ = ∑ j, f S j)
    (hsum : φ = ∑ j, f Q j)
    (κ : ComplexCharacterParameter F (𝓕.P Q)) :
    ∃ (φκ : Fun) (kκ : Idx → ℕ)
      (lamκ : ∀ S : Idx, Fin (kκ S) → ComplexCharacterParameter F (𝓕.P S))
      (fκ : ∀ S : Idx, Fin (kκ S) → Fun),
      𝓕.IsAutomorphicOn hsmooth Kinf rho Q φκ ∧
      (∀ S, kκ S ≤ k S) ∧
      (∀ S, S ≤ Q → ∀ j, 𝓕.HasPolynomialOrbit S (lamκ S j) n (fκ S j)) ∧
      (∀ S, S ≤ Q → 𝓕.constantTerm S φκ = ∑ j, fκ S j) ∧
      (∀ S (hS : S ≤ Q) (j : Fin (kκ S)), ∃ j₀, lamκ S j = lam S j₀ ∧
        𝓕.nestedExponentRestrict hS (lam S j₀) = κ) ∧
      φκ = ∑ j, (if 𝓕.nestedExponentRestrict le_rfl (lam Q j) = κ then f Q j else 0) ∧
      𝓕.constantTerm Q φκ =
        ∑ j, (if 𝓕.nestedExponentRestrict le_rfl (lam Q j) = κ then f Q j else 0) := by
  classical
  have : Finite Idx :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  let all : Finset (ComplexCharacterParameter F (𝓕.P Q)) :=
    Finset.univ.biUnion fun S : Idx =>
      if hS : S ≤ Q then Finset.univ.image fun j => 𝓕.nestedExponentRestrict hS (lam S j) else ∅
  obtain ⟨D, hfix, hkill⟩ :=
    𝓕.exists_isotypicProjector Q κ (all.erase κ) (Finset.notMem_erase _ _) n
  have hD : ∀ S (hS : S ≤ Q) (j : Fin (k S)), 𝓕.shiftAlgHom Q D (f S j) =
      if 𝓕.nestedExponentRestrict hS (lam S j) = κ then f S j else 0 := by
    intro S hS j
    have horb := 𝓕.nestedPolynomialOrbitRestriction S Q hS (lam S j) n (f S j) (hf S hS j)
    split_ifs with h
    · exact hfix _ (h ▸ horb)
    · refine hkill _ (Finset.mem_erase.mpr ⟨h, ?_⟩) _ horb
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, ?_⟩
      simp only [hS, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hctκ : ∀ S (hS : S ≤ Q), 𝓕.constantTerm S (𝓕.shiftAlgHom Q D φ) =
      ∑ j, if 𝓕.nestedExponentRestrict hS (lam S j) = κ then f S j else 0 := by
    intro S hS
    rw [𝓕.constantTerm_shiftAlgHom hS
      (𝓕.mem_radicalIntegrableSubmodule_of_automorphicOn hsmooth Kinf rho hS le_rfl hφ) D,
      hct S hS, map_sum]
    exact Finset.sum_congr rfl fun j _ => hD S hS j
  let p : ∀ S : Idx, Fin (k S) → Prop := fun S j =>
    ∀ hS : S ≤ Q, 𝓕.nestedExponentRestrict hS (lam S j) = κ
  choose kκ e hk hp hre using fun S : Idx => exists_fin_reindex_filter (M := Fun) (p S)
  refine ⟨𝓕.shiftAlgHom Q D φ, kκ, fun S j => lam S (e S j), fun S j => f S (e S j),
    IsAutomorphicOn.shiftAlgHom 𝓕 hsmooth Kinf rho le_rfl hφ D, hk,
    fun S hS j => hf S hS (e S j), fun S hS => ?_, fun S hS j => ⟨e S j, rfl, hp S j hS⟩, ?_,
    hctκ Q le_rfl⟩
  · rw [hctκ S hS, hre S (f S)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : 𝓕.nestedExponentRestrict hS (lam S j) = κ ↔ p S j :=
      ⟨fun h _ => h, fun h => h hS⟩
    by_cases h : 𝓕.nestedExponentRestrict hS (lam S j) = κ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
  · rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hD Q le_rfl j

/-- **The isotypic decomposition along the split component of `Q`.** Under the hypotheses of
`exists_isotypicFamilies` there are functions `φ^κ`, one for every parameter `κ` of `Q`, with the
properties of `exists_isotypicFamilies`, such that moreover the constant term of `φ^κ` along `Q`
is a finite sum of functions with polynomial orbits of degree at most `n` for the single exponent
`κ`, and `φ = ∑_κ φ^κ`, the sum over the finite set of the restrictions `λ_{Q,j}|_{𝔞_Q}`. -/
theorem exists_isotypicDecomposition {Q : Idx} {φ : Fun}
    (hφ : 𝓕.IsAutomorphicOn hsmooth Kinf rho Q φ) (n : ℕ) (k : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (f : ∀ S : Idx, Fin (k S) → Fun)
    (hf : ∀ S, S ≤ Q → ∀ j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j))
    (hct : ∀ S, S ≤ Q → 𝓕.constantTerm S φ = ∑ j, f S j)
    (hsum : φ = ∑ j, f Q j) :
    ∃ (φκ : ComplexCharacterParameter F (𝓕.P Q) → Fun)
      (kκ : ComplexCharacterParameter F (𝓕.P Q) → Idx → ℕ)
      (lamκ : ∀ κ S, Fin (kκ κ S) → ComplexCharacterParameter F (𝓕.P S))
      (fκ : ∀ κ S, Fin (kκ κ S) → Fun),
      (∀ κ, 𝓕.IsAutomorphicOn hsmooth Kinf rho Q (φκ κ)) ∧
      (∀ κ S, kκ κ S ≤ k S) ∧
      (∀ κ S, S ≤ Q → ∀ j, 𝓕.HasPolynomialOrbit S (lamκ κ S j) n (fκ κ S j)) ∧
      (∀ κ S, S ≤ Q → 𝓕.constantTerm S (φκ κ) = ∑ j, fκ κ S j) ∧
      (∀ κ S (hS : S ≤ Q) (j : Fin (kκ κ S)), ∃ j₀, lamκ κ S j = lam S j₀ ∧
        𝓕.nestedExponentRestrict hS (lam S j₀) = κ) ∧
      (∀ κ, ∃ (m : ℕ) (g : Fin m → Fun), (∀ j, 𝓕.HasPolynomialOrbit Q κ n (g j)) ∧
        𝓕.constantTerm Q (φκ κ) = ∑ j, g j) ∧
      ∑ κ ∈ Finset.univ.image (fun j : Fin (k Q) => 𝓕.nestedExponentRestrict le_rfl (lam Q j)),
        φκ κ = φ := by
  classical
  choose φκ kκ lamκ fκ h1 h2 h3 h4 h5 h6 h7 using
    fun κ => 𝓕.exists_isotypicFamilies hsmooth Kinf rho hφ n k lam f hf hct hsum κ
  refine ⟨φκ, kκ, lamκ, fκ, h1, h2, h3, h4, h5, fun κ => ?_, ?_⟩
  · refine ⟨k Q, fun j => if 𝓕.nestedExponentRestrict le_rfl (lam Q j) = κ then f Q j else 0,
      fun j => ?_, h7 κ⟩
    change 𝓕.HasPolynomialOrbit Q κ n
      (if 𝓕.nestedExponentRestrict le_rfl (lam Q j) = κ then f Q j else 0)
    by_cases h : 𝓕.nestedExponentRestrict le_rfl (lam Q j) = κ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact h ▸ 𝓕.nestedPolynomialOrbitRestriction Q Q le_rfl (lam Q j) n (f Q j) (hf Q le_rfl j)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact (𝓕.polynomialOrbitSubmodule Q κ n).zero_mem
  · rw [Finset.sum_congr rfl fun κ _ => h6 κ, Finset.sum_comm]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    exact ite_eq_left_of_eq_true _ _
      (eq_true (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

end Langlands.Global.StandardParabolicFamily
