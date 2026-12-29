import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDualProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.Archimedean.RealStandardModuleFourier
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction

/-!
# The central element `-1` on irreducible `(𝔤, K)`-modules of `GL_n(ℝ)` and `GL_n(ℂ)`

The scalar matrix `-1` lies in the maximal compact subgroup `O(n)` or `U(n)`, is central
there, and is fixed by conjugation, so on a `(𝔤, K)`-module it commutes with the whole
action. On an irreducible `(𝔤, K)`-module it therefore acts by a scalar as soon as it acts
by that scalar on the image of one nonzero `(𝔤, K)`-map. On a standard module it acts by the
product of the position characters at `-1`, which is the determinant of the standard Weil
parameter at `RealWeil.j` (real case) or at `-1 ∈ ComplexWeil` (complex case). Hence `-1`
acts by this determinant on every irreducible `(𝔤, K)`-module with a Langlands parameter.
-/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean

/-! ## A central element acting by a scalar on an irreducible module -/

section General

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On an irreducible `(𝔤, K)`-module, an element `z` central in `K` and commuting with the
Lie algebra action acts by `c` everywhere once it acts by `c` on the image of a nonzero map
`B`. -/
theorem IsIrreducibleGKModule.eq_smul_of_image {ρ : Representation ℂ K V}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (hirr : IsIrreducibleGKModule ρ π) {z : K}
    (hz : ∀ k : K, z * k = k * z) (hzπ : ∀ (X : L) (v : V), ρ z (π X v) = π X (ρ z v))
    {W : Type*} [AddCommGroup W] [Module ℂ W] {B : W →ₗ[ℂ] V} (hB : B ≠ 0) {c : ℂ}
    (hc : ∀ w : W, ρ z (B w) = c • B w) (v : V) : ρ z v = c • v := by
  let S : Submodule ℂ V := LinearMap.ker (ρ z - c • LinearMap.id)
  have hmem : ∀ v : V, v ∈ S ↔ ρ z v = c • v := by
    intro v
    simp [S, sub_eq_zero]
  have hK : ∀ (k : K), ∀ w ∈ S, ρ k w ∈ S := by
    intro k w hw
    rw [hmem] at hw ⊢
    rw [← Module.End.mul_apply, ← map_mul, hz k, map_mul, Module.End.mul_apply, hw, map_smul]
  have hL : ∀ (X : L), ∀ w ∈ S, π X w ∈ S := by
    intro X w hw
    rw [hmem] at hw ⊢
    rw [hzπ, hw, map_smul]
  rcases hirr.2 S hK hL with h | h
  · exfalso
    apply hB
    refine LinearMap.ext fun w => ?_
    have hw : B w ∈ S := (hmem _).2 (hc w)
    rw [h, Submodule.mem_bot] at hw
    simpa using hw
  · exact (hmem v).1 (h ▸ Submodule.mem_top)

end General

/-! ## `-1` commutes with the `(𝔤, K)`-action -/

section Commute

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `-1` is central in `U(n, F)`. -/
theorem neg_one_mul_comm_unitaryGroup {n : ℕ} {F : Type*} [RCLike F]
    (k : Matrix.unitaryGroup (Fin n) F) : (-1 : Matrix.unitaryGroup (Fin n) F) * k = k * -1 := by
  rw [neg_one_mul, mul_neg_one]

/-- Conjugation by `-1 ∈ U(n, F)` fixes every matrix. -/
theorem coe_neg_one_conj_unitaryGroup {n : ℕ} {F : Type*} [RCLike F]
    (X : Matrix (Fin n) (Fin n) F) :
    ((-1 : Matrix.unitaryGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * X *
      (star (-1 : Matrix.unitaryGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = X := by
  simp [Unitary.coe_neg]

/-- On a real `(𝔤, K)`-module, `-1 ∈ O(n)` commutes with the action of `ℂ ⊗_ℝ 𝔤𝔩_n(ℝ)`. -/
theorem IsRealGKModule.neg_one_comm {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsRealGKModule n ρ π)
    (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : V) : ρ (-1) (π X v) = π X (ρ (-1) v) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have h1 : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 := h.2.2.2 (-1) X v
    rw [coe_neg_one_conj_unitaryGroup] at h2
    rw [h1, map_smul, LinearMap.smul_apply, map_smul, h2, LinearMap.smul_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

/-- On a complex `(𝔤, K)`-module, `-1 ∈ U(n)` commutes with the action of
`ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`. -/
theorem IsComplexGKModule.neg_one_comm {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsComplexGKModule n ρ π)
    (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) (v : V) : ρ (-1) (π X v) = π X (ρ (-1) v) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have h1 : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 := h.2.2.2 (-1) X v
    rw [coe_neg_one_conj_unitaryGroup] at h2
    rw [h1, map_smul, LinearMap.smul_apply, map_smul, h2, LinearMap.smul_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Commute

/-! ## `-1` on the principal series -/

section PrincipalSeries

variable {F : Type} [RCLike F]

/-- The diagonal matrix with all entries `-1` is the scalar matrix `-1`. -/
theorem diagonalUnits_neg_one (N : ℕ) :
    (Iwasawa.diagonalUnits (fun _ : Fin N => (-1 : Fˣ)) : Langlands.GeneralLinear N F) = -1 := by
  refine Units.ext ?_
  rw [Iwasawa.diagonalUnits_val]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- The principal series character at the diagonal matrix `-1` is `∏ᵢ χᵢ(-1)`. -/
theorem principalSeriesCharacter_neg_one (N : ℕ) (χ : ℕ → Fˣ → ℂ) :
    principalSeriesCharacter F N χ (fun _ => -1) = ∏ i : Fin N, χ i (-1) := by
  unfold principalSeriesCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- A function in the principal series is multiplied by `∏ᵢ χᵢ(-1)` under right translation
by the central element `-1`. -/
theorem principalSeries_apply_mul_neg_one {N : ℕ} {χ : ℕ → Fˣ → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ principalSeries F N χ)
    (g : Langlands.GeneralLinear N F) :
    f (g * -1) = (∏ i : Fin N, χ i (-1)) * f g := by
  have h := hf.2 (fun _ => -1) 1 g
  rw [diagonalUnits_neg_one, principalSeriesCharacter_neg_one] at h
  rw [← h]
  congr 1
  simp [mul_neg, neg_mul]

end PrincipalSeries

/-! ## The position characters at `-1` -/

section Positions

/-- The character `z ↦ (z / |z|)^l |z|^{2t}` of `ℂ^×` takes the value `(-1)^{|l|}` at `-1`. -/
theorem complexCharacter_neg_one (d : ComplexCharacterData) :
    (d.character (-1) : ℂ) = (-1 : ℂ) ^ d.weight.natAbs := by
  rw [d.character_eq]
  have h1 : ((-1 : ComplexWeil) : ℂ) = -1 := by simp
  rw [h1]
  simp only [norm_neg, norm_one, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  rcases Int.even_or_odd d.weight with h | h
  · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]
  · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow]

/-- Position characters beyond the rank of `ds` are trivial at `-1`. -/
theorem realPositionCharacter_neg_one_of_le :
    ∀ (ds : List RealBlock) (p : ℕ), realRank ds ≤ p → realPositionCharacter ds p (-1) = 1
  | [], _, _ => rfl
  | .character _ :: ds, p, h => by
      rw [realRank_cons] at h
      simp only [RealBlock.rank] at h
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      exact realPositionCharacter_neg_one_of_le ds q (by omega)
  | .induced _ :: ds, p, h => by
      rw [realRank_cons] at h
      simp only [RealBlock.rank] at h
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      exact realPositionCharacter_neg_one_of_le ds q (by omega)

/-- The product of the position characters of `ds` at `-1` over its rank is the product of the
block determinants at `-1`. -/
theorem prod_range_realPositionCharacter_neg_one :
    ∀ ds : List RealBlock,
      ∏ i ∈ Finset.range (realRank ds), realPositionCharacter ds i (-1) =
        (ds.map fun x => (x.determinant (-1) : ℂ)).prod
  | [] => by simp [realRank]
  | .character d :: ds => by
      rw [realRank_cons, Finset.prod_range_add, List.map_cons, List.prod_cons,
        ← prod_range_realPositionCharacter_neg_one ds]
      simp only [RealBlock.rank, Finset.prod_range_one]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [add_comm]
      rfl
  | .induced d :: ds => by
      rw [realRank_cons, Finset.prod_range_add, List.map_cons, List.prod_cons,
        ← prod_range_realPositionCharacter_neg_one ds]
      simp only [RealBlock.rank]
      congr 1
      · rw [Finset.prod_range_succ, Finset.prod_range_one]
        change realInducedFirstCharacter d (-1) * realInducedSecondCharacter d (-1) = _
        rw [RealBlock.coe_determinant_induced]
        have h1 : (d.character (realToComplex (-1)) : ℂ) = (-1 : ℂ) ^ d.weight.natAbs := by
          rw [← complexCharacter_neg_one]
          congr 2
          ext
          simp [realToComplex]
        rw [h1]
        simp [realInducedFirstCharacter, realInducedSecondCharacter, pow_succ]
      · refine Finset.prod_congr rfl fun x _ => ?_
        rw [add_comm]
        rfl

/-- The product over the first `N ≥ rank` positions of the position characters at `-1` is
the product of the block determinants at `-1`. -/
theorem prod_realPositionCharacter_neg_one {N : ℕ} {ds : List RealBlock}
    (hN : realRank ds ≤ N) :
    ∏ i : Fin N, realPositionCharacter ds i (-1) =
      (ds.map fun x => (x.determinant (-1) : ℂ)).prod := by
  rw [Fin.prod_univ_eq_prod_range (fun i => realPositionCharacter ds i (-1)) N,
    ← Nat.add_sub_cancel' hN, Finset.prod_range_add, prod_range_realPositionCharacter_neg_one,
    Finset.prod_eq_one fun x _ => realPositionCharacter_neg_one_of_le ds _ (by omega), mul_one]

/-- Position characters beyond the length of `ds` are trivial at `-1`. -/
theorem complexPositionCharacter_neg_one_of_le :
    ∀ (ds : List ComplexCharacterData) (p : ℕ), ds.length ≤ p →
      complexPositionCharacter ds p (-1) = 1
  | [], _, _ => rfl
  | _ :: ds, p, h => by
      simp only [List.length_cons] at h
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      exact complexPositionCharacter_neg_one_of_le ds q (by omega)

/-- The product of the position characters of `ds` at `-1` over its length is the product of
the characters of `ds` at `-1`. -/
theorem prod_range_complexPositionCharacter_neg_one :
    ∀ ds : List ComplexCharacterData,
      ∏ i ∈ Finset.range ds.length, complexPositionCharacter ds i (-1) =
        (ds.map fun d => (d.character (-1) : ℂ)).prod
  | [] => by simp
  | d :: ds => by
      rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons,
        ← prod_range_complexPositionCharacter_neg_one ds, mul_comm]
      rfl

/-- The product over the first `N ≥ length` positions of the position characters at `-1` is the
product of the characters of `ds` at `-1`. -/
theorem prod_complexPositionCharacter_neg_one {N : ℕ} {ds : List ComplexCharacterData}
    (hN : ds.length ≤ N) :
    ∏ i : Fin N, complexPositionCharacter ds i (-1) =
      (ds.map fun d => (d.character (-1) : ℂ)).prod := by
  rw [Fin.prod_univ_eq_prod_range (fun i => complexPositionCharacter ds i (-1)) N,
    ← Nat.add_sub_cancel' hN, Finset.prod_range_add, prod_range_complexPositionCharacter_neg_one,
    Finset.prod_eq_one fun x _ => complexPositionCharacter_neg_one_of_le ds _ (by omega),
    mul_one]

end Positions

/-! ## `-1` on standard modules and on irreducible `(𝔤, K)`-modules -/

section Standard

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The value in `ℂ` of a product of units is the product of their values. -/
theorem list_prod_map_units_val {α : Type*} (l : List α) (f : α → ℂˣ) :
    (((l.map f).prod : ℂˣ) : ℂ) = (l.map fun x => (f x : ℂ)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The unit of `GL_n(F)` underlying `-1 ∈ U(n, F)` is `-1`. -/
theorem unitary_toUnits_neg_one {n : ℕ} {F : Type*} [RCLike F] :
    (Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) F) : Langlands.GeneralLinear n F) = -1 :=
  Units.ext (by simp [Unitary.coe_neg])

/-- On the `O(n)`-finite functions of the real standard module of `ds`, with
`realRank ds ≤ n`, the element `-1 ∈ O(n)` acts by the determinant of the standard Weil
parameter of `ds` at `j`. -/
theorem realStandardRep_neg_one {n : ℕ} {ds : List RealBlock} (hds : realRank ds ≤ n)
    (f : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
    realStandardRep n ds (-1) f =
      ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • f := by
  apply Subtype.ext
  funext g
  rw [realStandardRep_apply_coe, Endoscopy.GenericIntertwining.ArchimedeanDual.det_realModel,
    list_prod_map_units_val]
  change (f : Langlands.GeneralLinear n ℝ → ℂ) (g * Unitary.toUnits (-1)) =
    _ * (f : Langlands.GeneralLinear n ℝ → ℂ) g
  rw [unitary_toUnits_neg_one,
    principalSeries_apply_mul_neg_one (realStandardModule_le_principalSeries n ds f.2.1),
    prod_realPositionCharacter_neg_one hds]

/-- On the `U(n)`-finite functions of the complex standard module of `ds`, with
`ds.length ≤ n`, the element `-1 ∈ U(n)` acts by the determinant of the standard Weil
parameter of `ds` at `-1`. -/
theorem complexStandardRep_neg_one {n : ℕ} {ds : List ComplexCharacterData}
    (hds : ds.length ≤ n)
    (f : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
    complexStandardRep n ds (-1) f =
      ((complexModel ds).val.determinantCharacter (-1) : ℂ) • f := by
  apply Subtype.ext
  funext g
  rw [principalSeriesRep_apply_coe ℂ n (complexPositionCharacter ds) (-1) f,
    Endoscopy.GenericIntertwining.ArchimedeanDual.det_complexModel, list_prod_map_units_val]
  change (f : Langlands.GeneralLinear n ℂ → ℂ) (g * Unitary.toUnits (-1)) =
    _ * (f : Langlands.GeneralLinear n ℂ → ℂ) g
  rw [unitary_toUnits_neg_one, principalSeries_apply_mul_neg_one f.2.1,
    prod_complexPositionCharacter_neg_one hds]

/-- A standard-module intertwiner carries the action of `-1` to multiplication by the
determinant of the standard Weil parameter at `j`. -/
theorem IsRealStandardIntertwiner.neg_one_apply {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V} {ds : List RealBlock}
    {B : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] V}
    (hB : IsRealStandardIntertwiner n ρ π ds B) (hds : realRank ds ≤ n)
    (f : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
    ρ (-1) (B f) = ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • B f := by
  rw [← hB.map_realStandardRep, realStandardRep_neg_one hds, map_smul]

/-- A standard-module intertwiner carries the action of `-1` to multiplication by the
determinant of the standard Weil parameter at `-1`. -/
theorem IsComplexStandardIntertwining.neg_one_apply {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ds : List ComplexCharacterData}
    {A : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ] V}
    (hA : IsComplexStandardIntertwining n ρ π ds A) (hds : ds.length ≤ n)
    (f : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
    ρ (-1) (A f) = ((complexModel ds).val.determinantCharacter (-1) : ℂ) • A f := by
  rw [← hA.map_complexStandardRep, complexStandardRep_neg_one hds, map_smul]

/-- On an irreducible real `(𝔤, K)`-module receiving a nonzero intertwiner from the standard
module of `ds`, `realRank ds ≤ n`, the element `-1 ∈ O(n)` acts by the determinant of the
standard Weil parameter of `ds` at `j`. -/
theorem IsRealGKModule.neg_one_eq_smul {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V} (hgk : IsRealGKModule n ρ π)
    (hirr : IsIrreducibleGKModule ρ π) {ds : List RealBlock}
    {B : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] V}
    (hB : IsRealStandardIntertwiner n ρ π ds B) (hB0 : B ≠ 0) (hds : realRank ds ≤ n)
    (v : V) : ρ (-1) v = ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • v :=
  hirr.eq_smul_of_image neg_one_mul_comm_unitaryGroup hgk.neg_one_comm hB0
    (hB.neg_one_apply hds) v

/-- On an irreducible complex `(𝔤, K)`-module receiving a nonzero intertwiner from the
standard module of `ds`, `ds.length ≤ n`, the element `-1 ∈ U(n)` acts by the determinant of
the standard Weil parameter of `ds` at `-1`. -/
theorem IsComplexGKModule.neg_one_eq_smul {n : ℕ}
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V} (hgk : IsComplexGKModule n ρ π)
    (hirr : IsIrreducibleGKModule ρ π) {ds : List ComplexCharacterData}
    {A : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ] V}
    (hA : IsComplexStandardIntertwining n ρ π ds A) (hA0 : A ≠ 0) (hds : ds.length ≤ n)
    (v : V) : ρ (-1) v = ((complexModel ds).val.determinantCharacter (-1) : ℂ) • v :=
  hirr.eq_smul_of_image neg_one_mul_comm_unitaryGroup hgk.neg_one_comm hA0
    (hA.neg_one_apply hds) v

end Standard

/-! ## Passage to representations by bounded operators -/

section Banach

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An element `z` central in `G` that acts by `c` on a nonzero vector of a topologically
irreducible representation by bounded operators acts by `c` everywhere. -/
theorem eq_smul_one_of_isTopologicallyIrreducible [TopologicalSpace G]
    {π : G →* (E →L[ℂ] E)} (hirr : IsTopologicallyIrreducible π) {z : G}
    (hz : ∀ g : G, z * g = g * z) {c : ℂ} {v₀ : E} (hv₀ : v₀ ≠ 0) (hc : π z v₀ = c • v₀) :
    π z = c • 1 := by
  let S : Submodule ℂ E := LinearMap.ker ((π z - c • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hmem : ∀ v : E, v ∈ S ↔ π z v = c • v := by
    intro v
    simp [S, sub_eq_zero]
  have hclosed : IsClosed (S : Set E) := (π z - c • 1).isClosed_ker
  have hG : ∀ (g : G), ∀ w ∈ S, π g w ∈ S := by
    intro g w hw
    rw [hmem] at hw ⊢
    have hzg : π z * π g = π g * π z := by rw [← map_mul, hz g, map_mul]
    calc π z (π g w) = (π z * π g) w := rfl
      _ = (π g * π z) w := by rw [hzg]
      _ = c • π g w := by rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hw,
          map_smul]
  rcases hirr.2 S hclosed hG with h | h
  · exfalso
    have hv : v₀ ∈ S := (hmem v₀).2 hc
    rw [h, Submodule.mem_bot] at hv
    exact hv₀ hv
  · ext v
    have hv : v ∈ S := h ▸ Submodule.mem_top
    simpa using (hmem v).1 hv

/-- An element `z` acting by `c` on a dense subspace acts by `c` everywhere. -/
theorem eq_smul_one_of_dense {π : G →* (E →L[ℂ] E)} {z : G} {c : ℂ} {S : Submodule ℂ E}
    (hS : Dense (S : Set E)) (hc : ∀ v ∈ S, π z v = c • v) : π z = c • 1 := by
  have h := Continuous.ext_on hS (π z).continuous (c • (1 : E →L[ℂ] E)).continuous
    fun v hv => by simpa using hc v hv
  exact DFunLike.coe_injective h

end Banach

end Langlands.Archimedean

namespace Langlands.NormalizedIntertwining.Archimedean

open scoped Matrix.Norms.Operator

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Weil.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Blocks with a Langlands parameter -/

/-- On the irreducible `(𝔤, K)`-module of a block of `GL_n(ℝ)` with Langlands parameter `ds`,
`-1 ∈ O(n)` acts by the determinant of the standard Weil parameter of `ds` at `j`. -/
theorem Block.gkRep_neg_one_of_realLanglandsParameter {n : ℕ} {b : Block ℝ n}
    (hirr : IsIrreducibleGKModule b.gkRep b.gkLie) {ds : List RealBlock}
    (hds : IsRealLanglandsParameter b ds) (v : b.KFinite) :
    b.gkRep (-1) v = ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • v := by
  obtain ⟨hrank, -, -, B, hB0, hB⟩ := hds
  exact (isRealGKModule_kFinite b.space b.smooth (fun k _ f hf => b.translate k f hf)
    b.derivative).neg_one_eq_smul hirr hB hB0 hrank.le v

/-- On the irreducible `(𝔤, K)`-module of a block of `GL_n(ℂ)` with Langlands parameter `ds`,
`-1 ∈ U(n)` acts by the determinant of the standard Weil parameter of `ds` at `-1`. -/
theorem Block.gkRep_neg_one_of_complexLanglandsParameter {n : ℕ} {b : Block ℂ n}
    (hirr : IsIrreducibleGKModule b.gkRep b.gkLie) {ds : List ComplexCharacterData}
    (hds : IsComplexLanglandsParameter b ds) (v : b.KFinite) :
    b.gkRep (-1) v = ((complexModel ds).val.determinantCharacter (-1) : ℂ) • v := by
  obtain ⟨hlen, -, A, hA0, hA⟩ := hds
  exact (isComplexGKModule_kFinite b.space b.smooth (fun k _ f hf => b.translate k f hf)
    b.derivative).neg_one_eq_smul hirr hA hA0 hlen.le v

/-! ## Representations by bounded operators infinitesimally equivalent to a block -/

section Banach

variable {F : Type} [RCLike F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `-1 ∈ K` acts by `c` on the `K`-finite functions of a block, it acts by `c` on the
smooth `K`-finite vectors of every representation infinitesimally equivalent to the block. -/
theorem Block.neg_one_apply_of_infinitesimallyEquivalent {n : ℕ} {b : Block F n} {c : ℂ}
    (hc : ∀ f : b.KFinite, b.gkRep (-1) f = c • f)
    {π : Langlands.GeneralLinear n F →* (E →L[ℂ] E)}
    (heq : IsInfinitesimallyEquivalent (matrixModel F n) π (unitaryCompact F n) b.space)
    {v : E} (hv : v ∈ kFiniteSmoothVectors (matrixModel F n) π (unitaryCompact F n)) :
    π (-1) v = c • v := by
  obtain ⟨e, heK, -⟩ := heq
  obtain ⟨hv', he⟩ := heK ⟨Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) F),
    (-1 : Matrix.unitaryGroup (Fin n) F).2⟩ ⟨v, hv⟩
  have h1 : e ⟨_, hv'⟩ = e (c • ⟨v, hv⟩) := by
    apply Subtype.ext
    rw [he, map_smul]
    exact congrArg Subtype.val (hc (e ⟨v, hv⟩))
  have h2 := congrArg Subtype.val (e.injective h1)
  simpa [unitary_toUnits_neg_one] using h2

/-- If `-1 ∈ K` acts by `c` on the `K`-finite functions of a nonzero block, it acts by `c`
on every topologically irreducible representation by bounded operators infinitesimally
equivalent to the block. -/
theorem Block.neg_one_eq_of_isTopologicallyIrreducible {n : ℕ} {b : Block F n} {c : ℂ}
    (hb : Nontrivial b.KFinite) (hc : ∀ f : b.KFinite, b.gkRep (-1) f = c • f)
    {π : Langlands.GeneralLinear n F →* (E →L[ℂ] E)}
    (heq : IsInfinitesimallyEquivalent (matrixModel F n) π (unitaryCompact F n) b.space)
    (hirr : IsTopologicallyIrreducible π) : π (-1) = c • 1 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : b.KFinite)
  have heq' := heq
  obtain ⟨e, -, -⟩ := heq'
  refine eq_smul_one_of_isTopologicallyIrreducible hirr
    (fun g => by rw [neg_one_mul, mul_neg_one]) (v₀ := (e.symm f : E)) ?_
    (b.neg_one_apply_of_infinitesimallyEquivalent hc heq (e.symm f).2)
  intro h0
  apply hf
  have : e.symm f = 0 := Subtype.ext h0
  simpa using congrArg e this

/-- If `-1 ∈ K` acts by `c` on the `K`-finite functions of a block, it acts by `c` on every
representation by bounded operators infinitesimally equivalent to the block whose smooth
`K`-finite vectors are dense. -/
theorem Block.neg_one_eq_of_dense {n : ℕ} {b : Block F n} {c : ℂ}
    (hc : ∀ f : b.KFinite, b.gkRep (-1) f = c • f)
    {π : Langlands.GeneralLinear n F →* (E →L[ℂ] E)}
    (heq : IsInfinitesimallyEquivalent (matrixModel F n) π (unitaryCompact F n) b.space)
    (hd : Dense (kFiniteSmoothVectors (matrixModel F n) π (unitaryCompact F n) : Set E)) :
    π (-1) = c • 1 :=
  eq_smul_one_of_dense hd fun _ hv => b.neg_one_apply_of_infinitesimallyEquivalent hc heq hv

end Banach

/-- On a topologically irreducible representation by bounded operators of `GL_n(ℝ)`
infinitesimally equivalent to an irreducible block with Langlands parameter `ds`, the scalar
matrix `-1` acts by the determinant of the standard Weil parameter of `ds` at `j`. -/
theorem neg_one_eq_realDeterminant {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {π : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)} {b : Block ℝ n}
    (hb : IsIrreducibleGKModule b.gkRep b.gkLie) {ds : List RealBlock}
    (hds : IsRealLanglandsParameter b ds)
    (heq : IsInfinitesimallyEquivalent (matrixModel ℝ n) π (unitaryCompact ℝ n) b.space)
    (hirr : IsTopologicallyIrreducible π) :
    π (-1) = ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • 1 :=
  Block.neg_one_eq_of_isTopologicallyIrreducible hb.1
    (Block.gkRep_neg_one_of_realLanglandsParameter hb hds) heq hirr

/-- On a topologically irreducible representation by bounded operators of `GL_n(ℂ)`
infinitesimally equivalent to an irreducible block with Langlands parameter `ds`, the scalar
matrix `-1` acts by the determinant of the standard Weil parameter of `ds` at `-1`. -/
theorem neg_one_eq_complexDeterminant {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {π : Langlands.GeneralLinear n ℂ →* (E →L[ℂ] E)} {b : Block ℂ n}
    (hb : IsIrreducibleGKModule b.gkRep b.gkLie) {ds : List ComplexCharacterData}
    (hds : IsComplexLanglandsParameter b ds)
    (heq : IsInfinitesimallyEquivalent (matrixModel ℂ n) π (unitaryCompact ℂ n) b.space)
    (hirr : IsTopologicallyIrreducible π) :
    π (-1) = ((complexModel ds).val.determinantCharacter (-1) : ℂ) • 1 :=
  Block.neg_one_eq_of_isTopologicallyIrreducible hb.1
    (Block.gkRep_neg_one_of_complexLanglandsParameter hb hds) heq hirr

end Langlands.NormalizedIntertwining.Archimedean
