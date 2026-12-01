import Langlands.MathlibBase
import WeilConjectures.RepresentationTheory.IntegralModel
import WeilConjectures.NumberTheory.Padics.IntegersShrinkModPow

/-!
# Integral matrices of continuous `ℓ`-adic representations of compact groups

Let `G` be a compact topological group and `ρ` a representation of `G` on a finite-dimensional
vector space `V` over `ℚ̄_ℓ = PadicAlgCl ℓ` whose matrix coefficients `g ↦ φ (ρ g v)` are
continuous. This module puts `ρ` in integral form over a finite extension of `ℚ_ℓ` and reduces it
modulo the maximal ideal.

## Main results

* `IntegralMatrices.exists_integral_matrices`: there are a finite extension `L` of `ℚ_ℓ` inside
  `ℚ̄_ℓ`, a basis `b` of `V` and a homomorphism `A : G →* M_n(𝒪_L)`, `n = dim V`, such that the
  matrix of `ρ g` in `b` is `A g` read in `ℚ̄_ℓ` (`IntegralMatrices.integersMap`).
* `residueMatrixHom`: the reduction of a homomorphism `G →* M_n(R)`, `R` a local ring, modulo
  the maximal ideal, as a homomorphism to the invertible matrices over the residue field.
* `IntegralMatrices.exists_integral_matrices_isOpen_ker`: in addition, the kernel of the
  reduction `G → GL_n(𝒪_L/𝔪_L)` of `A` is open.
* `IntegralMatrices.ringChar_residueField`: the residue field of `𝒪_L` has characteristic `ℓ`.

The matrix coefficients of `ρ` lie in one finite extension `L` of `ℚ_ℓ` (weil-conjectures'
`PadicAlgCl.exists_finiteDimensional_forall_mem`) and are bounded by compactness of `G`, so the
`𝒪_L`-span `T` of the orbit of a basis is a free `𝒪_L`-module of rank `n` spanning `V` and
stable under `G` (weil-conjectures' `PadicAlgCl.exists_lattice_of_forall_mem`). A basis of `T`
is a basis of `V`, and `A g` is the matrix of `ρ g` on `T`. An element `g` with
`‖A g - 1‖ < 1` entrywise lies in the kernel of the reduction, and these `g` form a neighbourhood
of `1`.
-/

noncomputable section

universe u

open Module

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

namespace IntegralMatrices

/-- The inclusion `𝒪_L → ℚ̄_ℓ` of the ring of integers of an intermediate field `L`. -/
abbrev integersMap (L : IntermediateField ℚ_[ℓ] E) : PadicAlgCl.integers ℓ L →+* E :=
  (algebraMap L E).comp (PadicAlgCl.integers ℓ L).subtype

lemma integersMap_injective (L : IntermediateField ℚ_[ℓ] E) :
    Function.Injective (integersMap ℓ L) := fun _ _ h ↦
  Subtype.ext (Subtype.ext h)

/-- **Integral matrices of a continuous representation of a compact group.** A continuous
finite-dimensional representation `ρ` of a compact group `G` over `ℚ̄_ℓ` has a basis in which all
the matrices `ρ g` have entries in the ring of integers `𝒪_L` of one finite extension `L` of
`ℚ_ℓ`; these matrices form a homomorphism `A : G → GL_n(𝒪_L)`. -/
theorem exists_integral_matrices {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E G V)
    (hρ : ∀ (φ : Module.Dual E V) (v : V), Continuous fun g ↦ φ (ρ g v)) :
    ∃ (L : IntermediateField ℚ_[ℓ] E) (_ : FiniteDimensional ℚ_[ℓ] L)
      (b : Module.Basis (Fin (finrank E V)) E V)
      (A : G →* Matrix (Fin (finrank E V)) (Fin (finrank E V)) (PadicAlgCl.integers ℓ L)),
      ∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map (integersMap ℓ L) := by
  classical
  set n := finrank E V
  let b₀ := Module.finBasis E V
  let φ : G →* Matrix (Fin n) (Fin n) E :=
    (LinearMap.toMatrixAlgEquiv b₀).toMonoidHom.comp ρ
  have hφ (i j : Fin n) : Continuous fun g ↦ φ g i j := by
    refine (hρ (b₀.coord i) (b₀ j)).congr fun g ↦ ?_
    change b₀.repr (ρ g (b₀ j)) i = LinearMap.toMatrixAlgEquiv b₀ (ρ g) i j
    rw [LinearMap.toMatrixAlgEquiv_apply]
  obtain ⟨L, hL, hmem⟩ := PadicAlgCl.exists_finiteDimensional_forall_mem ℓ φ hφ
  have hφeq (g : G) : LinearMap.toMatrix b₀ b₀ (ρ g) = φ g := by
    ext i j
    change _ = LinearMap.toMatrixAlgEquiv b₀ (ρ g) i j
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  -- a common bound for the matrix coefficients, by compactness
  have hbound (i j : Fin n) : ∃ C, ∀ g, ‖φ g i j‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hφ i j).continuousOn
    exact ⟨C, fun g ↦ hC g (Set.mem_univ g)⟩
  choose C hC using hbound
  have hCle (g : G) (i j : Fin n) : ‖φ g i j‖ ≤ ∑ i', ∑ j', |C i' j'| :=
    (hC i j g).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j' ↦ |C i j'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j', |C i' j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))))
  set O := PadicAlgCl.integers ℓ (L : Type)
  let f : O →+* E := integersMap ℓ L
  obtain ⟨T, hfree, hrank, hspan, hstab, -⟩ := PadicAlgCl.exists_lattice_of_forall_mem ℓ b₀ ρ L
    (fun g i j ↦ by rw [hφeq]; exact hmem g i j) _ (fun g i j ↦ by rw [hφeq]; exact hCle g i j)
  let _ : Module O V := Module.compHom V f
  -- the case of the zero space
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨L, hL, b₀, 1, fun g ↦ ?_⟩
    ext i
    exact (Fin.elim0 (hn ▸ i))
  have : Module.Finite O T := Module.finite_of_finrank_pos (hrank ▸ hn)
  let β : Module.Basis (Fin n) O T := Module.finBasisOfFinrankEq O T hrank
  let v : Fin n → V := fun k ↦ (β k : V)
  have hsmul (a : O) (x : V) : a • x = f a • x := rfl
  have hT : (T : Set V) ⊆ Submodule.span E (Set.range v) := by
    intro x hx
    have hsum := β.sum_repr ⟨x, hx⟩
    have hx' : x = ∑ k, f (β.repr ⟨x, hx⟩ k) • v k := by
      have := congrArg (fun y : T ↦ (y : V)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      conv_lhs => rw [← this]
      rfl
    rw [hx']
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have htop : ⊤ ≤ Submodule.span E (Set.range v) := by
    rw [← hspan]
    exact Submodule.span_le.mpr hT
  let b : Module.Basis (Fin n) E V :=
    basisOfTopLeSpanOfCardEqFinrank v htop (by simp [n])
  have hb (k : Fin n) : b k = v k := by
    simp [b]
  let A' : G → Matrix (Fin n) (Fin n) O := fun g i j ↦
    β.repr ⟨ρ g (v j), hstab g _ (β j).2⟩ i
  have hA' (g : G) : LinearMap.toMatrix b b (ρ g) = (A' g).map f := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, hb]
    have hsum := β.sum_repr ⟨ρ g (v j), hstab g _ (β j).2⟩
    have hx : ρ g (v j) = ∑ k, f (A' g k j) • b k := by
      have := congrArg (fun y : T ↦ (y : V)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hb]
      rfl
    rw [hx, b.repr_sum_self]
  have hinj : Function.Injective fun M : Matrix (Fin n) (Fin n) O ↦ M.map f :=
    Matrix.map_injective (integersMap_injective ℓ L)
  have hA'one : A' 1 = 1 := hinj (by
    change (A' 1).map f = (1 : Matrix (Fin n) (Fin n) O).map f
    rw [← hA', map_one, LinearMap.toMatrix_one, Matrix.map_one _ (map_zero f) (map_one f)])
  have hA'mul (g h : G) : A' (g * h) = A' g * A' h := hinj (by
    change (A' (g * h)).map f = (A' g * A' h).map f
    rw [← hA', Matrix.map_mul, ← hA', ← hA', map_mul, LinearMap.toMatrix_mul])
  exact ⟨L, hL, b, ⟨⟨A', hA'one⟩, hA'mul⟩, hA'⟩

/-- An integer of `L` whose image in `ℚ̄_ℓ` has norm `< 1` lies in the maximal ideal of `𝒪_L`. -/
lemma mem_maximalIdeal_of_norm_lt_one (L : IntermediateField ℚ_[ℓ] E)
    (a : PadicAlgCl.integers ℓ L) (ha : ‖integersMap ℓ L a‖ < 1) :
    a ∈ IsLocalRing.maximalIdeal (PadicAlgCl.integers ℓ L) := by
  refine (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu ↦ ?_)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h₁ : ‖integersMap ℓ L v‖ ≤ 1 := by
    have : ‖integersMap ℓ L v‖₊ ≤ 1 := v.2
    exact_mod_cast this
  have h₂ : integersMap ℓ L a * integersMap ℓ L v = 1 := by rw [← map_mul, hv, map_one]
  have h₃ := congrArg norm h₂
  rw [norm_mul, norm_one] at h₃
  nlinarith [norm_nonneg (integersMap ℓ L a), norm_nonneg (integersMap ℓ L v)]

/-- `ℓ` vanishes in the residue field of `𝒪_L`. -/
lemma ringChar_residueField (L : IntermediateField ℚ_[ℓ] E) :
    ringChar (IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)) = ℓ := by
  have hprime : (ℓ).Prime := Fact.out
  have h0 : ((ℓ : ℕ) : IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (PadicAlgCl.integers ℓ L)),
      IsLocalRing.residue_eq_zero_iff]
    exact PadicAlgCl.natCast_mem_maximalIdeal_integers ℓ L
  have := (CharP.charP_iff_prime_eq_zero hprime).2 h0
  exact ringChar.eq _ ℓ

end IntegralMatrices

/-- The reduction modulo the maximal ideal of a homomorphism from a group to the square matrices
over a local ring `R`, as a homomorphism to the invertible matrices over the residue field. -/
def residueMatrixHom {R : Type*} [CommRing R] [IsLocalRing R] {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : G →* Matrix ι ι R) :
    G →* (Matrix ι ι (IsLocalRing.ResidueField R))ˣ :=
  MonoidHom.toHomUnits ((RingHom.mapMatrix (IsLocalRing.residue R)).toMonoidHom.comp A)

@[simp]
lemma coe_residueMatrixHom_apply {R : Type*} [CommRing R] [IsLocalRing R] {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : G →* Matrix ι ι R) (g : G) :
    (residueMatrixHom A g : Matrix ι ι (IsLocalRing.ResidueField R)) =
      (A g).map (IsLocalRing.residue R) :=
  rfl

namespace IntegralMatrices

/-- **Integral matrices and their reduction.** A continuous finite-dimensional representation `ρ`
of a compact group `G` over `ℚ̄_ℓ` has a basis in which all the matrices `ρ g` have entries in the
ring of integers `𝒪_L` of one finite extension `L` of `ℚ_ℓ`, through a homomorphism
`A : G → M_n(𝒪_L)`; the kernel of its reduction `G → GL_n(𝒪_L/𝔪_L)` is open. -/
theorem exists_integral_matrices_isOpen_ker {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E G V)
    (hρ : ∀ (φ : Module.Dual E V) (v : V), Continuous fun g ↦ φ (ρ g v)) :
    ∃ (L : IntermediateField ℚ_[ℓ] E) (_ : FiniteDimensional ℚ_[ℓ] L)
      (b : Module.Basis (Fin (finrank E V)) E V)
      (A : G →* Matrix (Fin (finrank E V)) (Fin (finrank E V)) (PadicAlgCl.integers ℓ L)),
      (∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map (integersMap ℓ L)) ∧
        IsOpen ((residueMatrixHom A).ker : Set G) := by
  classical
  obtain ⟨L, hL, b, A, hA⟩ := exists_integral_matrices ℓ ρ hρ
  refine ⟨L, hL, b, A, hA, ?_⟩
  have hcont (i j : Fin (finrank E V)) : Continuous fun g ↦ integersMap ℓ L (A g i j) := by
    refine (hρ (b.coord i) (b j)).congr fun g ↦ ?_
    rw [← Matrix.map_apply (f := integersMap ℓ L), ← hA, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  let S : Set G := ⋂ i, ⋂ j,
    (fun g ↦ integersMap ℓ L (A g i j) - integersMap ℓ L ((1 : Matrix (Fin (finrank E V)) (Fin (finrank E V)) _) i j)) ⁻¹'
      Metric.ball 0 1
  have hS : IsOpen S :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage ((hcont i j).sub continuous_const)
  have h1S : (1 : G) ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage, map_one, sub_self, Metric.mem_ball,
      dist_self, zero_lt_one, implies_true]
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hS.mem_nhds h1S) fun g hg ↦ ?_)
  simp only [S, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, coe_residueMatrixHom_apply,
    Units.val_one]
  ext i j
  rw [Matrix.map_apply, ← sub_eq_zero, ← map_one (RingHom.mapMatrix
      (IsLocalRing.residue (PadicAlgCl.integers ℓ L))), RingHom.mapMatrix_apply, Matrix.map_apply,
    ← map_sub, IsLocalRing.residue_eq_zero_iff]
  refine mem_maximalIdeal_of_norm_lt_one ℓ L _ ?_
  rw [map_sub]
  exact hg i j

end IntegralMatrices

end Langlands.Henniart.Laumon
