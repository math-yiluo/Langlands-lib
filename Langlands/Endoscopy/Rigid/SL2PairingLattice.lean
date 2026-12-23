import Langlands.Endoscopy.Rigid.KottwitzEvaluation
import Langlands.Endoscopy.LocalDuality.QuadraticCharacter
import Langlands.Geometry.Building.Kottwitz.TorusInertiaFunctoriality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Lattice lemmas for the pairing term of (5.1) on the norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Geometry.Building.Kottwitz
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

section Divisible

variable {K : Type u} [Field K] (A : CommGroupScheme (Spec (CommRingCat.of K)))

/-- A cocharacter of a split torus that is trivial at a primitive `n`-th root of unity is
divisible by `n`. -/
theorem exists_zsmul_eq_of_cocharacterPoints_eq_one (hA : IsSplitTorus A.toGrp) {n : ℕ}
    {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n) {c : cocharacterLattice A}
    (h : CocharacterUniformizer.cocharacterPoints K A c ζ = 1) :
    ∃ d : cocharacterLattice A, c = (n : ℤ) • d := by
  set f := cocharacterDualEquiv A hA c with hf
  have hdvd : ∀ χ, (n : ℤ) ∣ f χ := by
    intro χ
    have hχ := congrArg
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice A).symm χ)) h
    rw [CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, map_one] at hχ
    exact (hζ.zpow_eq_one_iff_dvd _).1 hχ
  let g : Module.Dual ℤ (characterLattice A) :=
    { toFun := fun χ => f χ / n
      map_add' := fun χ χ' => by
        rw [map_add, Int.add_ediv_of_dvd_left (hdvd χ)]
      map_smul' := fun m χ => by
        rw [map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Int.mul_ediv_assoc _ (hdvd χ)] }
  refine ⟨(cocharacterDualEquiv A hA).symm g, (cocharacterDualEquiv A hA).injective ?_⟩
  rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  ext χ
  change f χ = (n : ℤ) * (f χ / n)
  rw [Int.mul_ediv_cancel' (hdvd χ)]

end Divisible

section Evaluation

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A cocharacter `λ` of a torus over `F` with `λ(μ_n(K)) = 1` lies in `n X_*(S)`. -/
theorem exists_zsmul_eq_of_cocharacterEval_eq_one [CharZero F] [IsSepClosure F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp) {n : ℕ} (hn : 0 < n)
    {lam : Ylat F K S} (h : ∀ x : Kˣ, x ^ n = 1 → cocharacterEval lam x = 1) :
    ∃ d : Ylat F K S, lam = (n : ℤ) • d := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : NeZero (n : K) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζu := hζ.isUnit_unit hn.ne'
  apply exists_zsmul_eq_of_cocharacterPoints_eq_one _
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure S hS) hζu
  apply (GaloisPointComparison.baseChangeCoeffEquiv F K S.toGrp).injective
  rw [map_one]
  exact h _ hζu.pow_eq_one

/-- Cocharacter lattices of tori over `F` are torsion-free. -/
theorem zsmul_cancel_of_isTorus [IsSepClosure F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp) {n : ℤ} (hn : n ≠ 0)
    {y z : Ylat F K S} (h : n • y = n • z) : y = z := by
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) S hS
  apply (cocharacterDualEquiv _ hsplit).injective
  ext χ
  have hχ := congrArg (fun w => cocharacterDualEquiv _ hsplit w χ) h
  simp only [LinearEquiv.map_smul, LinearMap.smul_apply, smul_eq_mul] at hχ
  exact mul_left_cancel₀ hn hχ

end Evaluation

section Functoriality

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S S' S'' : CommGroupScheme (Spec (CommRingCat.of F))}

theorem latticeMap_comp (f : S ⟶ S') (g : S' ⟶ S'') (x : Ylat F K S) :
    latticeMap (f ≫ g) x = latticeMap g (latticeMap f x) := by
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (f ≫ g) =
    (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map g
  rw [CategoryTheory.Functor.map_comp, Category.assoc]

theorem latticeMap_id (x : Ylat F K S) : latticeMap (𝟙 S) x = x := by
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 S) = x
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- An isomorphism of commutative group schemes induces an isomorphism of cocharacter
lattices. -/
def latticeEquiv (e : S ≅ S') : Ylat F K S ≃ₗ[ℤ] Ylat F K S' :=
  LinearEquiv.ofLinearMap (latticeMap e.hom) (latticeMap e.inv)
    (LinearMap.ext fun x => by
      change latticeMap e.hom (latticeMap e.inv x) = x
      rw [← latticeMap_comp, e.inv_hom_id, latticeMap_id])
    (LinearMap.ext fun x => by
      change latticeMap e.inv (latticeMap e.hom x) = x
      rw [← latticeMap_comp, e.hom_inv_id, latticeMap_id])

theorem latticeEquiv_apply (e : S ≅ S') (x : Ylat F K S) :
    latticeEquiv e x = latticeMap e.hom x := rfl

/-- The map on cocharacter lattices induced by a homomorphism is Galois-equivariant. -/
theorem latticeMap_torusAction (f : S ⟶ S') (σ : K ≃ₐ[F] K) (x : Ylat F K S) :
    latticeMap f (LocalDuality.torusAction F K S σ x) =
      LocalDuality.torusAction F K S' σ (latticeMap f x) :=
  (Geometry.Building.Kottwitz.geometricCocharacterMap_galois F K f σ x).symm

end Functoriality

section NormOne

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]

open Classical in
/-- On the cocharacter lattice of a torus isomorphic to the norm-one torus `E¹` of a quadratic
extension, `σ ∈ Γ` acts trivially if it fixes the image of `τ : E → K`, and by `-1` otherwise. -/
theorem normOne_torusAction (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E) (σ : K ≃ₐ[F] K) (y : Ylat F K S) :
    LocalDuality.torusAction F K S σ y = if σ.symm.toAlgHom.comp τ = τ then y else -y := by
  let φ : S ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E :=
    CommGroupScheme.isoOfGroupIso e
  apply (latticeEquiv (K := K) φ).injective
  rw [latticeEquiv_apply, latticeMap_torusAction,
    LocalDuality.quadratic_cocharacter_action F E K h₂ τ σ]
  split
  · rfl
  · rw [latticeEquiv_apply, LinearMap.map_neg]

/-- A coordinate `X_*(S) ≃ ℤ` for a torus `S` isomorphic to the norm-one torus `E¹` of a
quadratic extension. -/
def normOneCoordinate (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E) : Ylat F K S ≃+ ℤ :=
  (latticeEquiv (K := K) (CommGroupScheme.isoOfGroupIso e :
    S ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)).toAddEquiv.trans
    (LocalDuality.quadraticCoordinate F E K h₂ τ)

end NormOne

section QuadraticSubgroup

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
theorem fieldRange_fixingSubgroup_index [IsGalois F K] (h₂ : Module.finrank F E = 2)
    (τ : E →ₐ[F] K) : τ.fieldRange.fixingSubgroup.index = 2 := by
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact τ.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans h₂

/-- `Gal(K/τ(E))`, an open normal subgroup of index two of `Gal(K/F)` for a quadratic
extension `E/F` embedded in `K` by `τ`. -/
def quadraticSubgroup [IsGalois F K] (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) :
    OpenNormalSubgroup (K ≃ₐ[F] K) where
  toSubgroup := τ.fieldRange.fixingSubgroup
  isOpen' := by
    have : FiniteDimensional F τ.fieldRange := τ.equivFieldRange.toLinearEquiv.finiteDimensional
    exact τ.fieldRange.fixingSubgroup_isOpen
  isNormal' := Subgroup.normal_of_index_eq_two (fieldRange_fixingSubgroup_index h₂ τ)

theorem quadraticSubgroup_index [IsGalois F K] (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) :
    ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) :
      Subgroup (K ≃ₐ[F] K)).index = 2 :=
  fieldRange_fixingSubgroup_index h₂ τ

theorem mem_quadraticSubgroup [IsGalois F K] (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    (σ : K ≃ₐ[F] K) :
    σ ∈ ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) ↔
      σ.symm.toAlgHom.comp τ = τ := by
  change σ ∈ τ.fieldRange.fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    ext y
    change σ.symm (τ y) = τ y
    rw [AlgEquiv.symm_apply_eq]
    exact (h (τ y) ⟨y, rfl⟩).symm
  · rintro h _ ⟨y, rfl⟩
    have hy : σ.symm (τ y) = τ y := DFunLike.congr_fun h y
    rw [AlgEquiv.symm_apply_eq] at hy
    exact hy.symm

end QuadraticSubgroup

section Torsion

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)

/-- `I Y ⊆ q_* Y`. -/
theorem augmentationImage_le_range :
    augmentationImage (K := K) q ≤ LinearMap.range (latticeMap (K := K) q) := by
  rw [augmentationImage, Submodule.span_le]
  rintro x ⟨σ, y, rfl⟩
  exact ⟨LocalDuality.torusAction F K S σ y - y, by rw [map_sub, latticeMap_torusAction]⟩

variable {q} in
/-- A representative `ȳ` of a torsion class of `Ȳ_+ = Ȳ / I Y` has a positive multiple in
`q_* Y`. -/
theorem exists_pnat_smul_mem_range {y : YbarPlusTor (K := K) q} {ybar : Ylat F K Sbar}
    (hy : YbarPlus.mk q ybar = y.val) :
    ∃ n : ℕ+, ((n : ℕ) : ℤ) • ybar ∈ LinearMap.range (latticeMap (K := K) q) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff y.val).1 y.property
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hmem : (a : ℤ) • ybar ∈ augmentationImage (K := K) q := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    change (a : ℤ) • YbarPlus.mk q ybar = 0
    rw [hy]
    exact ha
  have hr := augmentationImage_le_range q hmem
  refine ⟨⟨(a : ℤ).natAbs, Int.natAbs_pos.2 ha0⟩, ?_⟩
  change (((a : ℤ).natAbs : ℕ) : ℤ) • ybar ∈ _
  rcases Int.natAbs_eq (a : ℤ) with h | h
  · rw [← h]
    exact hr
  · have h' : (((a : ℤ).natAbs : ℕ) : ℤ) = -(a : ℤ) := by rw [h, neg_neg, Int.natAbs_neg]; rfl
    rw [h', neg_smul]
    exact Submodule.neg_mem _ hr

variable {q} in
/-- If `σ` acts on `Y` by the sign `ε σ`, then it acts by `ε σ` on every `ȳ ∈ Ȳ` with a nonzero
multiple in `q_* Y`. -/
theorem torusAction_eq_of_zsmul_mem_range [IsSepClosure F K] (hSbar : IsTorus Sbar.toGrp)
    (ε : (K ≃ₐ[F] K) → ℤ)
    (hε : ∀ σ y, LocalDuality.torusAction F K S σ y = ε σ • y) {n : ℤ} (hn : n ≠ 0)
    {ybar : Ylat F K Sbar} (hmem : n • ybar ∈ LinearMap.range (latticeMap (K := K) q))
    (σ : K ≃ₐ[F] K) :
    LocalDuality.torusAction F K Sbar σ ybar = ε σ • ybar := by
  obtain ⟨l, hl⟩ := hmem
  apply zsmul_cancel_of_isTorus hSbar hn
  rw [← LinearMap.map_smul, ← hl, ← latticeMap_torusAction, hε, LinearMap.map_smul, hl,
    smul_comm]

open Classical in
/-- If `σ` acts on `ȳ` by `1` on a subgroup `N` of index two and by `-1` off it, then the norm
of `ȳ` along `Γ / N` vanishes. -/
theorem sum_quot_torusAction_eq_zero [IsGalois F K] (i : Level F K)
    (hi : ((i.subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)).index = 2)
    {ybar : Ylat F K Sbar}
    (h : ∀ σ, LocalDuality.torusAction F K Sbar σ ybar =
      if σ ∈ ((i.subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) then ybar
        else -ybar) :
    ∑ τ : i.Quot, LocalDuality.torusAction F K Sbar (Quotient.out τ) ybar = 0 := by
  have hcard : Fintype.card i.Quot = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hi
  have : Nontrivial i.Quot := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨g, hg⟩ := exists_ne (1 : i.Quot)
  have huniv : ({g, 1} : Finset i.Quot) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hg, hcard])
  have hmem (τ : i.Quot) :
      Quotient.out τ ∈ ((i.subgroup : OpenNormalSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) ↔
        τ = 1 := by
    rw [← QuotientGroup.eq_one_iff]
    exact iff_of_eq (congrArg (· = 1) (QuotientGroup.out_eq' τ))
  rw [← huniv, Finset.sum_pair hg, h, h, ite_eq_right (by rw [hmem]; exact hg),
    ite_eq_left (by rw [hmem]), neg_add_cancel]

end Torsion

end Langlands.Endoscopy.Rigid
