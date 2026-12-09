import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Equalizer

/-! # The dimension of a space of intertwiners -/

noncomputable section

open Module Polynomial
open scoped TensorProduct

namespace Langlands.AbelianVariety

section BaseChange

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
variable [Module R V] [Module R W]

private def intertwiningDifference (a : End R V) (b : End R W) : End R (V →ₗ[R] W) :=
  LinearMap.llcomp R V W W b - LinearMap.lcomp R W a

/-- Linear maps intertwining a pair of endomorphisms. -/
def linearIntertwiners (a : End R V) (b : End R W) : Submodule R (V →ₗ[R] W) :=
  (intertwiningDifference a b).ker

theorem mem_linearIntertwiners_iff {a : End R V} {b : End R W} {f : V →ₗ[R] W} :
    f ∈ linearIntertwiners a b ↔ ∀ x, f (a x) = b (f x) := by
  change b.comp f - f.comp a = 0 ↔ _
  rw [sub_eq_zero, LinearMap.ext_iff]
  exact forall_congr' fun x ↦ eq_comm

variable (S : Type*) [CommRing S] [Algebra R S]

private def extendLinearMaps : S ⊗[R] (V →ₗ[R] W) →ₗ[S]
    (S ⊗[R] V) →ₗ[S] (S ⊗[R] W) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ s • LinearMap.baseChangeHom R S V W
      map_add' := fun s t ↦ add_smul s t _
      map_smul' := fun s t ↦ mul_smul s t _ }

private theorem extendLinearMaps_tmul (s : S) (f : V →ₗ[R] W) :
    extendLinearMaps S (s ⊗ₜ[R] f) = s • f.baseChange S :=
  TensorProduct.AlgebraTensorModule.lift_tmul _ _ _

variable [Free R V] [Free R W] [Module.Finite R V] [Module.Finite R W]

/-- Scalar extension commutes with the space of linear maps between finite free modules. -/
def extendLinearMapsEquiv : S ⊗[R] (V →ₗ[R] W) ≃ₗ[S] (S ⊗[R] V) →ₗ[S] (S ⊗[R] W) := by
  classical
  let v := Free.chooseBasis R V
  let w := Free.chooseBasis R W
  let c := (v.linearMap w).baseChange S
  let d := (v.baseChange S).linearMap (w.baseChange S)
  let e := c.equiv d (Equiv.refl _)
  have he : e.toLinearMap = extendLinearMaps S := by
    apply c.ext
    intro ij
    change e (c ij) = extendLinearMaps S (c ij)
    rw [Basis.equiv_apply, Basis.baseChange_apply, extendLinearMaps_tmul, one_smul]
    apply (v.baseChange S).ext
    intro j
    change (v.baseChange S).linearMap (w.baseChange S) ij ((v.baseChange S) j) =
      ((v.linearMap w) ij).baseChange S ((v.baseChange S) j)
    rw [Basis.linearMap_apply_apply, Basis.baseChange_apply _ v, LinearMap.baseChange_tmul,
      Basis.linearMap_apply_apply]
    split <;> simp [Basis.baseChange_apply]
  exact LinearEquiv.ofBijective (extendLinearMaps S) (he ▸ e.bijective)

@[simp]
theorem extendLinearMapsEquiv_tmul (s : S) (f : V →ₗ[R] W) :
    extendLinearMapsEquiv S (s ⊗ₜ[R] f) = s • f.baseChange S :=
  extendLinearMaps_tmul S s f

/-- Intertwining linear maps commute with a flat extension of scalars. -/
def extendLinearIntertwiners [Flat R S] (a : End R V) (b : End R W) :
    S ⊗[R] linearIntertwiners a b ≃ₗ[S]
      linearIntertwiners (a.baseChange S) (b.baseChange S) := by
  let d := intertwiningDifference a b
  let d' := intertwiningDifference (a.baseChange S) (b.baseChange S)
  let e := extendLinearMapsEquiv (R := R) (V := V) (W := W) S
  have h : e.toLinearMap.comp (d.baseChange S) = d'.comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s f
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      e, extendLinearMapsEquiv_tmul, map_smul]
    congr 1
    change (b.comp f - f.comp a).baseChange S =
      (b.baseChange S).comp (f.baseChange S) - (f.baseChange S).comp (a.baseChange S)
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  have h_apply (x : S ⊗[R] (V →ₗ[R] W)) : e (d.baseChange S x) = d' (e x) :=
    DFunLike.congr_fun h x
  refine (d.tensorKerEquiv S S).trans (e.ofSubmodules _ _ ?_)
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    change d' (e z) = 0
    rw [← h_apply, show d.baseChange S z = 0 from hz, map_zero]
  · intro hf
    refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
    change d.baseChange S (e.symm f) = 0
    apply e.injective
    rw [h_apply, e.apply_symm_apply, map_zero]
    exact hf

end BaseChange

section Field

variable {F : Type*} [Field F] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
variable [Module F V] [Module F W] [Module.Finite F V] [Module.Finite F W]

private theorem exists_eigenbasis [IsAlgClosed F] (a : End F V) (ha : a.IsSemisimple) :
    ∃ (v : Basis (Fin (finrank F V)) F V) (α : Fin (finrank F V) → F),
      ∀ i, a (v i) = α i • v i := by
  classical
  have h : DirectSum.IsInternal a.eigenspace :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨a.eigenspaces_iSupIndep, ha.iSup_eigenspace_eq_top⟩
  let c := h.collectedBasis fun μ ↦ Free.chooseBasis F (a.eigenspace μ)
  have := Finite.finite_basis c
  let := Fintype.ofFinite (Σ μ : F, Free.ChooseBasisIndex F (a.eigenspace μ))
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis c).symm
  refine ⟨c.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
  rw [Basis.reindex_apply]
  exact End.mem_eigenspace_iff.mp (h.collectedBasis_mem _ _)

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Module.Finite F V] in
private theorem toMatrix_eq_diagonal_of_eigenbasis (a : End F V) (v : Basis I F V)
    (α : I → F) (ha : ∀ i, a (v i) = α i • v i) :
    a.toMatrix v v = Matrix.diagonal α := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, ha, Basis.repr_self]
  · simp [LinearMap.toMatrix_apply, ha, Basis.repr_self, hij]

private theorem charpoly_roots_of_eigenbasis (a : End F V) (v : Basis I F V)
    (α : I → F) (ha : ∀ i, a (v i) = α i • v i) :
    a.charpoly.roots = (Finset.univ : Finset I).val.map α := by
  rw [← a.charpoly_toMatrix v, toMatrix_eq_diagonal_of_eigenbasis a v α ha,
    Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Multiset.bind_singleton]
  · exact (Polynomial.monic_prod_X_sub_C α Finset.univ).ne_zero

omit [Module.Finite F V] [Module.Finite F W] [DecidableEq J] in
private theorem intertwiningDifference_eigenbasis (a : End F V) (b : End F W)
    (v : Basis I F V) (w : Basis J F W) (α : I → F) (β : J → F)
    (ha : ∀ i, a (v i) = α i • v i) (hb : ∀ j, b (w j) = β j • w j)
    (ij : J × I) :
    intertwiningDifference a b (v.linearMap w ij) =
      (β ij.1 - α ij.2) • v.linearMap w ij := by
  apply v.ext
  intro i
  simp only [intertwiningDifference, LinearMap.sub_apply, LinearMap.llcomp_apply,
    LinearMap.lcomp_apply, LinearMap.smul_apply, ha, map_smul, Basis.linearMap_apply_apply]
  split
  · rename_i h
    subst i
    rw [hb, sub_smul]
  · simp

private theorem multisetProduct_map {X Y X' Y' : Type*} (p : X → X') (q : Y → Y')
    (s : Multiset X) (t : Multiset Y) :
    (s.map p) ×ˢ (t.map q) = (s ×ˢ t).map (Prod.map p q) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp [Multiset.cons_product, ih, Multiset.map_map]

/-- The number of ordered pairs of equal roots, counted with their multiplicities. -/
def matchingRootPairs (p q : F[X]) : ℕ := by
  classical
  exact ((p.roots ×ˢ q.roots).filter fun z ↦ z.1 = z.2).card

/-- Over an algebraically closed field, the dimension of semisimple intertwiners counts
pairs of equal characteristic roots, with multiplicity. -/
theorem finrank_linearIntertwiners_eq_matchingRootPairs [IsAlgClosed F]
    (a : End F V) (b : End F W) (ha : a.IsSemisimple) (hb : b.IsSemisimple) :
    finrank F (linearIntertwiners a b) = matchingRootPairs b.charpoly a.charpoly := by
  classical
  obtain ⟨v, α, hα⟩ := exists_eigenbasis a ha
  obtain ⟨w, β, hβ⟩ := exists_eigenbasis b hb
  let d := intertwiningDifference a b
  let c := v.linearMap w
  let γ := fun ij : Fin (finrank F W) × Fin (finrank F V) ↦ β ij.1 - α ij.2
  have hγ : ∀ ij, d (c ij) = γ ij • c ij :=
    intertwiningDifference_eigenbasis a b v w α β hα hβ
  have hd : d = (Matrix.diagonal γ).toLin c c := by
    rw [← toMatrix_eq_diagonal_of_eigenbasis d c γ hγ, Matrix.toLin_toMatrix]
  have hdim : finrank F (linearIntertwiners a b) = d.charpoly.rootMultiplicity 0 := by
    change finrank F d.ker = _
    rw [← End.eigenspace_zero, hd, ← Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace,
      LinearMap.finrank_maxGenEigenspace_eq]
  rw [hdim, ← Polynomial.count_roots, charpoly_roots_of_eigenbasis d c γ hγ,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  unfold matchingRootPairs
  rw [charpoly_roots_of_eigenbasis a v α hα, charpoly_roots_of_eigenbasis b w β hβ,
    multisetProduct_map, ← Finset.product_val, Finset.univ_product_univ,
    Multiset.filter_map, Multiset.card_map]
  simp [γ, eq_comm (a := (0 : F)), sub_eq_zero]

/-- Embedding a field with split characteristic polynomials preserves matching root pairs. -/
private theorem matchingRootPairs_map {K : Type*} [Field K] (i : F →+* K)
    {p q : F[X]} (hp : p.Splits) (hq : q.Splits) :
    matchingRootPairs (p.map i) (q.map i) = matchingRootPairs p q := by
  classical
  simp only [matchingRootPairs, hp.roots_map_of_injective i.injective,
    hq.roots_map_of_injective i.injective, multisetProduct_map, Multiset.filter_map,
    Multiset.card_map, Function.comp_apply, Prod.map_fst, Prod.map_snd, i.injective.eq_iff]

variable [CharZero F]

private theorem isSemisimple_baseChange (K : Type*) [Field K] [Algebra F K]
    (a : End F V) (ha : a.IsSemisimple) : End.IsSemisimple (a.baseChange K) := by
  have hs : (minpoly F a).Separable :=
    PerfectField.separable_iff_squarefree.mpr ha.minpoly_squarefree
  refine End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (minpoly F a).map (algebraMap F K)) hs.map.squarefree ?_
  let e := End.baseChangeHom F K V
  change aeval (e a) ((minpoly F a).map (algebraMap F K)) = 0
  rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq F K _).symm,
    Polynomial.aeval_algHom_apply e, minpoly.aeval, map_zero]

private theorem matchingRootPairs_map_rat (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (p q : ℚ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    matchingRootPairs (q.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) =
      matchingRootPairs (q.map (algebraMap ℚ (p * q).SplittingField))
        (p.map (algebraMap ℚ (p * q).SplittingField)) := by
  let L := (p * q).SplittingField
  let i : L →ₐ[ℚ] K := SplittingField.lift (p * q) (IsAlgClosed.splits _)
  let j : ℚ →+* L := algebraMap ℚ L
  have hsplit : ((p * q).map j).Splits := SplittingField.splits (p * q)
  have hne : (p * q).map j ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).mpr (mul_ne_zero hp hq)
  have hsp : (p.map j).Splits :=
    hsplit.of_dvd hne (map_dvd (Polynomial.mapRingHom j) (dvd_mul_right p q))
  have hsq : (q.map j).Splits :=
    hsplit.of_dvd hne (map_dvd (Polynomial.mapRingHom j) (dvd_mul_left q p))
  simpa only [Polynomial.map_map, RingHom.ext_rat (i.toRingHom.comp j) (algebraMap ℚ K)]
    using matchingRootPairs_map i.toRingHom hsq hsp

private theorem charpoly_baseChange_rat {K : Type*} [Field K] [CharZero K] [Algebra F K]
    (a : End F V) (p : ℚ[X]) (hp : a.charpoly = p.map (algebraMap ℚ F)) :
    (a.baseChange K).charpoly = p.map (algebraMap ℚ K) := by
  rw [LinearMap.charpoly_baseChange, hp, Polynomial.map_map,
    RingHom.ext_rat ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)]

private theorem finrank_linearIntertwiners_eq_of_rational_charpoly
    (a : End F V) (b : End F W) (ha : a.IsSemisimple) (hb : b.IsSemisimple)
    (p q : ℚ[X]) (hp : a.charpoly = p.map (algebraMap ℚ F))
    (hq : b.charpoly = q.map (algebraMap ℚ F)) :
    finrank F (linearIntertwiners a b) =
      matchingRootPairs (q.map (algebraMap ℚ (p * q).SplittingField))
        (p.map (algebraMap ℚ (p * q).SplittingField)) := by
  let K := AlgebraicClosure F
  calc
    finrank F (linearIntertwiners a b) =
        finrank K (linearIntertwiners (a.baseChange K) (b.baseChange K)) := by
      rw [← (extendLinearIntertwiners K a b).finrank_eq, Module.finrank_baseChange]
    _ = matchingRootPairs (q.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
      rw [finrank_linearIntertwiners_eq_matchingRootPairs _ _
        (isSemisimple_baseChange K a ha) (isSemisimple_baseChange K b hb),
        charpoly_baseChange_rat b q hq, charpoly_baseChange_rat a p hp]
    _ = _ := matchingRootPairs_map_rat K p q
      (fun h ↦ (LinearMap.charpoly_monic a).ne_zero (by simp [hp, h]))
      (fun h ↦ (LinearMap.charpoly_monic b).ne_zero (by simp [hq, h]))

/-- In characteristic zero, the dimension of semisimple intertwiners depends only on
the two rational characteristic polynomials. -/
theorem finrank_linearIntertwiners_eq_of_charpoly {K : Type*} [Field K] [CharZero K]
    {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module K V'] [Module K W']
    [Module.Finite K V'] [Module.Finite K W']
    (a : End F V) (b : End F W) (a' : End K V') (b' : End K W')
    (ha : a.IsSemisimple) (hb : b.IsSemisimple) (ha' : a'.IsSemisimple) (hb' : b'.IsSemisimple)
    (p q : ℚ[X]) (hp : a.charpoly = p.map (algebraMap ℚ F))
    (hq : b.charpoly = q.map (algebraMap ℚ F)) (hp' : a'.charpoly = p.map (algebraMap ℚ K))
    (hq' : b'.charpoly = q.map (algebraMap ℚ K)) :
    finrank F (linearIntertwiners a b) = finrank K (linearIntertwiners a' b') := by
  rw [finrank_linearIntertwiners_eq_of_rational_charpoly a b ha hb p q hp hq,
    finrank_linearIntertwiners_eq_of_rational_charpoly a' b' ha' hb' p q hp' hq']

end Field

end Langlands.AbelianVariety
