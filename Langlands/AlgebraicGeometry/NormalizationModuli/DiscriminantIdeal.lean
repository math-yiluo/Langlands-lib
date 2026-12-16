import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Tactic.Algebraize

/-! # Discriminants on finite free charts -/

open Module Algebra CategoryTheory
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {R B : Type*} [CommRing R] [CommRing B]

/-- `d` is the determinant of the trace pairing in some finite basis for `f`. -/
def IsBasisDiscriminant (f : R →+* B) (d : R) : Prop :=
  let := f.toAlgebra
  ∃ n : ℕ, ∃ b : Basis (Fin n) R B, discr R b = d

section Algebra

variable [Algebra R B] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isBasisDiscriminant (b : Basis ι R B) :
    IsBasisDiscriminant (algebraMap R B) (discr R b) := by
  rw [IsBasisDiscriminant, toAlgebra_algebraMap]
  refine ⟨_, b.reindex (Fintype.equivFin ι), ?_⟩
  rw [Basis.coe_reindex, discr_reindex]

theorem exists_isBasisDiscriminant (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Free R B] : ∃ d : R, IsBasisDiscriminant (algebraMap R B) d := by
  classical
  exact ⟨_, isBasisDiscriminant (Free.chooseBasis R B)⟩

theorem IsBasisDiscriminant.basis {d : R} (h : IsBasisDiscriminant (algebraMap R B) d) :
    ∃ n : ℕ, ∃ b : Basis (Fin n) R B, discr R b = d := by
  rwa [IsBasisDiscriminant, toAlgebra_algebraMap] at h

theorem span_discr_eq (b : Basis ι R B) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Basis κ R B) : Ideal.span {discr R b} = Ideal.span {discr R c} := by
  cases subsingleton_or_nontrivial R with
  | inl h => rw [Subsingleton.elim (discr R b) (discr R c)]
  | inr h =>
    let b' := b.reindex (b.indexEquiv c)
    have hb : discr R b' = discr R b := by
      unfold b'
      rw [Basis.coe_reindex, discr_reindex]
    have hmat := discr_of_matrix_vecMul c (c.toMatrix b')
    rw [Basis.toMatrix_map_vecMul] at hmat
    have hu : IsUnit (c.toMatrix b').det := by
      rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b' c]
      exact LinearEquiv.isUnit_det (LinearEquiv.refl R B) b' c
    rw [← hb, hmat, Ideal.span_singleton_mul_left_unit (hu.pow 2)]

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Discriminants in the scalar-extended basis are images of discriminants. -/
theorem discr_baseChange (b : Basis ι R B) :
    discr S (b.baseChange S) = algebraMap R S (discr R b) := by
  let : Free R B := Free.of_basis b
  let : Module.Finite R B := Module.Finite.of_basis b
  rw [discr_def, discr_def, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, traceMatrix_apply, traceMatrix_apply, traceForm_apply,
    traceForm_apply, Basis.baseChange_apply, Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, trace_apply, trace_apply,
    ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]

theorem IsBasisDiscriminant.baseChange {d : R} (h : IsBasisDiscriminant (algebraMap R B) d) :
    IsBasisDiscriminant (algebraMap S (S ⊗[R] B)) (algebraMap R S d) := by
  obtain ⟨n, b, rfl⟩ := h.basis
  rw [← discr_baseChange S b]
  exact isBasisDiscriminant _

theorem IsBasisDiscriminant.map_equiv {d : R} (h : IsBasisDiscriminant (algebraMap R B) d)
    {C : Type*} [CommRing C] [Algebra R C] (e : B ≃ₐ[R] C) :
    IsBasisDiscriminant (algebraMap R C) d := by
  obtain ⟨n, b, rfl⟩ := h.basis
  rw [discr_eq_discr_of_algEquiv _ e]
  exact isBasisDiscriminant (b.map e.toLinearEquiv)

end Algebra

variable {f : R →+* B} {d d' : R}

theorem IsBasisDiscriminant.span_eq (h : IsBasisDiscriminant f d)
    (h' : IsBasisDiscriminant f d') : Ideal.span {d} = Ideal.span {d'} := by
  let := f.toAlgebra
  obtain ⟨_, b, rfl⟩ := h
  obtain ⟨_, c, rfl⟩ := h'
  exact span_discr_eq b c

universe u

theorem IsBasisDiscriminant.pushout {R B R' B' : CommRingCat.{u}}
    {f : R ⟶ B} {g : R ⟶ R'} {a : B ⟶ B'} {b : R' ⟶ B'}
    {d : R} (h : IsBasisDiscriminant f.hom d) (sq : CategoryTheory.IsPushout f g a b) :
    IsBasisDiscriminant b.hom (g.hom d) := by
  algebraize [f.hom, g.hom, a.hom, b.hom, a.hom.comp f.hom]
  let : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  let : Algebra.IsPushout R R' B B' := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  change IsBasisDiscriminant (algebraMap R B) d at h
  exact (h.baseChange R').map_equiv (Algebra.IsPushout.equiv R R' B B')

/-- The coordinate idempotents of a split algebra are an orthonormal basis
for the trace pairing. -/
theorem discr_basisFun (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    discr R (Pi.basisFun R ι) = 1 := by
  have tr (x : ι → R) : trace R (ι → R) x = ∑ i, x i := by
    rw [trace_eq_matrix_trace (Pi.basisFun R ι), Matrix.trace]
    simp [Matrix.diag_apply, leftMulMatrix_eq_repr_mul, Pi.basisFun_apply]
  have hm : traceMatrix R (Pi.basisFun R ι) = 1 := by
    ext i j
    rw [traceMatrix_apply, traceForm_apply, tr, Matrix.one_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [discr_def, hm, Matrix.det_one]

theorem IsBasisDiscriminant.isUnit_of_isSepClosed {K : Type*} [Field K] [IsSepClosed K]
    [Algebra K B] [Algebra.Etale K B] {x : K} (h : IsBasisDiscriminant (algebraMap K B) x) :
    IsUnit x := by
  classical
  let : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  let : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let := Fintype.ofFinite (PrimeSpectrum B)
  have h' := h.map_equiv (Algebra.FormallyEtale.equivPiOfIsSepClosed K B)
  rw [← Ideal.span_singleton_eq_top, h'.span_eq (isBasisDiscriminant (Pi.basisFun K _)),
    discr_basisFun, Ideal.span_singleton_one]

/-- Étaleness forces every basis discriminant to be a unit, over arbitrary
commutative rings. -/
theorem IsBasisDiscriminant.isUnit (h : IsBasisDiscriminant f d) (hf : f.Etale) : IsUnit d := by
  algebraize [f]
  change IsBasisDiscriminant (algebraMap R B) d at h
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨m, hm, hdm⟩ := Ideal.exists_le_maximal (Ideal.span {d}) hn
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  let := ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m)).toAlgebra
  have hu := (h.baseChange K).isUnit_of_isSepClosed
  have he : algebraMap R K d = 0 := by
    change algebraMap (R ⧸ m) K (Ideal.Quotient.mk m d) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hdm (Ideal.subset_span (Set.mem_singleton d))), map_zero]
  exact hu.ne_zero he

end Langlands.AlgebraicGeometry.NormalizationModuli
