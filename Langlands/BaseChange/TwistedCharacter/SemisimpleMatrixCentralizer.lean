import Langlands.BaseChange.TwistedCharacter.CyclicAssociatedCentralizerAlgebras
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # The matrix factors of a semisimple commutant -/

noncomputable section

open Module Polynomial

namespace Langlands.BaseChange

section PolynomialModule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

local notation "C(" a ")" => Subalgebra.centralizer F ({a} : Set (Module.End F V))

/-- Polynomial-linear endomorphisms are the ground-field linear operators
commuting with the action of the polynomial variable. -/
def polynomialEndCentralizerEquiv (a : Module.End F V) :
    Module.End F[X] (AEval' a) ≃ₐ[F] C(a) := by
  let e := AEval.of F V a
  let f (b : Module.End F[X] (AEval' a)) : Module.End F V :=
    e.symm.conjAlgEquiv F (b.restrictScalars F)
  have hf (b : Module.End F[X] (AEval' a)) : f b ∈ C(a) := by
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    ext v
    change a (e.symm (b (e v))) = e.symm (b (e (a v)))
    apply e.injective
    rw [e.apply_symm_apply]
    have hX (w : V) : e (a w) = (X : F[X]) • e w :=
      (AEval.X_smul_of a w).symm
    rw [hX, hX, map_smul, e.apply_symm_apply]
  let g : Module.End F[X] (AEval' a) →ₐ[F] C(a) :=
    { toFun := fun b => ⟨f b, hf b⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun b c => by ext v; rfl
      map_add' := fun b c => by ext v; rfl
      commutes' := fun t => by ext v; rfl }
  refine AlgEquiv.ofBijective g ⟨?_, ?_⟩
  · intro b c h
    exact LinearMap.restrictScalars_injective F
      ((e.symm.conjAlgEquiv F).injective (congrArg Subtype.val h))
  · intro c
    have hc : a * c.val = c.val * a := c.property a (Set.mem_singleton a)
    let b : Module.End F[X] (AEval' a) :=
      LinearMap.ofAEval a (e.toLinearMap.comp c.val) fun v => by
        have hv : a (c.val v) = c.val (a v) := LinearMap.congr_fun hc v
        change e (c.val (a v)) = (X : F[X]) • e (c.val v)
        rw [← hv]
        exact (AEval.X_smul_of a (c.val v)).symm
    exact ⟨b, Subtype.ext (LinearMap.ext fun _ => rfl)⟩

end PolynomialModule

private theorem isField_simpleEnd {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] [IsSimpleModule R W] : IsField (Module.End R W) := by
  classical
  let : Nontrivial W := IsSimpleModule.nontrivial R W
  refine {
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩
    mul_inv_cancel := fun h => ⟨_, mul_inv_cancel₀ h⟩
    mul_comm := ?_ }
  intro f g
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hw (f w)
  change r • w = f w at hr
  have hf (z : W) : f z = r • z := by
    obtain ⟨s, hs⟩ := IsSimpleModule.toSpanSingleton_surjective R hw z
    change s • w = z at hs
    rw [← hs, map_smul, ← hr, smul_comm]
  ext z
  change f (g z) = g (f z)
  rw [hf (g z), hf z, map_smul]

set_option maxHeartbeats 450000 in
/-- The commutant of a semisimple matrix is a finite product of split matrix algebras
over finite field extensions of the ground field. -/
theorem exists_split_matrix_factors {F : Type u} [Field F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι F)
    (ha : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' a)) :
    ∃ (r : ℕ) (K : Fin r → Type (max u v)) (d : Fin r → ℕ)
      (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra F (K i))
      (_ : ∀ i, FiniteDimensional F (K i)), (∀ i, NeZero (d i)) ∧
      Nonempty (Subalgebra.centralizer F {a} ≃ₐ[F] ∀ i, Matrix (Fin (d i)) (Fin (d i)) (K i)) := by
  classical
  let b : Module.End F (ι → F) := Matrix.toLinAlgEquiv' a
  let : IsSemisimpleModule F[X] (AEval' b) := ha
  obtain ⟨r, W, d, hW, hd, ⟨e⟩⟩ :=
    IsSemisimpleModule.exists_end_algEquiv_pi_matrix_end F F[X] (AEval' b)
  let matrixEquiv : Subalgebra.centralizer F {a} ≃ₐ[F] Subalgebra.centralizer F {b} :=
    elementCentralizerCongr Matrix.toLinAlgEquiv' a
  let polynomialEquiv := polynomialEndCentralizerEquiv (F := F) (V := ι → F) b
  let commutantEquiv := (matrixEquiv.trans polynomialEquiv.symm).trans e
  let : Module.Finite F (∀ i, Matrix (Fin (d i)) (Fin (d i)) (Module.End F[X] (W i))) :=
    Module.Finite.equiv commutantEquiv.toLinearEquiv
  have hK (i : Fin r) : Module.Finite F (Module.End F[X] (W i)) := by
    let l := Matrix.entryLinearMap F (Module.End F[X] (W i)) 0 0 ∘ₗ
      LinearMap.proj (φ := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (Module.End F[X] (W j))) i
    refine Module.Finite.of_surjective l fun z => ?_
    let M : Matrix (Fin (d i)) (Fin (d i)) (Module.End F[X] (W i)) := fun _ _ => z
    let N : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (Module.End F[X] (W j)) :=
      Pi.single i M
    have hN : N i = M := Pi.single_eq_same
      (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (Module.End F[X] (W j))) i M
    refine ⟨N, ?_⟩
    change (N i) 0 0 = z
    rw [hN]
  exact ⟨r, fun i => Module.End F[X] (W i), d,
    fun i => (isField_simpleEnd (W := W i)).toField, fun _ => inferInstance, hK, hd,
    ⟨commutantEquiv⟩⟩

end Langlands.BaseChange
