import Langlands.AlgebraicGeometry.UniformLangWeilProof
import Langlands.AlgebraicGeometry.LangWeil.Slicing.Bridges
import Langlands.AlgebraicGeometry.LangWeil.Slicing.Dimension
import Langlands.AlgebraicGeometry.Modules.SerreVanishing.Dimension
import WeilConjectures.FieldTheory.AlgClosedFiniteTypeTensorDomain
import WeilConjectures.ZetaSeries
import Mathlib.RingTheory.FiniteStability

/-! # Finite field points of a geometrically integral affine variety -/

noncomputable section
set_option autoImplicit false

open TensorProduct
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.LangWeil

namespace Langlands.Ngo.Counting

universe u

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]

/-- A uniform estimate for the numbers of homomorphisms to finite extensions. -/
def AffinePointEstimate (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] : Prop :=
  ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (L : Type u) [Field L] [Finite L] [Algebra k L],
    |(Nat.card (A →ₐ[k] L) : ℝ) - (Nat.card L : ℝ) ^ e| ≤
        C * (Nat.card L : ℝ) ^ ((e : ℝ) - 1 / 2)

variable (Ω : Type u) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
  [Algebra.FiniteType k A] [IsDomain (Ω ⊗[k] A)]

include Ω in
/-- Testing the domain condition at one algebraic closure suffices. -/
theorem isDomain_of_geometric_domain (L : Type u) [Field L] [Algebra k L] :
    IsDomain (L ⊗[k] A) := by
  let E := AlgebraicClosure L
  let j : Ω →ₐ[k] E := IsAlgClosed.lift
  let : Algebra Ω E := j.toAlgebra
  have : IsScalarTower k Ω E := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have : IsDomain (E ⊗[Ω] (Ω ⊗[k] A)) :=
    IsAlgClosed.isDomain_tensorProduct_of_finiteType Ω E (Ω ⊗[k] A)
  have : IsDomain (E ⊗[k] A) :=
    (Algebra.TensorProduct.cancelBaseChange k Ω E E A).toRingEquiv.isDomain_iff.mp inferInstance
  let i := IsScalarTower.toAlgHom k L E
  let f : L ⊗[k] A →ₐ[k] E ⊗[k] A := Algebra.TensorProduct.map i (.id k A)
  have hi : Function.Injective f := Module.Flat.rTensor_preserves_injective_linearMap
    (M := A) i.toLinearMap i.injective
  exact hi.isDomain f.toRingHom

private theorem exists_dimension (L : Type u) [Field L] (B : Type u) [CommRing B]
    [Algebra L B] [Algebra.FiniteType L B] [IsDomain B] : ∃ n : ℕ, ringKrullDim B = n := by
  obtain ⟨n, hn⟩ := Modules.SerreVanishing.exists_ringKrullDim_le L B
  have hb : ringKrullDim B ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (by simp) ringKrullDim_nonneg_of_nontrivial)
  have ht : ringKrullDim B ≠ ⊤ :=
    (lt_of_le_of_lt hn (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))).ne
  cases h : ringKrullDim B using WithBot.recBotCoe with
  | bot => contradiction
  | coe d =>
    cases d using ENat.recTopCoe with
    | top => exact (ht h).elim
    | coe d => exact ⟨d, rfl⟩

include Ω in
/-- Specialize the family estimate over the spectrum of a finite field. -/
theorem affinePointEstimate [Finite k] : AffinePointEstimate k A := by
  have hg (L : Type u) [Field L] [Algebra k L] : (nilradical (L ⊗[k] A)).IsPrime := by
    have := isDomain_of_geometric_domain k A Ω L
    rw [nilradical_eq_zero]
    exact Ideal.isPrime_bot
  let p : PrimeSpectrum k := default
  have : IsDomain (p.asIdeal.Fiber A) := isDomain_of_geometric_domain k A Ω p.asIdeal.ResidueField
  obtain ⟨d, hd⟩ := exists_dimension p.asIdeal.ResidueField (p.asIdeal.Fiber A)
  have : Algebra.FiniteType ℤ k := by
    classical
    let := Fintype.ofFinite k
    exact ⟨Finset.univ, by simp⟩
  refine ⟨d, Slicing.langWeil_ring (familyLangWeilOfPlaneCurve planeCurveHasseWeil d)
    k A hg (fun q => ?_)⟩
  rw [Subsingleton.elim q p]
  exact Slicing.hasPureRingDimension_of_isPrime_nilradical (hg p.asIdeal.ResidueField) hd

variable {k A}

omit [Algebra.FiniteType k A] in
/-- The main term strictly dominates the error for all sufficiently large fields. -/
theorem AffinePointEstimate.exists_bound (h : AffinePointEstimate k A) :
    ∃ N : ℕ, ∀ (L : Type u) [Field L] [Finite L] [Algebra k L], N ≤ Nat.card L →
      Nonempty (A →ₐ[k] L) := by
  obtain ⟨e, C, hC, he⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  refine ⟨N, fun L _ _ _ hL => ?_⟩
  have hq : 0 < (Nat.card L : ℝ) := by exact_mod_cast Nat.card_pos
  have hc : C < Real.sqrt (Nat.card L) :=
    Real.lt_sqrt_of_sq_lt (hN.trans_le (by exact_mod_cast hL))
  have herr : C * (Nat.card L : ℝ) ^ ((e : ℝ) - 1 / 2) < (Nat.card L : ℝ) ^ e := by
    rw [Real.rpow_sub hq, Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
      div_lt_iff₀ (hC.trans hc), mul_comm C]
    exact mul_lt_mul_of_pos_left hc (pow_pos hq _)
  have hp := (abs_lt.mp ((he L).trans_lt herr)).1
  apply (Nat.card_pos_iff.mp _).1
  have : (0 : ℝ) < (Nat.card (A →ₐ[k] L) : ℝ) := by linarith
  exact_mod_cast this

omit [Algebra.FiniteType k A] in
/-- One may prescribe the extension degree to be one modulo any positive integer. -/
theorem AffinePointEstimate.exists_point [Finite k] (h : AffinePointEstimate k A)
    (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, Nonempty (A →ₐ[k] FiniteField.galoisExtension k (d * m + 1)) := by
  obtain ⟨N, hN⟩ := h.exists_bound
  have : Finite (FiniteField.galoisExtension k (d*N+1)) := Module.finite_of_finite k
  refine ⟨N, hN _ ?_⟩
  rw [FiniteField.nat_card_galoisExtension _ _ (Nat.succ_ne_zero _)]
  exact (Nat.le_succ_of_le (Nat.le_mul_of_pos_left N hd)).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left Finite.one_lt_card _))

end Langlands.Ngo.Counting
