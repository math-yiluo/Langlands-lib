import Langlands.Endoscopy.Weighted.DiagonalNormalizationAction
import Langlands.Endoscopy.Weighted.DiagonalClosedDegree

/-! # Arithmetic Frobenius on the normalization of a diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard
open scoped ValuativeRel DiagonalPencil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Congruence
variable {N G : Type*} [CommRing N] [Group G] [MulSemiringAction G N]

/-- A lift in the decomposition group of the power map of exponent `c`
on the residue ring. For arithmetic Frobenius, `c` is the residue cardinality
of the point on the quotient. -/
def IsChartFrob (q : Ideal N) (c : ℕ) (g : G) : Prop :=
  g ∈ chartDecomposition q G ∧ ∀ a : N, g • a - a ^ c ∈ q

variable {q : Ideal N} {c : ℕ} {g t : G}

theorem IsChartFrob.mul_inv_mem (hg : IsChartFrob q c g) (ht : IsChartFrob q c t) :
    g * t⁻¹ ∈ q.inertia G := by
  apply Ideal.mem_inertia.mpr
  intro a
  simpa [mul_smul] using sub_mem (hg.2 (t⁻¹ • a)) (ht.2 (t⁻¹ • a))

theorem IsChartFrob.inertia_mul (hg : IsChartFrob q c g) (ht : t ∈ q.inertia G) :
    IsChartFrob q c (t * g) := by
  refine ⟨mul_mem (inertia_le_chartDecomposition q _ ht) hg.1, fun a => ?_⟩
  rw [mul_smul]
  simpa only [sub_add_sub_cancel] using add_mem (Ideal.mem_inertia.mp ht (g • a)) (hg.2 a)

theorem IsChartFrob.residue (hg : IsChartFrob q c g) [q.IsPrime] (a : N) :
    algebraMap N q.ResidueField (g • a) = (algebraMap N q.ResidueField a) ^ c := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  exact Ideal.algebraMap_residueField_eq_zero.mpr (hg.2 a)

theorem IsChartFrob.residue_of_eq (hg : IsChartFrob q c g) [q.IsPrime] {a b : N}
    (h : b = g • a) :
    algebraMap N q.ResidueField b = (algebraMap N q.ResidueField a) ^ c :=
  h.symm ▸ hg.residue a

theorem IsChartFrob.map_mem (hg : IsChartFrob q c g) {A : Type*} [CommRing A]
    (f : A →+* N) {a b : A} (h : g • f a = f b) : f (b - a ^ c) ∈ q := by
  rw [map_sub, map_pow, ← h]
  exact hg.2 _

end Congruence

section Normalization
variable (C : Type*) {A L : Type*} [CommRing C] [CommRing A] [Field L]
    [Algebra C A] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsMaximal]

/-- Cardinality at the image of `q` on the base chart. -/
def baseCard : ℕ := Nat.card (C ⧸ (chartContraction q).under C)

variable [IsDedekindDomain C] [IsDedekindDomain A] [Module.Finite C A]
    (F E : Type*) [Field F] [Field E] [Algebra C F] [IsFractionRing C F]
    [Algebra A E] [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L]
    [Algebra C L] [IsScalarTower C A L] [Algebra F L] [IsScalarTower C F L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L] [FiniteDimensional F L] [IsGalois F L]
    [MulSemiringAction Gal(L/F) (integralClosure A L)]

include E in
theorem exists_normalization_frob (he : ∀ g : Gal(L/F), ∀ a : integralClosure A L,
    ((g • a : integralClosure A L) : L) = g a) (hf : Finite (A ⧸ chartContraction q)) :
    ∃ g : Gal(L/F), IsChartFrob q (baseCard C q) g := by
  let := ((algebraMap A (integralClosure A L)).comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A (integralClosure A L) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C (integralClosure A L) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply C A L, IsScalarTower.algebraMap_apply C A (integralClosure A L),
      ← IsScalarTower.algebraMap_apply A (integralClosure A L) L]
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A E L _
  have : Module.Finite C (integralClosure A L) := Module.Finite.trans A _
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A E L _
  have : SMulDistribClass Gal(L/F) (integralClosure A L) L := by
    refine ⟨fun g a z => ?_⟩
    change g ((a : L) * z) = ((g • a : integralClosure A L) : L) * g z
    rw [he, map_mul]
  have : IsGaloisGroup Gal(L/F) C (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ F L
  have : Finite (A ⧸ q.under A) := hf
  have : Module.Finite (A ⧸ q.under A) (integralClosure A L ⧸ q) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : Finite (integralClosure A L ⧸ q) := Module.finite_of_finite (A ⧸ q.under A)
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant C Gal(L/F) q
  exact ⟨g, hg.mem_stabilizer, hg⟩

end Normalization

namespace FiniteLift
universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "A" => B.twist.P.rationalPatch true
local notation "C" => B.twist.P.deckFixed true
local notation "N" => integralClosure A U.T
variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

theorem exists_chartFrob : ∃ g : Gal(U.T/F), IsChartFrob q (baseCard C q) g := by
  have : IsScalarTower C F U.T := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply C A U.T, IsScalarTower.algebraMap_apply A E U.T,
      IsScalarTower.algebraMap_apply F E U.T, ← IsScalarTower.algebraMap_apply C F E,
      ← IsScalarTower.algebraMap_apply C A E]
  exact exists_normalization_frob C q F E U.baseAction_coe
    (B.twist.P.finite_deck_residue true (chartContraction q))

/-- A choice of arithmetic Frobenius on the normalization over the quotient. -/
def chartFrob : chartDecomposition q Gal(U.T/F) :=
  ⟨(U.exists_chartFrob q).choose, (U.exists_chartFrob q).choose_spec.1⟩

theorem chartFrob_spec : IsChartFrob q (baseCard C q) (U.chartFrob q).val :=
  (U.exists_chartFrob q).choose_spec

theorem deckProj_frob {g : Gal(U.T/F)} (hg : IsChartFrob q (baseCard C q) g) :
    B.twist.P.deckProj true F E U.T g = B.twist.P.deckFrob true (chartContraction q) := by
  symm
  apply B.twist.P.deckFrob_eq
  intro a
  exact hg.map_mem (normalizationMap A U.T) (U.baseAction_chart g a)

theorem reduction_frob {g : Gal(U.T/F)} (hg : IsChartFrob q (baseCard C q) g) (χ : D.X) :
    U.reductionAt q (U.lift.descent.action g χ) = (U.reductionAt q χ) ^
      (Nat.card B.k ^ B.twist.P.closedDegree true (chartContraction q)) := by
  rw [← B.twist.P.closed_card true (chartContraction q)]
  exact hg.residue_of_eq (U.baseAction_vector g χ)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
