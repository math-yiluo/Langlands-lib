import Langlands.Endoscopy.Weighted.DiagonalLiftFrobenius
import Langlands.Galois.FiniteField.ComparisonProof

/-! # Generation of the decomposition group by inertia and arithmetic Frobenius -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Langlands.Galois.FiniteField
open scoped ValuativeRel DiagonalPencil Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Generation
variable {N G : Type*} [CommRing N] [Group G] [MulSemiringAction G N]

/-- In the decomposition group, each element is an inertia element times a
nonnegative power of `t`. -/
def GeneratesModuloInertia (q : Ideal N) (t : G) : Prop :=
  t ∈ chartDecomposition q G ∧ ∀ g ∈ chartDecomposition q G,
    ∃ j : ℕ, g * (t ^ j)⁻¹ ∈ q.inertia G

variable {q : Ideal N} {t : G}

theorem GeneratesModuloInertia.factor (h : GeneratesModuloInertia q t) {g : G}
    (hg : g ∈ chartDecomposition q G) : ∃ s ∈ q.inertia G, ∃ j : ℕ, g = s * t ^ j := by
  obtain ⟨j, hj⟩ := h.2 g hg
  exact ⟨_, hj, j, (inv_mul_cancel_right _ _).symm⟩

theorem GeneratesModuloInertia.le_iff (h : GeneratesModuloInertia q t) (H : Subgroup G) :
    chartDecomposition q G ≤ H ↔ q.inertia G ≤ H ∧ t ∈ H := by
  refine ⟨fun he => ⟨(inertia_le_chartDecomposition q G).trans he, he h.1⟩, ?_⟩
  rintro ⟨hi, ht⟩ g hg
  obtain ⟨s, hs, j, rfl⟩ := h.factor hg
  exact H.mul_mem (hi hs) (H.pow_mem ht j)

attribute [local instance] Ideal.Quotient.field in
theorem IsChartFrob.generates (C : Type*) [CommRing C] [Algebra C N] [Algebra.IsIntegral C N]
    [SMulCommClass G C N] [q.IsMaximal] [Finite (N ⧸ q)]
    (ht : IsChartFrob q (Nat.card (C ⧸ q.under C)) t) : GeneratesModuloInertia q t := by
  let p := q.under C
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
  have : Finite (C ⧸ p) := Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let φ := Ideal.Quotient.stabilizerHom q p G
  let f : MulAction.stabilizer G q := ⟨t, ht.1⟩
  have hf : φ f = arithmetic (C ⧸ p) (N ⧸ q) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [arithmetic_apply, ← map_pow]
    exact Ideal.Quotient.eq.mpr (ht.2 a)
  refine ⟨ht.1, fun g hg => ?_⟩
  let s : MulAction.stabilizer G q := ⟨g, hg⟩
  obtain ⟨j, hj⟩ := arithmetic_generates (C ⧸ p) (N ⧸ q) (φ s)
  refine ⟨j.val, ?_⟩
  change ↑(s * (f ^ j.val)⁻¹) ∈ q.inertia G
  rw [Ideal.coe_mem_inertia, ← Ideal.Quotient.ker_stabilizerHom q p G, MonoidHom.mem_ker]
  change φ (s * (f ^ j.val)⁻¹) = 1
  rw [map_mul, map_inv, map_pow, hf, hj, mul_inv_cancel]

end Generation

section Normalization
variable (C : Type*) {A L : Type*} [CommRing C] [CommRing A] [Field L]
    [Algebra C A] [Algebra A L] [Module.Finite C A] [IsDedekindDomain A]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsMaximal] (E : Type*) [Field E] [Algebra A E] [IsFractionRing A E]
    [Algebra E L] [IsScalarTower A E L] [FiniteDimensional E L] [Algebra.IsSeparable E L]
    {G : Type*} [Group G] [MulSemiringAction G (integralClosure A L)]

include E in
theorem generates_normalization (he : ∀ (g : G) (c : C),
    g • normalizationMap A L (algebraMap C A c) = normalizationMap A L (algebraMap C A c))
    (hf : Finite (A ⧸ chartContraction q)) {t : G} (ht : IsChartFrob q (baseCard C q) t) :
    GeneratesModuloInertia q t := by
  let := ((algebraMap A (integralClosure A L)).comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A (integralClosure A L) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A E L _
  have : Module.Finite C (integralClosure A L) := Module.Finite.trans A _
  have : Finite (A ⧸ q.under A) := hf
  have : Module.Finite (A ⧸ q.under A) (integralClosure A L ⧸ q) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : Finite (integralClosure A L ⧸ q) := Module.finite_of_finite (A ⧸ q.under A)
  have : SMulCommClass G C (integralClosure A L) := by
    refine ⟨fun g c a => ?_⟩
    have e : g • algebraMap C (integralClosure A L) c = algebraMap C _ c := he g c
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', e]
  exact IsChartFrob.generates C ht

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

theorem frob_generates {t : Gal(U.T/F)} (ht : IsChartFrob q (baseCard C q) t) :
    GeneratesModuloInertia q t := by
  refine generates_normalization C q E ?_ (B.twist.P.finite_deck_residue true (chartContraction q)) ht
  intro g c
  rw [U.baseAction_chart, smul_algebraMap]

theorem chartFrob_generates : GeneratesModuloInertia q (U.chartFrob q).val :=
  U.frob_generates q (U.chartFrob_spec q)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
