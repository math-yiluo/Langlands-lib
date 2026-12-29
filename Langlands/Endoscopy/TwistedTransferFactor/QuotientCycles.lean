import Langlands.Endoscopy.Principal.TorusComplex
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Cycle and boundary tests before passage to the relative quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Principal
universe u v w

/-- A quotient on points with an action induced by the given group action. -/
structure StableQuotient (Γ : Type u) (A : Type v) [Group Γ] [CommGroup A]
    [MulDistribMulAction Γ A] where
  N : Subgroup A
  stable : ∀ σ : Γ, ∀ x ∈ N, σ • x ∈ N

namespace StableQuotient
variable {Γ : Type u} {A : Type v} {B : Type w} [Group Γ] [CommGroup A] [CommGroup B]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]

abbrev Q (P : StableQuotient Γ A) := A ⧸ P.N
abbrev proj (P : StableQuotient Γ A) : A →* P.Q := QuotientGroup.mk' P.N

private def move (P : StableQuotient Γ A) (σ : Γ) : P.Q →* P.Q :=
  QuotientGroup.map P.N P.N (MulDistribMulAction.toMulAut Γ A σ).toMonoidHom
    (fun x hx => P.stable σ x hx)

def action (P : StableQuotient Γ A) : Γ →* MulAut P.Q where
  toFun σ :=
    { toFun := P.move σ
      invFun := P.move σ⁻¹
      left_inv := by
        intro x
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P.N x
        exact congrArg P.proj (inv_smul_smul σ a)
      right_inv := by
        intro x
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P.N x
        exact congrArg P.proj (smul_inv_smul σ a)
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P.N x
    exact congrArg P.proj (one_smul Γ a)
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P.N x
    exact congrArg P.proj (mul_smul σ τ a)

/-- The point differential before taking the two quotients. -/
structure Differential (P : StableQuotient Γ A) (S : StableQuotient Γ B) where
  d : A →* B
  compatible : ∀ a ∈ P.N, d a ∈ S.N
  equivariant : ∀ (σ : Γ) a, d (σ • a) = σ • d a

variable {P : StableQuotient Γ A} {S : StableQuotient Γ B} [TopologicalSpace Γ]

def Differential.complex (D : P.Differential S) : TorusComplex Γ P.Q S.Q where
  act₀ := P.action
  act₁ := S.action
  d := QuotientGroup.map P.N S.N D.d (fun a ha => D.compatible a ha)
  equivariant σ x := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P.N x
    exact congrArg S.proj (D.equivariant σ a)
  regular := IsLocallyConstant

def project (P : StableQuotient Γ A) (S : StableQuotient Γ B) (v : Γ → A) (b : B) :=
  (P.proj ∘ v, S.proj b)

end StableQuotient

/-- The two defects are tested in their respective subgroups. A total boundary
between representatives is detected by one point of the original group in degree zero. -/
def QuotientCyclesStatement : Prop :=
  ∀ {Γ : Type u} {A : Type v} {B : Type w} [Group Γ] [CommGroup A] [CommGroup B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] [TopologicalSpace Γ]
    {P : StableQuotient Γ A} {S : StableQuotient Γ B} (D : P.Differential S)
    (v : Γ → A) (b : B),
    (D.complex.IsCycle (P.project S v b) ↔
      IsLocallyConstant (P.proj ∘ v) ∧
      (∀ σ τ, v (σ * τ) / (v σ * (σ • v τ)) ∈ P.N) ∧
      (∀ σ, D.d (v σ) / (b⁻¹ * (σ • b)) ∈ S.N)) ∧
    ∀ (v' : Γ → A) (b' : B),
      (∃ z, P.project S v' b' = P.project S v b * D.complex.boundary z) ↔
      ∃ a : A, (∀ σ, v' σ / (v σ * (a⁻¹ * (σ • a))) ∈ P.N) ∧ b' / (b * D.d a) ∈ S.N

end Langlands.Endoscopy.TwistedTransferFactor
