import Langlands.Endoscopy.TwistedTransferFactor.GeometricLift
import Langlands.Endoscopy.TwistedTransferFactor.QuotientCycles
import Mathlib.Algebra.GroupWithZero.Action.Prod

/-! # The two anti-diagonal central quotients on geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section AntiDiagonal
variable {A B H : Type u} [CommGroup A] [CommGroup B] [Group H]

/-- In the product of two tori in a common group, identify opposite copies of a
central element using their respective inclusions. -/
def centralAnti (f : A →* H) (g : B →* H) : Subgroup (A × B) where
  carrier := {x | f x.1 ∈ Subgroup.center H ∧ g x.2 = (f x.1)⁻¹}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨ha,hb⟩ ⟨ha',hb'⟩
    change f (a * a') ∈ Subgroup.center H ∧ g (b * b') = (f (a * a'))⁻¹
    change g b = (f a)⁻¹ at hb
    change g b' = (f a')⁻¹ at hb'
    rw [map_mul, map_mul, hb, hb']
    exact ⟨Subgroup.mul_mem _ ha ha', by rw [← mul_inv_rev, ← map_mul, mul_comm, map_mul]⟩
  inv_mem' := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change f a⁻¹ ∈ Subgroup.center H ∧ g b⁻¹ = (f a⁻¹)⁻¹
    change g b = (f a)⁻¹ at hb
    rw [map_inv, map_inv, hb]
    exact ⟨Subgroup.inv_mem _ ha, rfl⟩

def centralPair (Γ : Type u) [Group Γ] [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]
    [MulDistribMulAction Γ H] (f : A →* H) (g : B →* H)
    (hf : ∀ (σ : Γ) a, f (σ • a) = σ • f a) (hg : ∀ (σ : Γ) b, g (σ • b) = σ • g b) :
    StableQuotient Γ (A × B) where
  N := centralAnti f g
  stable σ x hx := by
    change f x.1 ∈ Subgroup.center H ∧ g x.2 = (f x.1)⁻¹ at hx
    change f (σ • x.1) ∈ Subgroup.center H ∧ g (σ • x.2) = (f (σ • x.1))⁻¹
    rw [hf, hg, hx.2, smul_inv']
    refine ⟨Subgroup.mem_center_iff.mpr fun h => ?_, rfl⟩
    have he := congrArg (σ • ·) (Subgroup.mem_center_iff.mp hx.1 (σ⁻¹ • h))
    rwa [smul_mul', smul_mul', smul_inv_smul] at he

end AntiDiagonal

namespace StableTorus
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G} (L R : StableTorus C α)

/-- The quotient defining U on geometric points. -/
def scPair : StableQuotient (GaloisSide F) (L.sc × R.sc) :=
  centralPair _ L.j R.j (bar_map_smul L.A.scInclusion) (bar_map_smul R.A.scInclusion)

/-- The quotient defining S on geometric points. -/
def torusPair : StableQuotient (GaloisSide F) (L.points × R.points) :=
  centralPair _ L.incl R.incl (bar_map_smul L.i) (bar_map_smul R.i)

abbrev pairDiff := L.diff.prodMap R.diff

end StableTorus

/-- The cover map and the twisted differential preserve the respective anti-diagonal
central subgroups. Thus the differential defines a unique quotient complex with this lift. -/
def CentralQuotientStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G} (L R : StableTorus C α),
    (∀ z ∈ (L.scPair R).N, (L.π.prodMap R.π) z ∈ (L.torusPair R).N) ∧
    (∀ z ∈ (L.scPair R).N, L.pairDiff R z ∈ (L.torusPair R).N) ∧
    (∃! D : (L.scPair R).Differential (L.torusPair R), D.d = L.pairDiff R)

end Langlands.Endoscopy.TwistedTransferFactor
