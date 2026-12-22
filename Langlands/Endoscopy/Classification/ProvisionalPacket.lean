import Langlands.Endoscopy.Classification.LocalPackets
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Recovering the packet from isolated spectral coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical

universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- Unnormalized values, indexed by the already shifted component. -/
structure Provisional where
  value : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ

namespace Provisional
variable {B x} (Z : B.Provisional x)

def normalized (s : A (B.P x).I) (f : B.S.Test (B.P x).group) : ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    Z.value ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) f

/-- Finite local character counts obtained after isolating the auxiliary
tests. Any common factor must divide the counts label by label. -/
structure Isolation where
  factor : AddChar (B.P x).family.Full ℂ → ℕ
  positive : ∀ χ, 0 < factor χ
  counts : AddChar (B.P x).family.Full ℂ → B.S.Irr (B.P x).group →₀ ℕ
  divides : ∀ χ π, factor χ ∣ counts χ π
  compare : letI := Fintype.ofFinite (B.P x).family.Full
            ∀ χ f, (factor χ : ℂ) * ∑ b, χ (-b) * Z.value b f =
              (Fintype.card (B.P x).family.Full : ℂ) *
                ∑ π ∈ (counts χ).support, (counts χ π : ℂ) * B.S.theta (B.P x).group π f

private theorem inversion {H : Type*} [AddCommGroup H] [Fintype H]
    (v : H → ℂ) (a : AddChar H ℂ → ℂ)
    (h : ∀ χ, ∑ b, χ (-b) * v b = (Fintype.card H : ℂ) * a χ) (c : H) :
    ∑ χ, χ c * a χ = v c := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ χ : AddChar H ℂ, χ c * ∑ b, χ (-b) * v b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by rw [h χ, mul_left_comm]
    _ = ∑ b, (∑ χ : AddChar H ℂ, χ (c + -b)) * v b := by
      simp only [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero, ite_mul, zero_mul]
      simp

namespace Isolation
variable {Z} (E : Z.Isolation)

def copies (χ : AddChar (B.P x).family.Full ℂ) (π : B.S.Irr (B.P x).group) : ℕ :=
  E.counts χ π / E.factor χ

theorem scale (χ : AddChar (B.P x).family.Full ℂ) (π : B.S.Irr (B.P x).group) :
    E.factor χ * E.copies χ π = E.counts χ π :=
  Nat.mul_div_cancel' (E.divides χ π)

abbrev Places := Σ χ : AddChar (B.P x).family.Full ℂ,
  Σ π : (E.counts χ).support, Fin (E.copies χ π.val)

/-- Reindex to fit the occurrence universe of the table. -/
def enumeration : ULift.{o} (Fin (Fintype.card E.Places)) ≃ E.Places :=
  Equiv.ulift.trans (Fintype.equivFin E.Places).symm

def packet : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := ULift.{o} (Fin (Fintype.card E.Places))
  label j := (E.enumeration j).2.1.val
  pairing j := (E.enumeration j).1

def Assigned : Prop := E.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

def coefficient (χ : AddChar (B.P x).family.Full ℂ) (f : B.S.Test (B.P x).group) : ℂ :=
  ∑ π ∈ (E.counts χ).support, (E.copies χ π : ℂ) * B.S.theta (B.P x).group π f

theorem coefficient_eq :
    letI := Fintype.ofFinite (B.P x).family.Full
    ∀ χ : AddChar (B.P x).family.Full ℂ, ∀ f,
      ∑ b, χ (-b) * Z.value b f = (Fintype.card (B.P x).family.Full : ℂ) * E.coefficient χ f := by
  intro χ f
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (E.positive χ).ne' : (E.factor χ : ℂ) ≠ 0)
  rw [E.compare, mul_left_comm (E.factor χ : ℂ), coefficient]
  apply congrArg (_ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro π _
  rw [← mul_assoc, ← Nat.cast_mul, E.scale]

theorem sum_eq (a : (B.P x).family.Full) (f : B.S.Test (B.P x).group) :
    ∑ j, E.packet.pairing j a * B.S.theta (B.P x).group (E.packet.label j) f =
      Z.value a f := by
  let _ := Fintype.ofFinite (B.P x).family.Full
  let F : E.Places → ℂ := fun j => j.1 a * B.S.theta (B.P x).group j.2.1.val f
  refine (E.enumeration.sum_comp F).trans ?_
  refine Eq.trans ?_ (inversion (fun b => Z.value b f) (fun χ => E.coefficient χ f)
    (fun χ => E.coefficient_eq χ f) a)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Fintype.sum_sigma, coefficient, ← Finset.sum_attach (E.counts χ).support,
    ← Finset.univ_eq_attach, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [F, mul_left_comm]

theorem distribution (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) E.packet s f = Z.normalized s f :=
  congrArg (_ * ·) (E.sum_eq _ f)

end Isolation
end Provisional
end Langlands.Endoscopy.Classification.PacketTable
