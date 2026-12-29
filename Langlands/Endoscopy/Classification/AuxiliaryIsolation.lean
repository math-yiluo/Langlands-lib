import Langlands.Endoscopy.Classification.AuxiliaryCounts
import Langlands.Endoscopy.Classification.AuxiliarySelectors

/-! # From a product character comparison to isolated local occurrences -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open Packet
open scoped Classical

universe u v w i g r o j a l t p
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Z : B.Provisional x)

/-- Equality on product tests before isolating any auxiliary label. The auxiliary
places, packets and spectral rows may all depend on the Fourier character. -/
structure AuxiliaryComparison (χ : AddChar (B.P x).family.Full ℂ) where
  away : AuxiliaryFamily.{a,l,t,p,i} (B.P x).family.Full
  J : Type j
  [finiteRows : Fintype J]
  rows : SpectralRows (B.S.Irr (B.P x).group) away.Tuple J
  factor : ℕ
  admissible : rows.Admissible factor
  compare : letI := Fintype.ofFinite (B.P x).family.Full
            ∀ f : B.S.Test (B.P x).group, ∀ t : away.Tests,
              (factor : ℂ) * ∑ b, χ (-b) * Z.value b f * away.value b t =
                (Fintype.card (B.P x).family.Full : ℂ) *
                  ∑ k, (rows.weight k : ℂ) * B.S.theta (B.P x).group (rows.localLabel k) f *
                    away.trace (rows.aux k) t

attribute [instance] AuxiliaryComparison.finiteRows

namespace AuxiliaryComparison
variable {Z} {χ : AddChar (B.P x).family.Full ℂ} (C : Z.AuxiliaryComparison χ)

/-- The auxiliary functional removes the product of packet values and
retains the weights with precisely the chosen tuple of labels. -/
theorem isolate :
    letI := Fintype.ofFinite (B.P x).family.Full
    ∀ f, (C.factor : ℂ) * ∑ b, χ (-b) * Z.value b f =
      (Fintype.card (B.P x).family.Full : ℂ) *
        ∑ π ∈ (C.rows.counts C.away.selected).support,
          (C.rows.counts C.away.selected π : ℂ) * B.S.theta (B.P x).group π f := by
  let _ := Fintype.ofFinite (B.P x).family.Full
  intro f
  obtain ⟨D, htrace, hvalue⟩ := C.away.selector
  have h : (C.factor : ℂ) • (∑ b, (χ (-b) * Z.value b f) • C.away.value b) =
      (Fintype.card (B.P x).family.Full : ℂ) •
        ∑ k, ((C.rows.weight k : ℂ) * B.S.theta (B.P x).group (C.rows.localLabel k) f) •
          C.away.trace (C.rows.aux k) := by
    funext t
    simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using C.compare f t
  rw [C.rows.evaluate C.away.selected (fun π ↦ B.S.theta (B.P x).group π f)]
  have he := congrArg D h
  simp only [map_smul, map_sum, htrace, hvalue, smul_eq_mul, mul_one] at he
  refine he.trans (congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
  by_cases hsel : C.rows.aux k = C.away.selected <;> simp [hsel]

end AuxiliaryComparison

/-- Integral local coefficients for every Fourier character, obtained
without a packet assignment at the distinguished place. -/
def isolateProducts (C : ∀ χ, Z.AuxiliaryComparison χ) : Z.Isolation where
  factor χ := (C χ).factor
  positive χ := (C χ).admissible.positive
  counts χ := (C χ).rows.counts (C χ).away.selected
  divides χ := (C χ).rows.divides (C χ).admissible (C χ).away.selected
  compare := fun χ ↦ (C χ).isolate

end Langlands.Endoscopy.Classification.PacketTable.Provisional
