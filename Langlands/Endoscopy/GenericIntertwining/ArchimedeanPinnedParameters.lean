import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitaryPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviPermutation

/-! # Parameters for pinned lift pullbacks in types B, C and unitary type A -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive ClassicalForm SmoothModel
open Langlands.Endoscopy.Parameter ClassicalTits ArchimedeanGLFactor ClassicalForm.PinnedBlocks
open SplitBC (Family points)
open ArchimedeanClassical (component)
open scoped _root_.Matrix Classical

universe w

variable {n : ℕ} {c d : EvenOrthogonal.Cuts n} {B : BlockMap c d}
  (b : Family) {a : Signed n} (ha : BC.Corresponds B a) (t : d.ends → ℝ)

namespace RealLevi

open ClassicalAdjoint

local notation "hp" => isPositive_ofStar_realMatrix _
local notation "E" => bcLeviEquiv b n ℝ hp c
local notation "F" => bcLeviEquiv b n ℝ hp d
local notation "P" => bcStandard b n ℝ hp c
local notation "Z" => fun k => RealWeil →* ComplexGL (size (BC.kind b) k)

/-- Pull back by the actual pinned representative and twist by the target determinant powers. -/
def pinnedBC (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  pullbackWithCharacter π (bcTitsLift ℝ hp (ha.relative b)).leviConjugation
    (character B F (fun j => realSigned (d.width j) (negative B j) (t j)) 1)

theorem IsBCLeviParameter.pinned {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    (hu : π.IsUnitary)
    {Φ : ClassicalAdjoint.Parameter (BC.level b c) .split (1 : RealWeil →ₜ* ℂˣ)}
    (hΦ : IsBCLeviParameter b c π Φ) :
    ∃ Ψ, IsBCLeviParameter b d (pinnedBC b ha t π) Ψ ∧ Ψ.Bounded ∧
      ∃ (φ : ∀ i, LRep .archimedean RealWeil (c.width i))
        (φ' : ∀ j, LRep .archimedean RealWeil (d.width j)) (ψ : (Z) (n - c.last)),
        IsSignedImage (forward B) (widths B) (negative B) t φ φ' ∧
        (∀ g, Φ.toFun g = bcDualMatrix b c (fun i => (φ i).val g, ψ g)) ∧
        ∀ g, Ψ.toFun g = bcDualMatrix b d
          (fun j => (φ' j).val g, rankParameter Z (congrArg (n - ·) ha.1) ψ g) := by
  obtain ⟨Ψ,⟨τ,σ,φ,ψ,hB,hφ,hσ,hψ,he⟩,hΨ⟩ := hΦ.permute c d b (forward B) (widths B)
    (congrArg (n - ·) ha.1) (negative B) t
  exact ⟨Ψ, ⟨τ,σ,φ,ψ, pinned_model B E F _ _ _ _ 1 _ (real_unpins B t)
    (bcTits_pullsBack ℝ hp ha) hu hB, hφ,hσ,hψ,he⟩,hΨ⟩

end RealLevi

namespace ComplexClassical

local notation "hp" => isPositive_ofStar_complexMatrix _
local notation "E" => bcLeviEquiv b n ℂ hp c
local notation "F" => bcLeviEquiv b n ℂ hp d
local notation "P" => bcStandard b n ℂ hp c
local notation "Z" => fun k => ComplexWeil →* points (dualFamily b) k ℂ

def pinnedBC (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  pullbackWithCharacter π (bcTitsLift ℂ hp (ha.relative b)).leviConjugation
    (character B F (fun j => complexSigned (d.width j) false (negative B j) (t j)) 1)

theorem IsBCLeviParameter.pinned {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    (hu : π.IsUnitary) {Φ : ComplexWeil →* BCDualLevi c b} (hΦ : IsBCLeviParameter c b π Φ) :
    ∃ Ψ, IsBCLeviParameter d b (pinnedBC b ha t π) Ψ ∧ Continuous Ψ ∧ BoundedBCLevi d b Ψ ∧
      ∃ (χ : ∀ i, TorusCharacter (c.width i)) (ψ : (Z) (n - c.last)),
        Φ = bcLeviWeil c b χ ψ ∧
        Ψ = bcLeviWeil d b (permuteCharacters (forward B) (widths B) (fun _ => false)
          (negative B) t χ) (rankParameter Z (congrArg (n - ·) ha.1) ψ) := by
  obtain ⟨Ψ,⟨τ,σ,χ,ψ,hB,hχ,hσ,hψ,he⟩,hΨ⟩ := hΦ.permute c d b (forward B) (widths B)
    (congrArg (n - ·) ha.1) (fun _ => false) (negative B) t
  exact ⟨Ψ, ⟨τ,σ,χ,ψ, pinned_model B E F _ _ _ _ 1 _ (complex_unpins B t)
    (bcTits_pullsBack ℂ hp ha) hu hB, hχ,hσ,hψ,he⟩,hΨ⟩

end ComplexClassical

namespace RealLevi

open ComplexClassical Langlands.Endoscopy.Real.TemperedParameter
open ClassicalTits.Unitary (level Corresponds rangeStatement)

variable {b} {u : Signed (SplitBC.size b n)} (hw : Corresponds b B u)

local notation "E" => unitaryLeviEquiv b c
local notation "F" => unitaryLeviEquiv b d
local notation "Z" => fun k => UnitaryParameter (SplitBC.size b k)

def pinnedUnitary (π : HilbertRepresentation.{0,w} (unitaryStandard b c).pair.leviSubgroup) :=
  pullbackWithCharacter π (unitaryStandardLift ((rangeStatement b n c d).2.2 B u hw)).leviConjugation
    (character B F (fun j => complexSigned (d.width j) (negative B j) (negative B j) (t j)) 1)

theorem IsUnitaryLeviParameter.pinned
    {π : HilbertRepresentation.{0,w} (unitaryStandard b c).pair.leviSubgroup}
    (hu : π.IsUnitary) {Φ : ClassicalAdjoint.Parameter (level b c) .unitary component}
    (hΦ : IsUnitaryLeviParameter b c π Φ) :
    ∃ Ψ, IsUnitaryLeviParameter b d (pinnedUnitary t hw π) Ψ ∧ Ψ.Bounded ∧
      ∃ (χ : ∀ i, TorusCharacter (c.width i)) (ψ : (Z) (n - c.last)),
        Φ = realUnitaryAssembly b c χ ψ ∧
        Ψ = realUnitaryAssembly b d (permuteCharacters (forward B) (widths B) (negative B)
          (negative B) t χ) (rankParameter Z (congrArg (n - ·) hw.choose_spec.1.1) ψ) := by
  obtain ⟨Ψ,⟨τ,σ,χ,ψ,hB,hχ,hσ,hψ,he⟩,hΨ⟩ := hΦ.permute c d b (forward B) (widths B)
    (congrArg (n - ·) hw.choose_spec.1.1) (negative B) (negative B) t
  exact ⟨Ψ, ⟨τ,σ,χ,ψ, pinned_model B E F _ _ _ _ 1 _
    (unitary_unpins B Langlands.Endoscopy.Real.conjAe_mul_self t)
    (unitaryTits_pullsBack hw) hu hB, hχ,hσ,hψ,he⟩,hΨ⟩

end RealLevi
end Langlands.Endoscopy.GenericIntertwining
