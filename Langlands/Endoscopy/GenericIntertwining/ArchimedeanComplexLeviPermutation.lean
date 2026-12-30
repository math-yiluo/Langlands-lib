import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealLeviPermutation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexEvenAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealUnitaryAssembly

/-! # Signed permutations of complex general linear blocks in Levi assignments -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive
open ClassicalForm ArchimedeanGLFactor ComplexClassical SplitBC
open scoped _root_.Matrix Classical

universe w

variable {n : ℕ} (c d : EvenOrthogonal.Cuts n)

namespace ComplexClassical

/-- Reindex the character lists, then apply the indicated substitutions and shifts. -/
def permuteCharacters {ι κ : Type} {a : ι → ℕ} {b : κ → ℕ} (p : ι ≃ κ) (h : a = b ∘ p)
    (conj dual : κ → Bool) (t : κ → ℝ) (χ : ∀ i, TorusCharacter (a i)) :
    ∀ j, TorusCharacter (b j) :=
  fun j => signedCharacters (permuteBlocks p h TorusCharacter χ j) (conj j) (dual j) (t j)

section BC

variable (b : Family) (p : c.ends ≃ d.ends) (h : c.width = d.width ∘ p)
    (r : n - c.last = n - d.last) (conj dual : d.ends → Bool) (t : d.ends → ℝ)

local notation "E" => bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c
local notation "F" => bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) d
local notation "H" => fun k => points b k ℂ
local notation "Z" => fun k => ComplexWeil →* points (dualFamily b) k ℂ
local notation "P" => bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c

/-- Pullback and twist between complex symplectic or odd orthogonal Levi charts. -/
def permuteBC (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  permuteLevi p h E F (fun j => complexSigned (d.width j) (conj j) (dual j) (t j))
    (rankPullback H r) 1 π

theorem IsBCLeviParameter.permute {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    {Φ : ComplexWeil →* BCDualLevi c b}
    (hΦ : IsBCLeviParameter c b π Φ) :
    ∃ Ψ, IsBCLeviParameter d b (permuteBC c d b p h r conj dual t π) Ψ ∧
      Continuous Ψ ∧ BoundedBCLevi d b Ψ ∧
      ∃ (χ : ∀ i, TorusCharacter (c.width i)) (ψ : (Z) (n - c.last)),
        Φ = bcLeviWeil c b χ ψ ∧
        Ψ = bcLeviWeil d b (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hχ, hσ, hψ, he⟩ := hΦ
  obtain ⟨σ', ⟨hσ', hψ'⟩, V, hV⟩ := residual_rank_change H Z r
    (fun k ρ ξ => IsIrreducibleUnitaryTempered (bcComplex b k) ρ ∧ IsBCParameter b ρ ξ)
    (σ := σ) (ψ := ψ) ⟨hσ, hψ⟩
  obtain ⟨τ', hB', hχ'⟩ := hB.permuteComplex p h (rankPullback H r) 1
    (σ' := σ') V hV F conj dual t (χ := χ) hχ
  let Ψ := bcLeviWeil d b (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ)
  have hΨ : IsBCLeviParameter d b (permuteBC c d b p h r conj dual t π) Ψ :=
    ⟨τ', σ', _, _, hB', hχ', hσ', hψ', rfl⟩
  exact ⟨Ψ, hΨ, hΨ.continuous, hΨ.bounded, χ, ψ, he, rfl⟩

end BC

section Even

variable (p : c.widen.ends ≃ d.widen.ends) (h : c.widen.width = d.widen.width ∘ p)
    (r : n - c.last = n - d.last) (conj dual : d.widen.ends → Bool) (t : d.widen.ends → ℝ)

local notation "E" => evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
  (fun e => absurd e (by decide))
local notation "F" => evenLeviEquiv d true (isPositive_ofStar_complexMatrix _)
  (fun e => absurd e (by decide))
local notation "H" => fun k => evenSO k true ℂ
local notation "Z" => fun k => ComplexWeil →* evenSO k true ℂ
local notation "P" => specialFlag n true ℂ (isPositive_ofStar_complexMatrix _)
  (cutLabel Family.sp (EvenOrthogonal.Cuts.widen c)) (evenPerm_widen n true c)

/-- Pullback and twist between complex special even orthogonal Levi charts. -/
def permuteEven (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  permuteLevi p h E F (fun j => complexSigned (d.widen.width j) (conj j) (dual j) (t j))
    (rankPullback H r) 1 π

theorem IsEvenLeviParameter.permute {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    {Φ : ComplexWeil →* EvenDualLevi c}
    (hΦ : IsEvenLeviParameter c π Φ) :
    ∃ Ψ, IsEvenLeviParameter d (permuteEven c d p h r conj dual t π) Ψ ∧
      Continuous Ψ ∧ BoundedEvenLevi d Ψ ∧
      ∃ (χ : ∀ i, TorusCharacter (c.widen.width i)) (ψ : (Z) (n - c.last)),
        Φ = evenLeviWeil c χ ψ ∧
        Ψ = evenLeviWeil d (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hχ, hσ, hψ, he⟩ := hΦ
  obtain ⟨σ', ⟨hσ', hψ'⟩, V, hV⟩ := residual_rank_change H Z r
    (fun k ρ ξ => IsIrreducibleUnitaryTempered (specialComplex k) ρ ∧ IsEvenParameter k ρ ξ)
    (σ := σ) (ψ := ψ) ⟨hσ, hψ⟩
  obtain ⟨τ', hB', hχ'⟩ := hB.permuteComplex p h (rankPullback H r) 1
    (σ' := σ') V hV F conj dual t (χ := χ) hχ
  let Ψ := evenLeviWeil d (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ)
  have hΨ : IsEvenLeviParameter d (permuteEven c d p h r conj dual t π) Ψ :=
    ⟨τ', σ', _, _, hB', hχ', hσ', hψ', rfl⟩
  exact ⟨Ψ, hΨ, hΨ.continuous, hΨ.bounded, χ, ψ, he, rfl⟩

end Even

end ComplexClassical

namespace RealLevi

open Langlands.Shimura Langlands.Shimura.KottwitzDual
open Langlands.Endoscopy.Real.TemperedParameter
open ArchimedeanClassical (component)

variable (b : Family) (p : c.ends ≃ d.ends) (h : c.width = d.width ∘ p)
    (r : n - c.last = n - d.last) (conj dual : d.ends → Bool) (t : d.ends → ℝ)

local notation "E" => unitaryLeviEquiv b c
local notation "F" => unitaryLeviEquiv b d
local notation "H" => fun k => QuasiSplitUnitary.groupOf Complex.conjAe (SplitBC.size b k)
local notation "Z" => fun k => UnitaryParameter (SplitBC.size b k)
local notation "P" => unitaryStandard b c

/-- Pullback and twist between real unitary Levi charts. -/
def permuteUnitary (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  permuteLevi p h E F (fun j => complexSigned (d.width j) (conj j) (dual j) (t j))
    (rankPullback H r) 1 π

theorem IsUnitaryLeviParameter.permute {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (ClassicalTits.Unitary.level b c) .unitary component}
    (hΦ : IsUnitaryLeviParameter b c π Φ) :
    ∃ Ψ, IsUnitaryLeviParameter b d (permuteUnitary c d b p h r conj dual t π) Ψ ∧
      Ψ.Bounded ∧
      ∃ (χ : ∀ i, TorusCharacter (c.width i)) (ψ : (Z) (n - c.last)),
        Φ = realUnitaryAssembly b c χ ψ ∧
        Ψ = realUnitaryAssembly b d (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hχ, hσ, hψ, he⟩ := hΦ
  obtain ⟨σ', ⟨hσ', hψ'⟩, V, hV⟩ := residual_rank_change H Z r
    (fun k ρ ξ => IsIrreducibleUnitaryTempered (unitaryReal (SplitBC.size b k)) ρ ∧ IsUnitaryParameter _ ρ ξ)
    (σ := σ) (ψ := ψ) ⟨hσ, hψ⟩
  obtain ⟨τ', hB', hχ'⟩ := hB.permuteComplex p h (rankPullback H r) 1
    (σ' := σ') V hV F conj dual t (χ := χ) hχ
  let Ψ := realUnitaryAssembly b d (permuteCharacters p h conj dual t χ) (rankParameter Z r ψ)
  have hΨ : IsUnitaryLeviParameter b d (permuteUnitary c d b p h r conj dual t π) Ψ :=
    ⟨τ', σ', _, _, hB', hχ', hσ', hψ', rfl⟩
  exact ⟨Ψ, hΨ, hΨ.bounded b d, χ, ψ, he, rfl⟩

end RealLevi
end Langlands.Endoscopy.GenericIntertwining
