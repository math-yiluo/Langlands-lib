import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviPermutation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealBCAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealEvenAssembly

/-! # Signed block permutations of the real symplectic and orthogonal Levi assignments -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.Endoscopy.Real Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter ClassicalTits ClassicalForm ClassicalAdjoint ArchimedeanGLFactor
open ArchimedeanClassical (component)
open SplitBC (Family points cutLabel)
open scoped _root_.Matrix Classical

universe w

namespace ClassicalForm

variable {k l : ℕ} (H : ℕ → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (Z : ℕ → Type) (r : k = l)

/-- The identity on residual groups, with the two equal ranks written separately. -/
def rankPullback : H l →ₜ* H k := by
  subst l
  exact ContinuousMonoidHom.id _

def rankParameter (ψ : Z k) : Z l := Eq.mp (congrArg Z r) ψ

theorem residual_rank_change
    (R : ∀ i, HilbertRepresentation.{0,w} (H i) → Z i → Prop)
    {σ : HilbertRepresentation.{0,w} (H k)} {ψ : Z k} (hr : R k σ ψ) :
    ∃ σ' : HilbertRepresentation.{0,w} (H l), R l σ' (rankParameter Z r ψ) ∧
      ∃ V : σ'.Space ≃ₗᵢ[ℂ] σ.Space, ∀ g x, V (σ'.action g x) =
        (1 : H l →ₜ* ℂ) g • σ.action (rankPullback H r g) (V x) := by
  subst l
  refine ⟨σ, hr, LinearIsometryEquiv.refl ℂ σ.Space, fun g x => ?_⟩
  exact (one_smul ℂ (σ.action g x)).symm

end ClassicalForm

namespace RealLevi

variable {n : ℕ} (c d : EvenOrthogonal.Cuts n)

/-- The target GL values after permutation, optional contragredience and a twist. -/
def IsSignedImage {ι κ : Type} {a : ι → ℕ} {b : κ → ℕ} (p : ι ≃ κ) (h : a = b ∘ p)
    (dual : κ → Bool) (t : κ → ℝ)
    (φ : ∀ i, LRep .archimedean RealWeil (a i)) (φ' : ∀ j, LRep .archimedean RealWeil (b j)) :
    Prop :=
  ∀ j g, ((φ' j).val g).val =
    let A := (permuteBlocks p h (LRep .archimedean RealWeil) φ j).val g
    realWeilPower (t j * Complex.I) g • (if dual j then (A⁻¹).valᵀ else A.val)

section BC

variable (b : Family) (p : c.ends ≃ d.ends) (h : c.width = d.width ∘ p)
    (r : n - c.last = n - d.last) (dual : d.ends → Bool) (t : d.ends → ℝ)

local notation "E" => bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c
local notation "F" => bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) d
local notation "H" => fun k => points b k ℝ
local notation "Z" => fun k => RealWeil →* ComplexGL (size (BC.kind b) k)
local notation "P" => bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c

/-- Signed pullback between two real symplectic or odd orthogonal Levi charts. -/
def permuteBC (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  permuteLevi p h E F (fun j => realSigned (d.width j) (dual j) (t j)) (rankPullback H r) 1 π

theorem IsBCLeviParameter.permute {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (BC.level b c) .split (1 : RealWeil →ₜ* ℂˣ)}
    (hΦ : IsBCLeviParameter b c π Φ) :
    ∃ Ψ, IsBCLeviParameter b d (permuteBC c d b p h r dual t π) Ψ ∧ Ψ.Bounded ∧
      ∃ (φ : ∀ i, LRep .archimedean RealWeil (c.width i))
        (φ' : ∀ j, LRep .archimedean RealWeil (d.width j)) (ψ : (Z) (n - c.last)),
        IsSignedImage p h dual t φ φ' ∧
        (∀ g, Φ.toFun g = bcDualMatrix b c (fun i => (φ i).val g, ψ g)) ∧
        ∀ g, Ψ.toFun g =
          bcDualMatrix b d (fun j => (φ' j).val g, rankParameter Z r ψ g) := by
  obtain ⟨τ, σ, φ, ψ, hB, hφ, hσ, hψ, he⟩ := hΦ
  obtain ⟨σ', ⟨hσ', hψ'⟩, V, hV⟩ := residual_rank_change H Z r
    (fun k ρ ξ => IsIrreducibleUnitaryTempered (bcReal b k) ρ ∧ IsBCResidual b k ρ ξ)
    (σ := σ) (ψ := ψ) ⟨hσ, hψ⟩
  obtain ⟨τ', φ', hB', hφ', hm⟩ := hB.permuteReal p h (rankPullback H r) 1
    (σ' := σ') V hV F dual t (φ := φ) hφ
  obtain ⟨hc, _, hd⟩ := hψ'.properties b
  let Ψ := bcAssembly b d (1 : RealWeil →ₜ* ℂˣ) (fun j => (φ' j).val)
    (rankParameter Z r ψ) (fun j => (φ' j).property.2.1) hc hd
  have hΨ : IsBCLeviParameter b d (permuteBC c d b p h r dual t π) Ψ :=
    ⟨τ', σ', φ', _, hB', hφ', hσ', hψ', fun _ => rfl⟩
  exact ⟨Ψ, hΨ, hΨ.bounded b d, φ, φ', ψ, hm, he, fun _ => rfl⟩

end BC

section Even

variable (η : Bool) (p : c.widen.ends ≃ d.widen.ends)
    (h : c.widen.width = d.widen.width ∘ p)
    (r : n - c.last = n - d.last) (dual : d.widen.ends → Bool) (t : d.widen.ends → ℝ)

local notation "E" => evenLeviEquiv c (!η) (isPositive_ofStar_realMatrix _)
  (fun _ a => star_trivial a)
local notation "F" => evenLeviEquiv d (!η) (isPositive_ofStar_realMatrix _)
  (fun _ a => star_trivial a)
local notation "H" => fun k => evenSO k (!η) ℝ
local notation "Z" => fun k => StandardParameter (evenStandard k η)
local notation "P" => specialFlag n (!η) ℝ (isPositive_ofStar_realMatrix _)
  (cutLabel Family.sp (EvenOrthogonal.Cuts.widen c)) (evenPerm_widen n (!η) c)

/-- Signed pullback fixing the residual special orthogonal group, including a plane. -/
def permuteEven (π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup) :=
  permuteLevi p h E F (fun j => realSigned (d.widen.width j) (dual j) (t j))
    (rankPullback H r) 1 π

theorem IsEvenLeviParameter.permute {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (evenLevel c (!η))
      (if !η then .split else .orthogonal) component}
    (hΦ : IsEvenLeviParameter η c π Φ) :
    ∃ Ψ, IsEvenLeviParameter η d (permuteEven c d η p h r dual t π) Ψ ∧ Ψ.Bounded ∧
      ∃ (φ : ∀ i, LRep .archimedean RealWeil (c.widen.width i))
        (φ' : ∀ j, LRep .archimedean RealWeil (d.widen.width j)) (ψ : (Z) (n - c.last)),
        IsSignedImage p h dual t φ φ' ∧ Φ = realEvenAssembly c φ ψ ∧
        Ψ = realEvenAssembly d φ' (rankParameter Z r ψ) := by
  obtain ⟨τ, σ, φ, ψ, hB, hφ, hσ, hψ, he⟩ := hΦ
  obtain ⟨σ', ⟨hσ', hψ'⟩, V, hV⟩ := residual_rank_change H Z r
    (fun k ρ ξ => IsIrreducibleUnitaryTempered (specialReal k (!η)) ρ ∧ IsEvenParameter k η ρ ξ)
    (σ := σ) (ψ := ψ) ⟨hσ, hψ⟩
  obtain ⟨τ', φ', hB', hφ', hm⟩ := hB.permuteReal p h (rankPullback H r) 1
    (σ' := σ') V hV F dual t (φ := φ) hφ
  let Ψ := realEvenAssembly d φ' (rankParameter Z r ψ)
  have hΨ : IsEvenLeviParameter η d (permuteEven c d η p h r dual t π) Ψ :=
    ⟨τ', σ', φ', _, hB', hφ', hσ', hψ', rfl⟩
  exact ⟨Ψ, hΨ, hΨ.bounded d, φ, φ', ψ, hm, he, rfl⟩

end Even

end RealLevi
end Langlands.Endoscopy.GenericIntertwining
