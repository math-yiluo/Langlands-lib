import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointCompact
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointSigns
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalIntegral

/-! # Smooth integral products with bounded matrix parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open LiftScalar ClassicalTits ClassicalWeight ClassicalFold ClassicalAdjoint
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical NNReal

namespace ArchimedeanClassical.WallGrading

universe u v d l

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S U V : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)} (hL : L.Standard)
  (hP : ClassicalWeight.Realizes L M N p q P x c) (hT : ClassicalFold.Realizes L M N p q A T)
  {j k : CompactLabel S}

section Spectra

variable (D : WallGrading j k P T) (h₁ : P.P₁ ⊆ positiveWeights L)

/-- The adjoint spectrum of a bounded real Weil parameter on this wall grading. -/
def realAdjoint {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
    (hφ : φ.Bounded) (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m) : RootSpectrum S :=
  let J := φ.toClassical hL ht component_square P h₁ RealWeil.j
  let hJ := φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j
  D.realSpectrum J hJ (J.realPresentationsOfCompact hJ) u m hm

/-- The adjoint spectrum of a bounded complex Weil parameter on this wall grading. -/
def complexAdjoint (ht : Twist.split.Fits L)
    (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
    (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) : RootSpectrum S :=
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let hJ := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  D.complexSpectrum J hJ (J.complexPresentationsOfCompact hJ) u m hm

end Spectra

variable (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (D : WallGrading (atLift a ha) ((atLift a ha).follow b hb) P T)
  (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0) (hc : B.CartanPaired)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  {K : Type l} [Field K] [CharZero K] (F : Frame κ n K G) (hf : F.Faithful)
  (hp : p.valid κ) (hq : q.valid κ)
  (ha' : F.read a.rep = matrix κ K p) (hb' : F.read b.rep = matrix κ K q)
  (hw' : F.read w.rep = matrix κ K (q.comp p))

include hT hc hi hu hf hp hq ha' hb' hw'

section Real

variable {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
  (hφ : φ.Bounded) (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒟" => D.realAdjoint hL (le_of_eq hP.first) ht φ hφ u m hm
local notation "λ₀" => D.constants (realLambda L u m hm)

theorem realAdjoint_product (hs : (m : ℝ) ^ 2 = |(u : ℝ)|)
    (tests : (𝒟).WallTests B r σ) (hact : BlockAction F σ L φ.realBlockSign) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt λ₀ B hr a ha) ((𝒟).pinnedAfter λ₀ B hr a ha b hb)
      ((𝒟).pinnedAt λ₀ B hr w hw) := by
  have h₁ : P.P₁ ⊆ positiveWeights L := le_of_eq hP.first
  let J := φ.toClassical hL ht component_square P h₁ RealWeil.j
  let hJ := φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j
  have hform : Form L := by
    cases t with
    | split => exact Or.inl ht
    | orthogonal => exact Or.inr (Or.inl ht)
    | unitary => exact Or.inr (Or.inr ht)
  obtain ⟨z, hz, hσ⟩ := hact.correction hf (τ := J.torus)
    (φ.toClassical_realBlockSign hL ht P h₁) hp hq hP.defect_eq ha' hb' hw'
  exact D.real_product hL hP hT ha hb hw z hz B hr hc hi hu J hJ
    (J.realPresentationsOfCompact hJ) u m hm hform hs tests hσ

end Real

section Complex

variable (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒟" => D.complexAdjoint hL (le_of_eq hP.first) ht φ hφ u m hm

theorem complexAdjoint_product (hs : (m : ℝ) = ‖(u : ℂ)‖)
    (tests : (𝒟).WallTests B r σ)
    (hact : BlockAction F σ L (fun i => (φ.blockMatrix i (-1)).det)) :
    IntegralData.ProductLaw σ ((𝒟).pinnedAt 1 B hr a ha) ((𝒟).pinnedAfter 1 B hr a ha b hb)
      ((𝒟).pinnedAt 1 B hr w hw) := by
  have h₁ : P.P₁ ⊆ positiveWeights L := le_of_eq hP.first
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let hJ := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  obtain ⟨z, hz, hσ⟩ := hact.correction hf (τ := J.torus)
    (φ.toClassical_blockDet hL ht (one_pow 2) P h₁ (-1 : ComplexWeil) (by decide))
    hp hq hP.defect_eq ha' hb' hw'
  exact D.complex_product hL hP hT ha hb hw z hz B hr hc hi hu J hJ
    (J.complexPresentationsOfCompact hJ) u m hm ht hs tests hσ

end Complex
end ArchimedeanClassical.WallGrading
end Langlands.Endoscopy.GenericIntertwining
