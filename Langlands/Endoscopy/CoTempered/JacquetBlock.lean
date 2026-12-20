import Langlands.Endoscopy.CoTempered.JacquetScaling
import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.CoTempered.SegmentZeta

/-! # Tensor factor presentations for the Jacquet steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter
open scoped _root_.Topology
universe u w

namespace JacquetGamma

/-- Presentations of both parameters in the quotient at one rank. `τ` is the
Weil factor of the conjugated GL parameter. The ordinary blocks in `Δ` have
arbitrary doubled twists and Deligne lengths. -/
structure Family {W : Type w} (X : StarFactors.{u}) (φ : Multiset (W × ℕ))
    (Δ : Multiset (W × ℤ × ℕ)) where
  τ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h
  m : W → ℕ
  ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.F X.E) (m b)
  first : ∀ x : SL₂, τ.val (1,x) = 1
  second : ∀ b (x : SL₂), (ρ b).val (1,x) = 1
  gl : InitialGLShape X.F X.E (associatedArtinRep X.conjugateGL) τ X.b
  arthur : InitialFamilyShape X.F X.E (associatedArtinRep X.ψ₀) ρ (initialStrings φ)
  standard : InitialFamilyShape X.F X.E X.φπ₀ ρ Δ
  infinitesimal : Infinitesimal X

namespace Family
variable {W : Type w} {X : StarFactors.{u}} {φ : Multiset (W × ℕ)} {Δ : Multiset (W × ℤ × ℕ)}
    (H : Family X φ Δ)

/-- Frobenius spectrum of the inertia invariants of each conjugate tensor. -/
def spectrum (b : W) : Multiset ℂ := weilSpectrum.{u,u} X.F X.E (tensorL H.τ (H.ρ b))

theorem numerator (hT : InitialTensorStatement.{u,u,w}) (s : ℂ) :
    num X s = epsilon X s * initialNumerator (residueCardinality X.F X.E) H.spectrum X.b φ s := by
  rw [num_eq H.infinitesimal, StarFactors.numerator,
    (hT X.F X.E _ (associatedArtinRep X.ψ₀) H.τ H.ρ X.b H.first H.second H.gl).2 φ H.arthur]
  rfl

theorem denominator (hT : InitialTensorStatement.{u,u,w}) (s : ℂ) :
    den X s = epsilon X s * initialDenominator (residueCardinality X.F X.E) H.spectrum X.b Δ s := by
  rw [den_eq, StarFactors.denominator,
    (hT X.F X.E _ X.φπ₀ H.τ H.ρ X.b H.first H.second H.gl).1 Δ H.standard]
  rfl

end Family

/-- The single-line comparison, with an arbitrary doubled center in the quotient. -/
structure Block (q : ℝ) (Z : Multiset ℂ) (n : ℕ) : Prop where
  center : ∀ l s, string (initialBlock q Z n) 0 l s = initialString q Z n l s
  regular : ∀ c l, 0 < l → ∀ᶠ s in 𝓝[≠] (0 : ℂ), initialBlock q Z n c l s ≠ 0
  segment : ∀ c l, 0 < l → (fun s => string (initialBlock q Z n) c l s /
    initialBlock q Z n c l s) =ᶠ[𝓝[≠] 0] raw q Z n c l

end JacquetGamma

/-- Assemble the string-to-segment comparison over Frobenius eigenvalues and GL weights. -/
def JacquetBlockStatement : Prop :=
  SegmentZetaStatement → ∀ (q : ℝ) (Z : Multiset ℂ) (n : ℕ),
    1 < q → (∀ z ∈ Z, z ≠ 0) → JacquetGamma.Block q Z n

end Langlands.Endoscopy.CoTempered
