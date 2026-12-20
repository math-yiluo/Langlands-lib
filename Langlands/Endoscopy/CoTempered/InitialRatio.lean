import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.CoTempered.StarCases

/-! # Factor data for the initial case of the scalar equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter
open scoped _root_.Topology

universe u w

/-- Presentations of the tensor factors using the Weil bases of the GL
block and of the inducing parameter. -/
structure InitialFactorData {W : Type w} [DecidableEq W] (X : StarFactors.{u})
    (φ₀ : Multiset (W × ℕ)) where
  τ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h
  m : W → ℕ
  ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.F X.E) (m b)
  first : ∀ x : SL₂, τ.val (1,x) = 1
  second : ∀ b (x : SL₂), (ρ b).val (1,x) = 1
  gl : InitialGLShape X.F X.E (associatedArtinRep X.conjugateGL) τ X.b
  arthur : InitialFamilyShape X.F X.E (associatedArtinRep X.ψ₀) ρ (initialStrings φ₀)
  standard : InitialFamilyShape X.F X.E X.φπ₀ ρ (initialTwists φ₀ (initialPositive φ₀))

/-- Inertia-fixed spectrum of one conjugate tensor of Weil classes. -/
def InitialFactorData.spectrum {W : Type w} [DecidableEq W] {X : StarFactors.{u}}
    {φ₀ : Multiset (W × ℕ)} (H : InitialFactorData X φ₀) (b : W) : Multiset ℂ :=
  weilSpectrum.{u,u} X.F X.E (tensorL H.τ (H.ρ b))

/-- Quotient of actual normalized gamma factors on a punctured neighborhood. -/
def InitialRatioStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : StarFactors.{u}) (φ₀ : Multiset (W × ℕ))
    (H : InitialFactorData X φ₀),
    (∀ b d, (b, 1) ∈ φ₀ → (b, d) ∈ φ₀ → Odd d) →
    (∀ t ∈ φ₀, 0 < t.2 ∧ ∀ z ∈ H.spectrum t.1, z ≠ 0) →
    X.ratio =ᶠ[𝓝[≠] (0 : ℂ)] fun s =>
      (φ₀.map fun t => zetaBlock (residueCardinality X.F X.E) (H.spectrum t.1) X.b t.2 s).prod

end Langlands.Endoscopy.CoTempered
