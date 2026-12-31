import Langlands.Global.EvenOrthogonalCompactExtensionStatement
import Langlands.Global.EvenOrthogonalSphericalIntegral
import Langlands.Correspondence.ArithmeticFactors
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Weil.Local.DegreeCharacters

/-!
# The two-way spherical normalization identity for even special orthogonal groups

The comparison uses the special-fixed section, with the binary plane
contributing a reciprocal unramified pair in the split case and the trivial
and discriminant characters otherwise. Both integrals are continued from
their own right half-planes before comparison.
-/

noncomputable section

universe u v w

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits _root_.Langlands.Endoscopy.Parameter
open _root_.Langlands.Endoscopy.Classification _root_.Langlands.Weil.Local
open _root_.Langlands.Correspondence _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord points IsDiscriminantCharacter)
open scoped Classical _root_.Topology Langlands.PadicField.CanonicalLocalField

section Parameters

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} (du : F.Carrierˣ)
  (c : EvenOrthogonal.Cuts m) {L : Type v} [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)

/-- The character of each weight space of the spherical parameter, tested on
the entire Weil group times `SL₂`. In the nonsplit case `t` has last entry
one and the negative last axis contributes the discriminant character. -/
def IsSphericalLeviParameter (eta : Option (Quadratic (localWeilGroup F)))
    (t : Fin (m + 1) → ℂˣ)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n) :
    Prop :=
  let Mhat := Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du) ρ
  let unr (z : ℂˣ) : ClassicalReflection.Tower.base F →ₜ* ℂˣ :=
    _root_.Langlands.Weil.Local.unramifiedCharacter
      (_root_.Langlands.LocalFactor.CommonClosureSpectral.baseDegree F
        (_root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart.baseExtension F)) z
  ∀ (χ : Weight (m + 1)) (w : localWeilGroup F) (x : SL₂),
    Matrix.trace ((X χ).2.val (baseWeilEquiv F w, x)).val =
      (∑ i : Fin (m + 1), if restrict Mhat (axis i) = χ then
        (unr (t i) (baseWeilEquiv F w) : ℂ) else 0) +
      ∑ i : Fin (m + 1), if restrict Mhat (-axis i) = χ then
        (unr (t i)⁻¹ (baseWeilEquiv F w) : ℂ) *
          (if i = Fin.last m then
            ((eta.elim (1 : localWeilGroup F →* ℂˣ) Subtype.val) w : ℂ) else 1)
        else 0

variable {du c ρ}

/-- The raw factor for the displayed order of the two local parabolics.
The deformation is already in `pair`, so the additional twist is zero. -/
def chamberNormalizingFactor (hρ : ρ ^ 2 = algebraMap F.Carrier L du.val)
    (C : ArthurNormalization.Conventions.{u,w} F (baseExtension F))
    {lab lab' : Coord m → ℤ}
    (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab)
    (h' : SplitBC.IsChamberLabel (b := .sp) c.widen lab')
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp c.widen)).length →
      ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,w} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) : ℂ :=
  ArthurNormalization.normalizingFactor
    (fun s : EvenOrthogonal.StandardFlag m du => EvenOrthogonal.MatrixModel.standardParabolic F s)
    (localLevi F du c) C
    (ArthurNormalization.frameWeightData (Even.frame m du ρ hρ)
      (Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du) ρ) wt pair cont) 0
    (localChamberParabolic F du c lab h) (localChamberParabolic F du c lab' h')

end Parameters

/-- The special-spherical case of the return product in Arthur (2.3.15).
Use `s` in the first factor and `-s` in the second, so both see the same
deformed parameter. Comparison is on a punctured neighbourhood of zero. -/
def EvenOrthogonalSphericalNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (du : F.Carrierˣ)
    (c : EvenOrthogonal.Cuts m) (lab lab' : Coord m → ℤ)
    (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab)
    (h' : SplitBC.IsChamberLabel (b := .sp) c.widen lab')
    (H : Subgroup (points (m - c.last) du)) (U : Subgroup (points m du)),
    IsSpecialMaximalCompact F (m - c.last) du H →
    IsSpecialCompactExtension F du c H U →
  ∀ (z : Option {r : F.Carrier // r ^ 2 = du.val}) (t : Fin (m + 1) → ℂˣ)
    (eta : Option (Quadratic (localWeilGroup F)))
    (L : Type v) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L du.val)
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
    (μF : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (C : ArthurNormalization.Conventions.{u,w} F (baseExtension F)),
    IsSphericalDatum F du z t → IsDiscriminantCharacter F du eta →
    (∀ r ∈ z, ρ = algebraMap F.Carrier L r.val) → IsBaseCharacter F ψ C.ψ →
    ∃ A B : ℂ → ℂ, IsSphericalChamberFactor F h h' U z μF t A ∧
      IsSphericalChamberFactor F h' h U z μF t B ∧
      ∀ᶠ s : ℂ in 𝓝[≠] 0,
        ∀ (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp c.widen)).length →
              ClassicalTits.Lattice (m + 1))
          (X : Weight (m + 1) → Σ n : ℕ,
            LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
          (pair : Weight (m + 1) → Pair.{u,w} F (baseExtension F))
          (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous),
          IsSphericalLeviParameter F du c ρ eta (chamberDeformation F lab lab' t s) X →
          ArthurNormalization.BlockPairs
            (Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du) ρ) X pair →
          A s * B (-s) = chamberNormalizingFactor F hρ C h' h wt pair cont *
            chamberNormalizingFactor F hρ C h h' wt pair cont

end Langlands.Global.EvenOrthogonalGroupScheme
