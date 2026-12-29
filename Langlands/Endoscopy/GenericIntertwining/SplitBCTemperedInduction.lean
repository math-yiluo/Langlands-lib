import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-! # Tempered induction and the standard parameter in lower degree -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory

universe u z

/-- An irreducible representation square integrable for some quotient Haar measure. -/
def IsDiscreteModuloCenter {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type z} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) : Prop :=
  π.IsIrreducible ∧
    ∃ (_ : MeasurableSpace (G ⧸ Subgroup.center G)) (_ : BorelSpace (G ⧸ Subgroup.center G))
      (ν : Measure (G ⧸ Subgroup.center G)) (_ : ν.IsHaarMeasure),
      IsSquareIntegrableModCenter π ν

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.SplitBC

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
open scoped Classical

universe u uP uA v w i g r o a z

/-- An occurrence in the packet of a tempered parameter with standard representation
`φ₀`, expressed on the same Weil group as the inducing parameters. -/
def IsTemperedOccurrence {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family)
    (m : ℕ) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (b.index m).extension).group ((b.index m).key ψ)).X ≃ₜ* points b m F.Carrier)
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points b m F.Carrier) V) :
    Prop :=
  RepresentsOccurrence (L.table (b.index m).extension) ((b.index m).key ψ) e σ ∧
    ∃ φ : LRep .nonarchimedean (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Weil
        (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (b.index m) ψ φ ∧
      ∀ (w : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Weil) (x : SL₂),
        φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)

/-- The standard representation of a tempered parameter is the direct sum of the
restricted weight spaces of the inducing parameter. Each distinct weight occurs once
in the index set, with its full space as summand. -/
def IsStandardBlockSum {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family)
    {m : ℕ} (c : EvenOrthogonal.Cuts m)
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree)
    (X : Weight m → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d) :
    Prop :=
  ∃ (e : (Σ χ : ↥(standardWeights (BC.level b c)), Fin (X χ.val).1) ≃
        Fin (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree)
    (A : ComplexGL (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree),
    ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
      Matrix.reindex e e (Matrix.blockDiagonal' fun χ => ((X χ.val).2.val t : Matrix _ _ ℂ))

/-- On the concrete groups of standard degree below `N`, the standard parameter class
of a tempered packet occurrence is unique. Each such representation is discrete modulo
the center or embeds in normalized induction from tempered general linear blocks and
a discrete packet member of a smaller group, with compatible standard parameter. -/
def TemperedInductionBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family)
    (cGL : FullMap.{u,uP,uA} F) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : ∀ (m : ℕ) (ψ : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Param),
      ((L.table (b.index m).extension).group ((b.index m).key ψ)).X ≃ₜ* points b m F.Carrier)
    (N : ℕ) : Prop :=
  ∀ m : ℕ, (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree < N →
  ∀ (V : Type z) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points b m F.Carrier) V)
    (ψ : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree),
    IsTemperedOccurrence F b m L ψ (eL m ψ) φ₀ σ →
    (∀ ψ' φ₀', IsTemperedOccurrence F b m L ψ' (eL m ψ') φ₀' σ →
      lClassOf φ₀ = lClassOf φ₀') ∧
    (IsDiscreteModuloCenter σ ∨
      ∃ (c : EvenOrthogonal.Cuts m) (_ : 0 < c.last)
        (ψ' : (b.index (m - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
        (X : Weight m → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
        (Y : Type z) (_ : AddCommGroup Y) (_ : Module ℂ Y)
        (π : Representation ℂ (standardParabolic (b := b) F c).M Y)
        (W : c.ends → Type z) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module ℂ (W k))
        (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
        (U : Type z) (_ : AddCommGroup U) (_ : Module ℂ U)
        (σ' : Representation ℂ (points b (m - c.last) F.Carrier) U),
        IsTemperedLeviParameter F b c cGL L ψ' (eL (m - c.last) ψ') X π τ σ' ∧
        IsDiscreteModuloCenter σ' ∧ IsStandardBlockSum F b c φ₀ X ∧
        ∃ T : Representation.IntertwiningMap σ ((standardParabolic (b := b) F c).ind π),
          Function.Injective T)

end Langlands.Endoscopy.SplitBC
