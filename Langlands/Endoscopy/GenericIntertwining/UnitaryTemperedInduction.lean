import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedInduction
import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter

/-! # Tempered induction on quasi-split unitary groups below a degree bound -/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
open scoped Classical

attribute [local instance] intermediateAlgebra

universe u u' uP uA v w i g r o a z

/-- An occurrence of a tempered parameter with standard restriction `φ₀` on the
Weil group of the intermediate field used for the general linear factors. -/
def IsTemperedOccurrence {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{u'} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (E' : Extension F) (b : SplitBC.Family) (m : ℕ) (q : Quadratic (localWeilGroup F))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (unitaryIndex q (SplitBC.size b m)).Param)
    (e : ((L.table (unitaryIndex q (SplitBC.size b m)).extension).group
      ((unitaryIndex q (SplitBC.size b m)).key ψ)).X ≃ₜ* points F E b m)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F E') (unitaryIndex q (SplitBC.size b m)).degree)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points F E b m) V) : Prop :=
  q.val.ker = weilSubgroup F E' ∧
  RepresentsOccurrence (L.table (unitaryIndex q (SplitBC.size b m)).extension)
    ((unitaryIndex q (SplitBC.size b m)).key ψ) e σ ∧
  ∃ φ : LRep .nonarchimedean (unitaryIndex q (SplitBC.size b m)).Weil
        (unitaryIndex q (SplitBC.size b m)).degree,
    RepresentsTemperedParameter (unitaryIndex q (SplitBC.size b m)) ψ φ ∧
    ∀ (w : (unitaryIndex q (SplitBC.size b m)).Weil)
      (hw : CoTempered.ground _ w ∈ weilSubgroup F E') (x : SL₂),
      φ.val (w, x) = φ₀.val (⟨CoTempered.ground _ w, hw⟩, x)

/-- The standard parameter on the extension is the direct sum over distinct
restricted weights, including the conjugate-dual blocks and the residual space. -/
def IsStandardBlockSum {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E' : Extension F)
    (b : SplitBC.Family) {m : ℕ} (c : EvenOrthogonal.Cuts m)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F E') (SplitBC.size b m))
    (X : Weight (SplitBC.size b m) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F E') d) :
    Prop :=
  ∃ (e : (Σ χ : ↥(standardWeights (Unitary.level b c)), Fin (X χ.val).1) ≃ Fin (SplitBC.size b m))
    (A : ComplexGL (SplitBC.size b m)),
    ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
      Matrix.reindex e e (Matrix.blockDiagonal' fun χ => ((X χ.val).2.val t : Matrix _ _ ℂ))

/-- For a fixed parity below `N`, a tempered packet member has a unique standard
class on the extension. It is discrete modulo center or embeds in normalized smooth
induction from tempered GL blocks and a discrete packet member of the smaller group. -/
def TemperedInductionBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{u'} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (E' : Extension F) (κ : E'.field ≃ₐ[Padic p] E.Carrier) (b : SplitBC.Family)
    (cGL : FullMap.{u',uP,uA} E) (q : Quadratic (localWeilGroup F))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : ∀ (m : ℕ) (ψ : (unitaryIndex q (SplitBC.size b m)).Param),
      ((L.table (unitaryIndex q (SplitBC.size b m)).extension).group
        ((unitaryIndex q (SplitBC.size b m)).key ψ)).X ≃ₜ* points F E b m)
    (N : ℕ) : Prop :=
  ∀ m : ℕ, SplitBC.size b m < N →
  ∀ (V : Type z) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points F E b m) V)
    (ψ : (unitaryIndex q (SplitBC.size b m)).Param)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F E') (unitaryIndex q (SplitBC.size b m)).degree),
    IsTemperedOccurrence F E E' b m q L ψ (eL m ψ) φ₀ σ →
    (∀ ψ' φ₀', IsTemperedOccurrence F E E' b m q L ψ' (eL m ψ') φ₀' σ →
      lClassOf φ₀ = lClassOf φ₀') ∧
    (IsDiscreteModuloCenter σ ∨
      ∃ (c : EvenOrthogonal.Cuts m) (_ : 0 < c.last)
        (ψ' : (unitaryIndex q (SplitBC.size b (m - c.last))).Param)
        (X : Weight (SplitBC.size b m) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F E') d)
        (Y : Type z) (_ : AddCommGroup Y) (_ : Module ℂ Y)
        (π : Representation ℂ (standardParabolic F E b c).M Y)
        (W : c.ends → Type z) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module ℂ (W k))
        (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k))
        (U : Type z) (_ : AddCommGroup U) (_ : Module ℂ U)
        (σ' : Representation ℂ (points F E b (m - c.last)) U),
        IsTemperedLeviParameter F E E' κ b c cGL q L ψ' (eL (m - c.last) ψ') X π τ σ' ∧
        IsDiscreteModuloCenter σ' ∧ IsStandardBlockSum F E' b c φ₀ X ∧
        ∃ T : Representation.IntertwiningMap σ ((standardParabolic F E b c).ind π),
          Function.Injective T)

end Langlands.Endoscopy.QuasiSplitUnitary
