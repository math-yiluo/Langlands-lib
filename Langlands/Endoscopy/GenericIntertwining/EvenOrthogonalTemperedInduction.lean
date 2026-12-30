import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedInduction
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter

/-! # Tempered induction on the connected even orthogonal groups below a degree bound -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Classical

universe u uP uA v w i g r o a z q

/-- Irreducible constituent of a restricted packet member with tempered standard
parameter `φ₀` on the Weil group used for the general linear factors. -/
def IsTemperedOccurrence {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) (η : Option (Quadratic (localWeilGroup F)))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (evenIndex m η).extension).group ((evenIndex m η).key ψ)).identity.toSubgroup
      ≃ₜ* points m d)
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points m d) V) : Prop :=
  σ.IsIrreducible ∧ IsDiscriminantCharacter F d η ∧
  RepresentsIdentityOccurrence (L.table (evenIndex m η).extension) ((evenIndex m η).key ψ) e σ ∧
    ∃ φ : LRep .nonarchimedean (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).Weil
        (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (evenIndex m η) ψ φ ∧
      ∀ (w : (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).Weil) (x : SL₂),
        φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)

/-- Simultaneous equivalence of the standard parameter to the direct sum of the
inducing parameter spaces, counting each distinct restricted weight once. -/
def IsStandardBlockSum {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {K : Type q} [Field K] [Algebra F.Carrier K]
    (ρ : K) (η : Option (Quadratic (localWeilGroup F)))
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n) :
    Prop :=
  ∃ (e : (Σ χ : ↥(standardWeights (Even.level s ρ)), Fin (X χ.val).1) ≃
        Fin (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree)
    (A : ComplexGL (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree),
    ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
      Matrix.reindex e e (Matrix.blockDiagonal' fun χ => ((X χ.val).2.val t : Matrix _ _ ℂ))

/-- In lower degree each irreducible constituent on the special orthogonal group
has a unique standard tempered class and comes from a discrete representation,
a proper block Levi with discrete residual member, or a wing with only GL blocks.
The split binary torus always uses the last alternative. -/
def TemperedInductionBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ)
    (η : Option (Quadratic (localWeilGroup F))) {K : Type q} [Field K] [CharZero K]
    [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u,uP,uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : ∀ (m : ℕ) (ψ : (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).Param),
      ((L.table (evenIndex m η).extension).group ((evenIndex m η).key ψ)).identity.toSubgroup
        ≃ₜ* points m d) (N : ℕ) : Prop :=
  ∀ m : ℕ, (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree < N →
  ∀ (V : Type z) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (points m d) V)
    (ψ : (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex m η : Classification.Index (Quadratic (localWeilGroup F))).degree),
    IsTemperedOccurrence F m d η L ψ (eL m ψ) φ₀ σ →
    (∀ ψ' φ₀', IsTemperedOccurrence F m d η L ψ' (eL m ψ') φ₀' σ →
      lClassOf φ₀ = lClassOf φ₀') ∧
    ((IsDiscreteModuloCenter σ ∧ (m = 0 → ¬ IsSquare (d : F.Carrier))) ∨
     (∃ (c : Cuts m) (_ : 0 < c.last)
        (ψ' : (evenIndex (m - c.last) η : Classification.Index (Quadratic (localWeilGroup F))).Param)
        (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
        (Y : Type z) (_ : AddCommGroup Y) (_ : Module ℂ Y)
        (π : Representation ℂ (standardParabolic F (⟨c, none⟩ : StandardFlag m d)).M Y)
        (W : c.ends → Type z) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module ℂ (W k))
        (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
        (U : Type z) (_ : AddCommGroup U) (_ : Module ℂ U)
        (σ' : Representation ℂ (points (m - c.last) d) U),
        IsTemperedBlockLeviParameter F (⟨c, none⟩ : StandardFlag m d) ρ cGL L η ψ'
          (eL (m - c.last) ψ') X π τ σ' ∧
        IsDiscreteModuloCenter σ' ∧ IsStandardBlockSum F (⟨c, none⟩ : StandardFlag m d) ρ η φ₀ X ∧
        ∃ T : Representation.IntertwiningMap σ
          ((standardParabolic F (⟨c, none⟩ : StandardFlag m d)).ind π), Function.Injective T) ∨
     (∃ (c : Cuts m) (a : {a : F.Carrier // a ^ 2 = d.val})
        (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
        (Y : Type z) (_ : AddCommGroup Y) (_ : Module ℂ Y)
        (π : Representation ℂ (standardParabolic F (⟨c, some a⟩ : StandardFlag m d)).M Y)
        (W : c.finish.ends → Type z) (_ : ∀ k, AddCommGroup (W k)) (_ : ∀ k, Module ℂ (W k))
        (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
        IsTemperedWingLeviParameter F c a ρ cGL X π τ ∧
        IsStandardBlockSum F (⟨c, some a⟩ : StandardFlag m d) ρ η φ₀ X ∧
        ∃ T : Representation.IntertwiningMap σ
          ((standardParabolic F (⟨c, some a⟩ : StandardFlag m d)).ind π), Function.Injective T))

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
