import Langlands.Endoscopy.Classification.LateSmaller
import Mathlib.Data.Multiset.Powerset

/-! # Finite lower Hecke classes for a fixed pair of groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical TensorProduct
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum
universe u

namespace Late
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F}

/-- A fixed lower group and embedding twist, before specifying the Hecke class. -/
structure LowerGroup (R : HeckeRanks F K A) (N : ℕ) where
  n : ℕ
  lt : n < N
  G : HeckeSimple F K A n
  mem : G ∈ R n
  τ : HeckeRelabel A

namespace LowerGroup
variable {R : HeckeRanks F K A} (L : LowerGroup R N)

abbrev Label := {t : ℝ // 0 ≤ t} × ↥(L.G.Z.U.CA L.G.Z.D)

def lower (a : L.Label) : HeckeLower R N :=
  ⟨L.n, L.lt, L.G, L.mem, a.1.val, a.1.property, a.2, L.τ⟩

end LowerGroup

/-- `HeckeParameter.Factors` data at one class, indexed by pairs of labels
on two fixed groups. The product expansion need not have finite index set. -/
structure ClassProduct (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (t : ℝ)
    (c : Z.U.CA Z.D) (σ : HeckeData.Symmetries F Y.G)
    (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D) where
  L : LowerGroup R N
  M : LowerGroup R N
  rank : L.n + M.n = N
  pairs : Set (L.Label × M.Label)
  tensor : ∀ i : pairs, Y.D.symmetric σ →ₗ[ℂ]
    (L.lower i.val.1).SymmetricTests ⊗[ℂ] (M.lower i.val.2).SymmetricTests
  reads : ∀ i : pairs, ∀ s ∈ (L.lower i.val.1).summands, ∀ r ∈ (M.lower i.val.2).summands,
    P.Reads t c (fun k => P.arch s k + P.arch r k) (fun b => P.poly s b * P.poly r b)
  series : ∀ f : Y.D.symmetric σ, HasSum (fun i : pairs =>
    (L.lower i.val.1).pairing (M.lower i.val.2) (tensor i f)) (Y.component q W c ⟨f.val, f.property.1⟩)

namespace ClassProduct
variable {P : HeckeParameter Z K A N} {R : HeckeRanks F K A} {ψ : LinearParameters A N}
    {σ : HeckeData.Symmetries F Y.G} {q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D} {W : Y.U.ClassParts Y.D}

def fibre (D : ClassProduct P R (P.t ψ) (P.c ψ) (Y := Y) σ q W) (f : Y.D.symmetric σ) :
    ProductFibre P R ψ where
  I := D.pairs
  left i := D.L.lower i.val.1
  right i := D.M.lower i.val.2
  tests i := D.tensor i f
  rank _ := D.rank
  reads := D.reads

end ClassProduct
end Late

/-- Lower classes at the ambient parameter inject into its block decompositions.
One finite selection works for all symmetric tests. -/
def LateLowerClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A)
    (σ : HeckeData.Symmetries F Y.G) (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D),
    (∀ t, (∀ c, Nonempty (Late.ClassProduct P R t c (Y := Y) σ q W)) →
      P.Factors R t (Y := Y) σ q W) ∧
    ∀ (ψ : LinearParameters A N), R.Below N → P.Separates → Function.Injective P.c →
    ∀ D : Late.ClassProduct P R (P.t ψ) (P.c ψ) (Y := Y) σ q W,
    ∃ (S : Finset D.pairs) (split : ↥S ↪ ↥ψ.val.val.powerset.toFinset),
      (∀ i : S, (D.L.lower i.val.val.1).summands = { (split i).val } ∧
        (D.M.lower i.val.val.2).summands = { ψ.val.val - (split i).val }) ∧
      ∀ f : Y.D.symmetric σ, let Q := D.fibre f
        (∀ i, i ∈ S ↔ Q.Fits i) ∧ (∀ i ∉ S, Q.term i = 0) ∧
        HasSum Q.term (Y.component q W (P.c ψ) ⟨f.val, f.property.1⟩) ∧
        Y.component q W (P.c ψ) ⟨f.val, f.property.1⟩ = ∑ i ∈ S, Q.term i

end Langlands.Endoscopy.Classification
