import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.Principal.GeometricVariation
import Langlands.HarmonicAnalysis.Basic
import Langlands.LocalField.ResidueNormalization
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Langlands.Endoscopy.Tempered.DirectProduct
open SimultaneousTransfer Principal HarmonicAnalysis

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The projections to the geometric complexes and the dual axis inclusions.
The selected cycles may be changed by boundaries. -/
structure PairingBlocks (p : PairingTerm F) (q : ι → PairingTerm F) where
  proj : ∀ i, p.X.Map (q i).X
  axis : ∀ i, (q i).Y.Map p.Y
  adjoint : ∀ i, TorusComplex.Natural (proj i) (axis i) p.pairing (q i).pairing
  one : p.Y.regular 1
  mul : ∀ a b, p.Y.regular a → p.Y.regular b → p.Y.regular (a * b)
  left : ∀ i, ∃ u, (proj i).push p.geometric = (q i).geometric * (q i).X.boundary u
  right : ∃ v, p.dual = (∏ i, (axis i).push (q i).dual) * p.Y.boundary v

/-- Each restricted-root orbit belongs to a unique factor, with its field,
root type, two norm values, a-datum and character unchanged. -/
structure RootBlocks (r : RootProduct F) (s : ι → RootProduct F) where
  orbit : r.Orbit ≃ Σ i, (s i).Orbit
  terms : ∀ i j, r.term (orbit.symm ⟨i,j⟩) = (s i).term j

/-- A finite-image Galois action in a basis of a complexified character lattice. -/
structure LatticeAction (F : Type u) [Field F] where
  B : Type u
  [fin : Fintype B]
  [dec : DecidableEq B]
  action : GaloisSide F →* Matrix B B ℂ
  finite : Set.Finite (Set.range action)

attribute [instance] LatticeAction.fin LatticeAction.dec

structure ActionBlocks (a : LatticeAction F) (b : ι → LatticeAction F) where
  index : a.B ≃ Σ i, (b i).B
  block : ∀ σ, Matrix.reindex index index (a.action σ) =
    Matrix.blockDiagonal' (fun i => (b i).action σ)

/-- Langlands' local constant at a fixed additive character, on a supplied
additive group of virtual Galois characters. Values elsewhere are immaterial. -/
structure Epsilon (F : Type u) [Field F] [TopologicalSpace F] where
  ψ : UnitaryAdditiveCharacter F
  domain : AddSubgroup (GaloisSide F → ℂ)
  value : (GaloisSide F → ℂ) → ℂˣ
  zero : value 0 = 1
  add : ∀ x y, x ∈ domain → y ∈ domain → value (x + y) = value x * value y

/-- The virtual representation of KS §5.3 uses fixed characters on the source. -/
structure WhittakerData (F : Type u) [Field F] where
  fixedSource : LatticeAction F
  target : LatticeAction F
  rank : Fintype.card fixedSource.B = Fintype.card target.B

def WhittakerData.character (d : WhittakerData F) : GaloisSide F → ℂ :=
  fun σ => (d.fixedSource.action σ).trace - (d.target.action σ).trace

/-- Matrix of the difference from the identity on the Lie quotient by the
full torus in KS §4.5. -/
structure LieQuotient (F : Type u) [Field F] where
  B : Type u
  [fin : Fintype B]
  [dec : DecidableEq B]
  difference : Matrix B B F
  regular : difference.det ≠ 0

attribute [instance] LieQuotient.fin LieQuotient.dec

structure LieBlocks (a : LieQuotient F) (b : ι → LieQuotient F) where
  index : a.B ≃ Σ i, (b i).B
  block : Matrix.reindex index index a.difference =
    Matrix.blockDiagonal' (fun i => (b i).difference)

def LieQuotient.root (a : LieQuotient F) : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a.difference.det)

/-- Per-pair input to the corrected absolute formula. -/
structure Pieces (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  splitting : PairingTerm F
  roots : RootProduct F
  inv : PairingTerm F
  sourceLie : LieQuotient F
  targetLie : LieQuotient F

def Pieces.reduced (p : Pieces F) (ε : Epsilon F) (d : WhittakerData F) : ℂˣ :=
  FixedFactors.artin ⟨ε.value d.character, p.splitting.pairing.pair p.splitting.geometric
    p.splitting.dual, p.roots.deltaII, 1⟩ (p.inv.pairing.pair p.inv.geometric p.inv.dual)

def Pieces.absolute (p : Pieces F) (ε : Epsilon F) (d : WhittakerData F) : ℂ :=
  (p.reduced ε d : ℂ) * (p.sourceLie.root / p.targetLie.root)

structure PieceBlocks (p : Pieces F) (q : ι → Pieces F) where
  splitting : PairingBlocks p.splitting (fun i => (q i).splitting)
  roots : RootBlocks p.roots (fun i => (q i).roots)
  inv : PairingBlocks p.inv (fun i => (q i).inv)
  source : LieBlocks p.sourceLie (fun i => (q i).sourceLie)
  target : LieBlocks p.targetLie (fun i => (q i).targetLie)

/-- Product of absolute factors and the compatibility with the relative
formula when supplied on the individual matching loci. -/
def WhittakerProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {ι : Type u} [Fintype ι] [DecidableEq ι],
    (∀ (p : PairingTerm F) (q : ι → PairingTerm F), PairingBlocks p q →
      p.deltaImp = ∏ i, (q i).deltaImp) ∧
    (∀ (a : LieQuotient F) (b : ι → LieQuotient F), LieBlocks a b →
      a.root = ∏ i, (b i).root) ∧
    ∀ (ε : Epsilon F) (d : WhittakerData F) (e : ι → WhittakerData F),
      (∀ i, (e i).character ∈ ε.domain) →
      ActionBlocks d.fixedSource (fun i => (e i).fixedSource) →
      ActionBlocks d.target (fun i => (e i).target) →
      (d.character ∈ ε.domain ∧ ε.value d.character = ∏ i, ε.value (e i).character) ∧
      (∀ (p : Pieces F) (q : ι → Pieces F), PieceBlocks p q →
        p.reduced ε d = ∏ i, (q i).reduced ε (e i) ∧
        p.absolute ε d = ∏ i, (q i).absolute ε (e i)) ∧
      ∀ {D : ι → Type u} (p : (∀ i, D i) → Pieces F) (q : ∀ i, D i → Pieces F)
        (b : Bifactor F (∀ i, D i)) (c : ∀ i, Bifactor F (D i)),
        (∀ x, Nonempty (PieceBlocks (p x) (fun i => q i (x i)))) →
        (∀ x, Nonempty (RootBlocks (b.roots x) (fun i => (c i).roots (x i)))) →
        (∀ x y, Nonempty (PairingBlocks (b.cycles x y) (fun i => (c i).cycles (x i) (y i)))) →
        (∀ i, (c i).IsFactor (fun x => (q i x).reduced ε (e i))) →
        b.IsFactor (fun x => (p x).reduced ε d)

end Langlands.Endoscopy.Tempered.DirectProduct
