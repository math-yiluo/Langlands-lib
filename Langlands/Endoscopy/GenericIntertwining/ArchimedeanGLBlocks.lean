import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocks
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.RealReductive.Representation

/-! # Central action of signed blocks from archimedean general linear blocks

This file states the archimedean analogue of `ClassicalGLBlocksStatement`: the signed block
tests of `ClassicalCentralBlocksStatement` at `t = -1` for a representation of a subgroup of a
realized classical group, from actual representations of `GL_s(ℝ)` and `GL_s(ℂ)` attached to
Langlands parameters. The use of the general linear correspondence follows AGIKMS,
arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 153–155. For the archimedean
correspondences see Knapp, *Local Langlands correspondence: the archimedean case*.
`IsRealLanglandsParameter` uses (3.1)–(3.5) and Theorem 2, pp. 401–403, with the real
exponent order explained in `RealGenericParameterReduction`. `IsComplexLanglandsParameter`
uses §4, (4.1)–(4.5) and Theorems 4–5, pp. 405–406.

`ArchimedeanGLBlocks.realGenerators` and `ArchimedeanGLBlocks.complexGenerators` are the
vectors coming from such general linear blocks, and `ArchimedeanGLBlocksStatement` asserts that
when they span, every split central cocharacter at `-1` acts by the value of `τ`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits CentralBlocks Aubert.General
open Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open Langlands.RealReductive
open scoped Classical Matrix.Norms.Operator

-- As in `Langlands.Representation.Archimedean.GeneralLinear`: the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

universe v b l g d

namespace ArchimedeanGLBlocks

variable {M : Type g} [Group M] {V : Type d} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- Vectors coming from actual representations of `GL_s(ℝ)`: the vectors `f x` for a Hilbert
representation `σ` of `GL_s(ℝ)` that is topologically irreducible or has dense smooth
`O(s)`-finite vectors, infinitesimally equivalent to an irreducible block with Langlands
parameter `ds`, together with a homomorphism `ι` from a subgroup of `GL_s(ℝ)` containing `-1`
with `ι(-1) = m`, a character `χ` of that subgroup with `χ(-1) = 1`, and a linear map `f`
intertwining `σ ⊗ χ` with `π ∘ ι`, where `τ` takes the value of the determinant of the standard
Weil parameter of `ds` at `j` on `y` or on `-y`. -/
def realGenerators (π : Representation ℂ M V) (m : M) (τ : Lattice n →+ Additive ℂˣ)
    (y : Lattice n) : Set V :=
  {z | ∃ (s : ℕ) (H : Subgroup (Langlands.GeneralLinear s ℝ))
      (hH : (-1 : Langlands.GeneralLinear s ℝ) ∈ H) (ι : H →* M) (χ : H →* ℂˣ)
      (σ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear s ℝ)) (bl : Block ℝ s)
      (ds : List RealBlock) (f : σ.Space →ₗ[ℂ] V) (x : σ.Space),
    ι ⟨-1, hH⟩ = m ∧ χ ⟨-1, hH⟩ = 1 ∧
    IsIrreducibleGKModule bl.gkRep bl.gkLie ∧ IsRealLanglandsParameter bl ds ∧
    IsInfinitesimallyEquivalent (matrixModel ℝ s) σ.action (unitaryCompact ℝ s) bl.space ∧
    (σ.IsIrreducible ∨
      Dense (kFiniteSmoothVectors (matrixModel ℝ s) σ.action (unitaryCompact ℝ s) :
        Set σ.Space)) ∧
    (((τ y).toMul : ℂ) = (realModel ds).val.determinantCharacter RealWeil.j ∨
      ((τ (-y)).toMul : ℂ) = (realModel ds).val.determinantCharacter RealWeil.j) ∧
    (∀ (h : H) (w : σ.Space), π (ι h) (f w) = (χ h : ℂ) • f (σ.action h w)) ∧ f x = z}

/-- Vectors coming from actual representations of `GL_s(ℂ)`, as in `realGenerators`, where `τ`
takes the value of the determinant of the standard Weil parameter of `ds` at `-1 ∈ ComplexWeil`
on `y` or on `-y`. -/
def complexGenerators (π : Representation ℂ M V) (m : M) (τ : Lattice n →+ Additive ℂˣ)
    (y : Lattice n) : Set V :=
  {z | ∃ (s : ℕ) (H : Subgroup (Langlands.GeneralLinear s ℂ))
      (hH : (-1 : Langlands.GeneralLinear s ℂ) ∈ H) (ι : H →* M) (χ : H →* ℂˣ)
      (σ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear s ℂ)) (bl : Block ℂ s)
      (ds : List ComplexCharacterData) (f : σ.Space →ₗ[ℂ] V) (x : σ.Space),
    ι ⟨-1, hH⟩ = m ∧ χ ⟨-1, hH⟩ = 1 ∧
    IsIrreducibleGKModule bl.gkRep bl.gkLie ∧ IsComplexLanglandsParameter bl ds ∧
    IsInfinitesimallyEquivalent (matrixModel ℂ s) σ.action (unitaryCompact ℂ s) bl.space ∧
    (σ.IsIrreducible ∨
      Dense (kFiniteSmoothVectors (matrixModel ℂ s) σ.action (unitaryCompact ℂ s) :
        Set σ.Space)) ∧
    (((τ y).toMul : ℂ) = (complexModel ds).val.determinantCharacter (-1) ∨
      ((τ (-y)).toMul : ℂ) = (complexModel ds).val.determinantCharacter (-1)) ∧
    (∀ (h : H) (w : σ.Space), π (ι h) (f w) = (χ h : ℂ) • f (σ.action h w)) ∧ f x = z}

/-- The vectors coming from real or complex general linear blocks. -/
def generators (π : Representation ℂ M V) (m : M) (τ : Lattice n →+ Additive ℂˣ)
    (y : Lattice n) : Set V :=
  realGenerators.{v, g, d} π m τ y ∪ complexGenerators.{v, g, d} π m τ y

end ArchimedeanGLBlocks

/-- The signed block tests of `ClassicalCentralBlocksStatement` at `-1`, for a representation
of a subgroup `H` of `G`, from actual archimedean general linear blocks: if for every nonzero
signed block cocharacter some element of `H` realizing it at `-1` is such that the vectors
coming from actual representations of `GL_s(ℝ)` or `GL_s(ℂ)` with the matching determinant
span, then every split central cocharacter at `-1` lies in `H` and acts by the value of `τ`. -/
def ArchimedeanGLBlocksStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n)
    {B : Type b} [Field B] {K : Type l} [Field K] [Algebra B K]
    {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
    (h : U.Realizes L D B) (τ : Lattice n →+ Additive ℂˣ) (H : Subgroup G)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V),
    (∀ i : Fin n, coord L i ≠ 0 → ∃ m : H,
      U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom (-1)) ∧
      Submodule.span ℂ (ArchimedeanGLBlocks.generators.{v, g, d} σ m τ (block L i)) = ⊤) →
    ∀ y : L.splitCenter, ∃ hy : ((Frame.eval h y (-1) : D.M) : G) ∈ H,
      ∀ x, σ ⟨_, hy⟩ x = ((τ y.val).toMul : ℂ) • x

end Langlands.Endoscopy.GenericIntertwining
