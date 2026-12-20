import Langlands.Endoscopy.Parameter.GammaCancellation
import Langlands.Endoscopy.Parameter.GlobalGL

/-! # The monodromy factor of a block-diagonal L-parameter

For an L-parameter conjugate to a block-diagonal sum of blocks
`τ |·|^(c/2) ⊠ S_d`, with each `τ` trivial on the Deligne factor, the monodromy
factor of `GammaCancellation` is a product over the blocks and over the Frobenius
eigenvalues on the inertia invariants of each `τ`. Together with
`normalizedGamma_div`, this computes quotients of normalized gamma factors whose
infinitesimal parameters are conjugate (AGIKMS, Appendix A.1).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.LocalFactor.WeilDeligne

universe u v

/-- The monodromy factor of one block `S_d` twisted by a Frobenius eigenvalue `z`,
with `T = q^(-s)` and `R = √q`: the quotient determinant `(-R T z)^(d-1)` times
`L(1+s)/L(s)` for the kernel eigenvalue `z R^(1-d)`. -/
def blockTerm (q : ℝ) (z : ℂ) (d : ℕ) (s : ℂ) : ℂ :=
  let R := (Real.sqrt q : ℂ)
  let T := Complex.exp (-s * Real.log q)
  (-(R * T * z)) ^ (d - 1) * (1 - z * T / R ^ (d - 1)) / (1 - z * T / R ^ (d + 1))

section Blocks
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- The eigenvalues, with multiplicity, of the chosen geometric Frobenius on the
inertia-fixed monodromy kernel of the Artin-convention pair of `τ`. -/
def weilSpectrum {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) : Multiset ℂ :=
  (kernelOperator (artinFactorPair.{u,v} F E τ) (inertia F E)
    (parameterFrobenius F E).val).charpoly.roots

/-- The block `τ |·|^(c/2) ⊠ S_d` in the coordinates `Fin h × Fin d`: the Weil
factor of `τ`, the `c`-th power of the square root of the Artin norm, and the
Library's matrix entries of `S_d` on the Deligne factor. -/
def blockEntry {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (c : ℤ) (d : ℕ+)
    (t : weilSubgroup F E × SL₂) (x y : Fin h × Fin d) : ℂ :=
  (τ.val (t.1, 1)).val x.1 y.1 * ((artinNorm F E).half t.1 : ℂ) ^ c *
    GlobalGL.arthurEntry d t.2 x.2 y.2

/-- The block-diagonal sum of the blocks `τ i |·|^(c i / 2) ⊠ S_(d i)`. -/
def blockFamily {r : ℕ} {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (t : weilSubgroup F E × SL₂) :
    Matrix (Σ i, Fin (h i) × Fin (d i)) (Σ i, Fin (h i) × Fin (d i)) ℂ :=
  Matrix.blockDiagonal' fun i => blockEntry F E (τ i) (c i) (d i) t

end Blocks

/-- The monodromy factor of an L-parameter conjugate to a block-diagonal sum of
blocks `τ i |·|^(c i / 2) ⊠ S_(d i)`, each `τ i` trivial on the Deligne factor, is
the product over the blocks and over `z` in the Weil spectrum of `τ i` of the
block term at `z q^(-c i / 2)`, at every argument. -/
def BlockGammaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N r : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N) {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N) (g : ComplexGL N),
    (∀ i (x : SL₂), (τ i).val (1, x) = 1) →
    (∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val =
      Matrix.reindex e e (blockFamily F E τ c d t) * (g : Matrix (Fin N) (Fin N) ℂ)) →
    ∀ s : ℂ, monodromyFactor.{u,v} F E φ s =
      ∏ i, ((weilSpectrum.{u,v} F E (τ i)).map fun z =>
        blockTerm (residueCardinality F E)
          (z * (Real.sqrt (residueCardinality F E) : ℂ) ^ (-c i)) (d i) s).prod

end Langlands.Endoscopy.Parameter
