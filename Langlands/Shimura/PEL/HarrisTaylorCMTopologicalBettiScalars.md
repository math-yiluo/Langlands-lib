# Scalar comparisons of sections on opens of a complex Harris level

`Langlands.Shimura.PEL.HarrisTaylorCMTopologicalBettiScalars` works on the space
`X_U(ℂ) ≅ I × Sh_U(ℂ)` of complex points of a Harris level, with the complex
uniformization `u`. It considers two sheaves there:
- the integral coefficient sheaf `cmHarrisTopologicalIntegralCoefficientSheaf`,
  the limit of the analytic torsion coefficient sheaves;
- the replicated rational Betti sheaf, which is `cmHarrisLocalSystem` on every
  copy of `Sh_U(ℂ)` (`DiscreteProductModuleSheaf.replicatedSheaf`).

For a place `λ` of `K` above `p`, it compares their sections over an open after
extension of scalars to `K_λ`. It assumes `[LocallyConnectedSpace C.Domain]`.

The declarations take the parameters of the Harris coefficient systems on a level: the
unitary data `D`, the charts `C`, the statement hypotheses of the Weil-level tower
(`preservation` through `htor`), the representability `q`, the complex uniformization `u`,
the small level `U`, the representation `ρ` over a number field `K`, the finite place `p`,
and the hypotheses `existence`, `geometry` and `hRigid` (existence and geometry of
relative dual schemes and coarse rigidity at the level `U`).

## Main declarations

- `cmHarrisTopologicalRationalBettiSectionsIso O`: the sections of the replicated
  rational Betti sheaf over an open `O` of `X_U(ℂ)` are the product, over the
  copies `j`, of the rational Betti sections `cmHarrisLocalSections` over the
  open `cmHarrisCoefficientComponentOpen … O j` induced on the copy.
- `cmHarrisTopologicalBettiSectionsScalarIso l O hconn hI hB`: a `K_λ`-linear
  equivalence between two scalar extensions:
  - the sections over `O` of the integral coefficient sheaf, extended along
    `harrisCoefficientComponentMap K p l`;
  - the sections over `O` of the replicated rational Betti sheaf, extended along
    `K → K_λ`.

  The hypotheses: every induced open is preconnected (`hconn`), and integral and
  rational evaluation are bijective at every point over it (`hI`, `hB`).
- `cmHarrisTopologicalBettiSectionsScalarIso_restrict`: this equivalence commutes
  with restriction to a smaller open satisfying the same hypotheses.

## Proof

The integral sections over `O` are the product over the copies of the integral
Betti sections over the induced opens (`cmHarrisTopologicalIntegralSectionsIso`).
The rational sections are the corresponding product of rational Betti sections
(`replicatedSheafSectionsIso`, followed on each factor by the inverse of the
sheafification unit, `cmHarrisLocalSystemPresheafIso`). Scalar
extension is first converted to a tensor product
(`Langlands.Scheme.Modules.extendScalarsAlgebraEquiv`), and tensor products
commute with finite products (`TensorProduct.piRight`). On each factor the two
scalar extensions are identified by `cmHarrisBettiLocalScalarIso`
(`Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSections`). Both product
decompositions commute with restriction, and so does
`cmHarrisBettiLocalScalarIso` (`cmHarrisBettiLocalScalarIso_restrict`); hence so
does the assembled equivalence.

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.2, printed pp. 94–96, construct the integral and torsion coefficient systems
from a lattice stable under the level; R. E. Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §1, printed
p. 655, attaches to the representation the rational Betti local system, modelled in the
Library by `cmHarrisLocalSystem`; the double quotient `Sh_U(ℂ)` is that of Harris–Taylor
§III.1, printed p. 92. The comparison of the two scalar extensions is derived from these
definitions and is not stated in the sources.
