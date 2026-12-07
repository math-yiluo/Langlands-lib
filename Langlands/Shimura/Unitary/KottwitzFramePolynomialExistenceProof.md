# Existence of the right-frame Kottwitz polynomial over the field of definition

Module `Langlands.Shimura.Unitary.KottwitzFramePolynomialExistenceProof`.

## Main result

`Langlands.Shimura.KottwitzLocal.framePolynomialExistence σ n hΦ` proves
`FramePolynomialExistenceStatement.{u, v, w, uL, uV} σ n hΦ` (module
`KottwitzSphericalExistenceStatements`) at all five universe parameters. Its binders are those
of the statement's section: the fields `E`, `K`, the algebra `A` with its instances, the
involution `σ`, the rank `n` and the CM type `hΦ`.

The statement says: let `0 < n`. For every prime `p`, unramified chart `c` of rank `n` at
`p`, embedding `θ : ℂ → ℚ̄_p`, signature function `nfun` with `nfun i + nfun ī = n`, field
`L` of characteristic zero, admissible smooth representation `π` over `L` with
`c.IsSphericalIrreducible (AlgebraicClosure L) π`, and square root `s` of `p` in
`L̄ = AlgebraicClosure L`, there is `P ∈ L[X]` with
`IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`: the image of `P` in `L̄[X]` is the
transported Kottwitz polynomial of a normalized Satake parameter of `π`. This is the
rationality of Kottwitz's polynomial `P(π_p, E_v)` over the field of definition of `π_p`,
stated in Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), printed p. 657; the proof uses the trace identity
`tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` of §5, printed p. 662.

## Proof

The theorem is one application of
`framePolynomialExistence_of_parameter_of_sphericalBaseChange` (module
`KottwitzFramePolynomialExistenceReduction`), which derives the statement from two
propositions. Each is proved in its own module:

| hypothesis | proposition | proof | module |
| --- | --- | --- | --- |
| `hpar` | `KottwitzUnramified.SphericalParameterExistenceStatement.{u, v, w, uL, uV, uL} σ n` | `KottwitzUnramified.sphericalParameterExistence σ n` | `KottwitzSphericalParameterProof` |
| `hbc` | `SphericalBaseChangeExistenceStatement.{u, v, w, 0} σ n hΦ` | `sphericalBaseChangeExistence σ n hΦ` | `KottwitzSphericalBaseChangeExistenceProof` |

The first proposition, stated in `KottwitzSphericalParameterStatement`, is the existence of a
principal-series parameter `ξ` with values in an algebraically closed field of characteristic
zero, here `L̄`, for a representation that is spherical and irreducible over that field
(Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33, part 1
(1979), §4.2–4.4). The second, stated in `KottwitzSphericalExistenceStatements`, is the
existence of Kottwitz's test data and spherical base changes `f_j` for every `j > 0`. The
reduction takes it at an arbitrary universe `uU` of the unramified extensions; the proof uses
`uU = 0`, which the type ascription in the proof term fixes.

`KottwitzFramePolynomialExistenceReduction.md` describes the reduction: the parameter `ξ` and
a normalized lift `t` give the monic polynomial `Q` over `L̄` with nonzero constant term; by
`sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf` (module
`KottwitzSphericalTraceParameter`) its `k`-th root power sum is the trace of the Hecke
operator of `f_k` on `π^{K_p}`, an element of `L`; and a monic polynomial over `L̄` whose root
power sums all lie in `L` is the image of a polynomial `P` over `L`.

The declarations are in the namespace `Langlands.Shimura.KottwitzLocal` (and
`Langlands.Shimura.KottwitzUnramified` for the parameter), and the modules under
`Langlands.Shimura.Unitary`. The theorem depends on the axioms `propext`, `Classical.choice`
and `Quot.sound`.
