# Injectivity on torsion coinvariants for a z-extension

`Langlands.Endoscopy.LocalDuality.zExtensionClasses` proves
`ZExtensionClassesStatement`. Let $K$ be a separable closure of a field $F$
and put $\Gamma=\operatorname{Gal}(K/F)$. For a z-extension
$1\to Z\xrightarrow{i}H\xrightarrow{p}G\to 1$, the map
$$
  (\pi_1(H)_\Gamma)_{\mathrm{tors}}\xrightarrow{p_*}
  (\pi_1(G)_\Gamma)_{\mathrm{tors}}
$$
is injective. The proof shows that the kernel on the full coinvariants is
torsion-free. It makes no assertion of surjectivity on torsion.

## The kernel on coinvariants

The private lemma `torsionMap_injective_of_permutation_kernel` starts with
an exact sequence $0\to A\xrightarrow{i}B\xrightarrow{p}C\to 0$ of integral
$\Gamma$-modules. Suppose that $\Gamma$ permutes a basis of $A$ and acts on
$B$ through finitely many operators.

* `CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted` gives torsion-freeness
  of $A_\Gamma$ by choosing one basis vector in each orbit.
* `CoinvariantsNorm.injective_of_finite_range` gives injectivity of
  $i_\Gamma$. In this norm argument, sum the distinct action operators on
  $B$ and choose one lift in $\Gamma$ of each operator. The sum on $B$
  annihilates all action differences. If $[i(a)]=0$, equivariance and
  injectivity of $i$ imply that the sum of the lifted translates of $a$
  vanishes in $A$. In $A_\Gamma$ this sum represents the number of operators
  times $[a]$. The identity is among the operators, so torsion-freeness
  gives $[a]=0$.
* `Representation.Coinvariants.rightExact_of_descent` identifies
  $\ker p_\Gamma$ with the image of $i_\Gamma$. The two maps here are
  `Coinvariants.map`, with their action on representatives given by
  `Coinvariants.map_mk`.

Now take a torsion class $x$ in this kernel and write $x=i_\Gamma(a)$.
For a nonzero integer $n$ killing $x$, injectivity of $i_\Gamma$ gives
$|n|a=0$. Torsion-freeness forces $a=0$, hence $x=0$. Lean applies this
kernel test to `torsionMap p` in multiplicative notation, using `toAdd`
and the subtype value to recover the class in $B_\Gamma$.

## Application to fundamental groups

`centralTorusFundamentalExactness.zExtension` gives the exact sequence for
$A=\pi_1(Z)$, $B=\pi_1(H)$ and $C=\pi_1(G)$. `equivariantFundamentalMap`
bundles each `fundamentalGroupMap` with the Galois equivariance proved by
`algebraicFundamentalGroupMap` at the chosen presentations. Thus `torsionMap`
for the second map is definitionally `reductiveClassesMap` for $p$.

Two results in `Langlands.Geometry.Building.Kottwitz.CentralTorusInertiaInjectivityProof`
apply to the full Galois group here. `fundamentalGroupGalois_finite_range`
uses the finite action on the cocharacters of the chosen maximal torus of
$H$ and passes to the quotient. `IsInducedTorus.exists_permuted_fundamentalGroup_basis`
transports a permutation basis of characters of $Z$ to $K$, dualizes it,
and uses `torusFundamentalComparison_proof` to obtain a permutation basis
of $\pi_1(Z)$. This supplies the lattice comparison needed here independently
of the explicit `TorusFundamentalStatement` premise of the theorem.
