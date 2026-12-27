# The local constant in the Whittaker normalization

`Langlands.Endoscopy.TransferFactor.Whittaker.epsilon` supplies the scalar in
[Whittaker](Whittaker.md) from the two splitting tori and a system of local
constants. In ordinary endoscopy the representation of Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §5.3, p. 65, is
$$
V = \big[\mathbb C\otimes_{\mathbb Z}X^*(T_{G,0})\big]
  - \big[\mathbb C\otimes_{\mathbb Z}X^*(T_{H,0})\big].
$$
Here $T_{G,0}$ and $T_{H,0}$ are the tori of the chosen rational splittings.
The same $\varepsilon_L(V,\psi)$ multiplies each of the unnormalized variants
in Kottwitz–Shelstad, *On splitting invariants and sign conventions in endoscopic
transfer*, §5.5, (5.5.1)–(5.5.2).

## The virtual representation

Over a field $F$ with separable closure $K$, take a continuous homomorphism
$q:W\to\operatorname{Gal}(K/F)$. A `GaloisPinningData` supplies a torus over $F$
split by $K$. `torusClass` uses the actual character lattice of its base change
to $K$, with `characterLattice.galoisRepresentation` pulled back by $q$.
The construction also makes sense for torus choices outside a rational splitting.
The formula for the Whittaker normalization uses rational splittings.

The lattice is finite free. A finite splitting field gives an open subgroup
fixing all its characters. The preimage of this subgroup under $q$ lies in the
kernel, which is therefore open (`openKernel`). `complexAction` extends scalars
in each action map, so the same open subgroup acts trivially on the complex
representation. `continuousAction` uses this to establish continuity.
`torusClass` takes the class in the Grothendieck group of continuous finite
dimensional complex representations modulo short exact sequences. `virtualClass`
subtracts the class for $H$ from that for $G$.

## Evaluation

Use the [common closure](../../LocalFactor/CommonClosure.md) of a p-adic field
`B`, a finite intermediate extension `E`, $F=E$ and $W=W_E$. Use the Weil map
for $q$. `epsilon` evaluates `conditionalLanglandsConstant` on `virtualClass`
using the supplied reciprocity family, a system satisfying `NonabelianSystem.IsSystem`,
a nontrivial additive character $\psi$ and a self-dual measure for $\psi$.
It gives a complex unit. Its image in $\mathbb C$ is the parameter `ε` of the
three normalization predicates. This definition does not construct a system
of local constants, choose a measure or characterize the Weil map among
continuous homomorphisms.
