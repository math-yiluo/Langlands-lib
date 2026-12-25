# From signs to a cochain on the dual adjoint torus

`endoscopicPair` proves `EndoscopicPairStatement`. We follow the passage
from Lemma 3.1.2 to (3.1.3) of Kaletha, *Covers of reductive groups and
functoriality*, pp. 45–47 of `kaletha-covers-2209-14357-v2`. The lift
calculation uses the convention of (2.6.2) on p. 33.

Characters on $N$ agree if their values on the basis agree
(`EndoscopicPair.basis_ext`). In Lean we pass to integer linear maps with
codomain `Additive ℂˣ` and use basis extensionality. The point built from
a family of values evaluates on each basis vector to the prescribed value
(`EndoscopicPair.adjointPoint_basis`). Acting by $\sigma$ on this point
reindexes the family by $\pi(\sigma)^{-1}$, since the action on characters
uses $\sigma^{-1}$ on $N$. The signs thus give a point of square one, and
the assumed formula on simple coroots gives exactly
$$
c(\sigma)\,{}^\sigma c(\delta)=c(\sigma\delta) f^*z(\sigma,\delta).
$$
At the identity the normalized section induces the identity on root
homomorphisms, so injectivity gives $c(1)=1$. Near any given $\sigma$,
the section and permutation are simultaneously constant. Evaluating the
root identities at $1$ and using injectivity fixes *all* the signs on
that same neighborhood, proving local constancy of $c$.

The images of the basis under $f$ are linearly independent simple
coroots. Since the basis spans, $f$ is injective. The lemma
`Langlands.Topology.exists_complex_character_extension` extends complex
characters along injective homomorphisms, so choice gives a section $g$ of
restriction on characters.
The function $x(\sigma)=g(c(\sigma))g(1)^{-1}$ is a normalized lift.
Local constancy of $c$ suffices for that of $x$. For any lift, restriction
commutes with the dual action by the intertwining equation for $f$.
Applying restriction to the corrected factor therefore gives one by
the displayed equation. Finally the same basis calculation with the
permuted signs identifies the change of signs with multiplication by
$d\,{}^\sigma d^{-1}$.
