# Adjoining the retained GL blocks to the residual parameter

`middleParameters` proves
[MiddleParametersStatement](MiddleParameters.md). It applies
`middleParametersOf`, which derives the statement from
[HyperbolicPairStatement](../Parameter/HyperbolicPair.md), to the theorem
`hyperbolicPair` of the module `Parameter.HyperbolicPairProof`.

The proof constructs the intermediate parameter of the induction on $t$ in
the proof of Lemma 6.2.1 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §6.2, pp. 104–105 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). On
p. 105 the residual parameter $\psi_0$ is enlarged by $\psi_i$ and
$c\psi_i^\vee$ for $1\le i\le t-1$. Since each $\psi_i$ is conjugate
self-dual, this adds two copies of each retained block.

## Adding one pair of blocks

The public lemma `MiddleParameters.step` treats one block $b$ fixed by the
catalog involution. Given `HyperbolicPairStatement`, `B.Presents` at every
key and `CatalogConditions B`, it gives for each key $x$ a key $y$ with
group `enlarge x.G (B.C.dim b)` and

$$
\text{blocks}(y)=\text{blocks}(x)+\{b\}+\{b\}.
$$

Take a representative $\rho$ of the parameter of $x$ satisfying the sign
and determinant tests of `Index.Fits`. By the `dual` condition the block
character $\sigma$ of $b$ at the group of $x$ is conjugate self-dual for
`familyConj`. `raiseRep` applies the hyperbolic pair construction to
$\rho$ and $\sigma$ with the sign of the enlarged group: $-1$ for the odd
orthogonal family and $+1$ for the symplectic and even orthogonal
families. These families keep the determinant, including the even
discriminant. In the unitary family the sign
$(-1)^{n-1}$ is unchanged on increasing a positive degree $n$ by an even
integer, and at degree zero no initial sign is needed. The resulting
representative $\tau$ supplies a key of the enlarged group with the same
coefficient field, and

$$
\operatorname{tr}\tau(z)=\operatorname{tr}\rho(z)+2\operatorname{tr}\sigma(z)
$$

in the source coordinates transported by `enlargeSource`.

To compute the block multiset at the new key, `traceAt` uses cyclicity of
the trace to transport the trace formula in `Presents` across conjugate
representatives. The `stable` condition identifies the block traces of the
enlarged group with those of the original group, so the trace formulas at
the two keys and the formula above give, for every source element, equal
sums of block traces over $\text{blocks}(y)$ and over
$\text{blocks}(x)+\{b\}+\{b\}$. In `recover` a multiset gives a finitely
supported vector by summing unit vectors at its labels. By the
`independent` condition the two vectors agree, and their entries are the
multiplicities, so the multisets agree.

## The intermediate key

`repeatPairs` inducts over a multiset $s$ of blocks fixed by the
involution. It gives a key in the same family as $x$, with standard degree
of the same parity, whose block multiset is
$\text{blocks}(x)+s+s$: each application of `step` stays in the family and
adds an even degree.

In `middleParametersOf`, apply `repeatPairs` to the residual key of the
presentation and the multiset of the retained GL blocks, which are fixed by
the involution by `selfDual`. The resulting key is in the family of the
residual key, hence in that of the original key. The balance equation of
the presentation shows that the residual and original keys have standard
degrees of the same parity. The `good` condition now gives both required
equivalences of good types.
