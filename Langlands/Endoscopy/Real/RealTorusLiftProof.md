# The outer-equivariant elliptic torus lift

`Langlands.Endoscopy.Real.realTorusLift` proves
[`RealTorusLiftStatement`](RealTorusLiftStatement.md). Write $n=m+1$ and
$T=(\mathbb C^\times)^n$. For every sign character $\chi$ of $W_{\mathbb R}$
with $\chi(j)=(-1)^n$, the proof constructs an injective homomorphism
$$
 f:T\rtimes W_{\mathbb R}\longrightarrow
 \mathrm{SO}_{2n}(\mathbb C)\rtimes_\chi W_{\mathbb R}
$$
over the Weil group. Inverting the last coordinate of $T$ induces the
specified outer action on the special orthogonal part of $f$.

## The action on a pair

Let $D(a)=\operatorname{diag}(a,a^{-1})$ and let $S$ exchange the two
coordinates. For $x=(t,w)$, write $w=zj^e$ with $e\in\{0,1\}$ and set
$\rho=(m,m-1,\ldots,0)$. The representation `block` on pair $i$ applies
`twoDimensionalAction` for `planeCharacter` of weight $\rho_i$ and then
$D(t_i)$. Moving a diagonal $D(u_i)$ through the Weil action replaces
$u_i$ by $u_i^{-1}$ exactly when $e=1$. This is `weil_scale`, which gives
the semidirect product multiplication law. The character takes value one
at $-1$ and takes conjugate arguments to inverse values. Consequently
`block_formula` gives
$$
 B_i(x)=D\bigl(t_i(z/\bar z)^{\rho_i}\bigr)S^e.
$$
In particular the standard action at $(1,j)$ swaps every pair.

Both $D(a)$ and $S$ preserve $uv'+vu'$. In `torusPairs` coordinates
the orthogonal form is the sum of these cross pairings. In the final
plane the coordinates $(r+s,r-s)$ contribute $2(rr'-ss')$. Thus the
product of the $B_i(x)$, transported back by `torusPairs`, gives the
homomorphism `orthogonal` to the full isometry group. The inverse on
each pair is $B_i(x^{-1})$ by multiplicativity.

## Determinant and passage to the L-group

`det_block` computes $\det B_i(x)=(-1)^e$ in `Module.Basis.finTwoProd`.
`det_orthogonal` reindexes the pairs by `finSuccEquiv m` and uses
`LinearMap.det_conj` and `Correspondence.AssemblyDeterminant.det_piMap_fin`
to obtain $((-1)^e)^n$. Every nonzero complex number has a nonzero
square root. Since every element of $\mathbb Z^\times$ squares to one,
$\chi$ is trivial on the complex subgroup. The two Weil normal forms and
the hypothesis on $\chi(j)$ now give $\det(\mathrm{orthogonal}(x))=\chi(w)$
with the sign viewed in $\mathbb C$. This step uses no continuity.

Let $p$ be the right projection from $T\rtimes W_{\mathbb R}$.
`exists_lift` applies [the section equivalence](OrthogonalSectionProof.md)
`orthogonalSection` with this whole source group and character $\chi\circ p$.
It gives a section with the constructed standard action. Composing it with
`SemidirectProduct.map` for the identity on the dual group and $p$ on the
right factor gives $f$. Its right projection is $p$, and the component
used in the standard action is unchanged because the character was pulled
back along $p$.

## Injectivity and the outer action

These two conclusions hold for any `IsEllipticLift f`. A kernel element
has $w=1$. Testing the standard action on the vector whose every pair is
$(1,0)$ then gives $t_i=1$ for every $i$, proving `IsEllipticLift.injective`.

In `torusPairs` the reflection $\epsilon$ exchanges just the final pair.
Its weight is zero, so the Weil operator there is $S^e$ and commutes
with $S$. Since $D(a^{-1})S=SD(a)$, `intertwine_epsilon` gives
$R(\mathrm{ellipticOuter}(x))\epsilon=\epsilon R(x)$ for the standard
realization $R$ of $f$. The Weil projection stays fixed. Thus the same
component, either $1$ or $\epsilon$, occurs on the right of each special
orthogonal factor in $R$. It commutes with $\epsilon$ and cancels, giving
`IsEllipticLift.outer` by `action_neg_one`. The argument includes $m=0$,
when only the final pair occurs.

The setting is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1,
pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Kaletha–Mezo, §5.2, Lemma 5.2.2 and its proof, p. 34
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`),
give the half-sum formula on the complex subgroup and prove equivariance
for an embedding defined using a pinning and character data. The argument
here uses the swaps prescribed by `IsEllipticLift`. Identifying these
swaps with the pinned Tits lift is a separate comparison.
