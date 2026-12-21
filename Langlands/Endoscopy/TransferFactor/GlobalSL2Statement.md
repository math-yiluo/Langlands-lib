# The adelic transfer factor for the quadratic torus of SL₂

Langlands and Shelstad, *On the definition of transfer factors*, §6.1
between (6.1.1) and (6.1.2), give the sign in the SL₂ example. The
normalization here is that of §6.3, from (6.3.1) through the definition
following Lemma 6.3.B. For an adelic image pair the assertion is
$$
\Delta_{\mathbb A}(\gamma_H,\delta)=
\begin{cases}
  1 & \operatorname{Int}(G(\mathbb A))\delta\ \cap G(F)\ne\varnothing,\\
 -1 & \text{otherwise}.
\end{cases}
$$

## The chosen torus and point

`Global.Quadratic.SignStatement` takes a number field $F$, a nonsquare
$d\in F$, $E=F[\eta]/(\eta^2-d)$ and the norm-one torus $H$ of $E/F$.
It uses the [elliptic SL₂ datum](../Data/SL2CorootRestriction.md) of
`Langlands.Endoscopy.Data.SL2EllipticTorus`. A choice of embedding
$E\hookrightarrow\overline F$ and a continuous homomorphism from a
topological group $W$ with dense image in the absolute Galois group
give `endoscopicPoint`, the $s_T$ of `quadraticMatchedTorus` for the
identity identification of the model torus with $H$. Its restriction to
the preimage torus is the pullback of the quadratic sign.

Write $z=a+b\eta$ with norm one and $b\ne0$. The rational section of
$G=\mathrm{SL}_2$ has matrix $\left(\begin{smallmatrix}a&b\\db&a\end{smallmatrix}\right)$.
The model specifies the image subgroup of a maximal torus by the full
centralizer of this section. The statement asserts existence of a
rational torus point $t$ mapping to the section and works for every
such $t$. This specifies the rational image used for $\gamma_H$
without assuming a particular parametrization of the inclusion.
`twist` uses the identity inner twist, the group itself as cover and
trivial discrepancy lifts.

## The value

The [adelic image condition](GlobalInvariant.md) requires conjugacy
to this section over $\overline F\otimes_F\mathbb A_F$. The diagonal
section itself satisfies the condition. For every $\delta$ satisfying
it, `SignStatement` asserts uniqueness and existence of the class
$\mu_T$ of $h\sigma(h)^{-1}$ modulo diagonal points, and
$\mu_T=1$ exactly when `MeetsRational δ`. It also states that
$d(\gamma_H,\delta)=\langle\mu_T,s_{T_{\rm sc}}\rangle$ takes precisely
the indicated sign. These intermediate assertions express the sign
criterion in terms of the single-torus construction of §6.3.

Finally, for every second model and regular section of the same
quadratic torus and every corresponding rational torus point, the
[fixed-embedding factor](AdelicFactor.md) `deltaAt` is evaluated
directly. Its numerator is the value at this rational reference
and its denominator the value at the current pair. The assertion
only concerns the image locus.

The explicit premises come from `Langlands.Stabilization.Elliptic`.
[SL2.RealizationStatement](../../Stabilization/Elliptic/SL2/Realization.md)
supplies the models and the isomorphism $T_{\rm sc}\to T$,
[FirstObstructionStatement](../../Stabilization/Elliptic/FirstObstruction.md)
supplies the regular elliptic rationality criterion, and
[GlobalTorusTateNakayamaStatement](../../Stabilization/Elliptic/AdelicTorusDuality.md)
supplies the global pairing isomorphism.
