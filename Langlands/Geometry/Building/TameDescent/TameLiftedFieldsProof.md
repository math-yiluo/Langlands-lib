# Tame lifting of the coefficient fields and their integer rings

`Langlands.Geometry.Building.exists_tameLiftedFields` proves
`Langlands.Geometry.Building.TameLiftedFieldsStatement`. The comparison
underlying tame descent is the one in Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), §12.9, proof of Theorem 12.9.2, pp. 464–465,
used in Proposition 12.9.4 (`kaletha-prasad-2023-bruhat-tits-new-approach`,
PDF pp. 495–496). There the compositum is described by a tensor product
over the maximal unramified subextension of $l/F$. Here the proof constructs
the compositum inside a separable closure and computes its degree using
the two normalized orders.

## Constructing the two towers

Write $K=F^{\mathrm{ur}}$ and $L=l^{\mathrm{ur}}$. Embed $l$ into the chosen
separable closure $\Omega$ of $F$ and choose an $l$-isomorphism $j$ from
$\Omega$ to the chosen separable closure of $l$. This allows the original
field $l$ to have an arbitrary underlying type. Both maximal unramified
fields are generated over their base fields by the Teichmüller roots of
unity. If the residue cardinalities are $q$ and $q^d$, a root of order
dividing $q^m-1$ has order dividing $q^{dm}-1$, and every root arising
upstairs occurs downstairs with exponent $dm$. Thus $j$ carries the first
set of generators onto the second. In particular $j(lK)=L$. Restriction
of $j$ gives the map $K\to L$ compatible with the two embeddings of $F$.
For a primitive element $\beta$ of $l/F$, `compositumEquiv` identifies
$M=K(\beta)\subset\Omega$ with $L$ over $K$, proving finiteness.

This generalizes the Teichmüller argument of
`Langlands.Galois.Local.SeparableUnramifiedCompositum`. The change of scalar
fields in `compositumEquiv` uses the equivalence of $l$ with its image in
$\Omega$ and the equality $K(\beta)=K\vee F(\beta)$ over $F$.

## Orders and cyclicity

The two spectral valuations on $\Omega$, one pulled back along $j$, induce
the same valuative relation by uniqueness over $F$. Every nonzero element
of $K$ has the value of an element of $F^\times$. Applying the ramification
hypothesis to that element gives
$\operatorname{ord}_L(j(a))=e\operatorname{ord}_K(a)$ for all
$a\in K^\times$. This is the argument of `TameDescent.MaximalUnramifiedOrder`
with the chosen embedding of $l$.

For $x\in M^\times$, choose $t\in F^\times$ of order
$\operatorname{ord}_L(j(x))$. Then $j(x)^e$ and $j(t)$ have the same order
and therefore the same value. Pulling this equality back to $\Omega$
verifies `IsTamelyRamifiedOverUnramifiedClosure F M` with the given $e$.
The cyclic Galois result of `TorusFiltration.TameGalois` now applies to $M$,
and `compositumEquiv` transports it to $L$.

## Integer rings and degree

Set $A=\mathcal O_K$ and $S=\mathcal O_L$. The valuation comparison gives
$A\to S$. As in `TameDescent.MaximalUnramifiedIntegers`, integrality over
$\mathcal O_F$ is detected by the spectral valuation, also for elements of
$L$ transported back along $j$. Since $A$ is integral over $\mathcal O_F$,
transitivity of integrality identifies $S$ with the integral closure of $A$
in $L$. It is finite free and hence projective over the discrete valuation
ring $A$.

The images of the uniformizers of $F$ and $l$ generate the respective
maximal ideals. The order formula gives equal upper values for the image
of the first and the $e$-th power of the second. In a valuation ring equal
values give equal principal ideals. Thus $\mathfrak m_A S=\mathfrak m_S^e$,
and the multiplicity formula gives ramification index $e$. The residue field
of $A$ is algebraically closed, so the local degree formula from
`TorusFiltration.TameDegree` makes this index the $A$-rank of $S$.
`IsIntegralClosure.rank` identifies that rank with $[L:K]$.

For the coefficient comparison of positive-depth Lie lattices this supplies
both the scalar towers for integral base change and the factor $e$ in the
depth. Comparison of the group models and of their Lie lattices requires
additional arguments.
