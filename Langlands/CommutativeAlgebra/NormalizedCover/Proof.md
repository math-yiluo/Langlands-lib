# Normalization over a discrete valuation ring

`Langlands.CommutativeAlgebra.NormalizedCover.normalization` proves
[`NormalizationStatement`](../NormalizedCover.md). Let $R$ be a discrete
valuation ring with fraction field $F$, let $C$ be a finite free commutative
$R$-algebra, and suppose that $D=F\otimes_R C$ is étale over $F$. Write $B$
for the integral closure of $R$ in $D$.

## Total fractions and integral elements

The map $C\to D$ sends $c$ to $1\otimes c$. By base change of localization,
$D$ inverts the images in $C$ of the nonzero elements of $R$. These images
are non-zero-divisors since $C$ is free over $R$. Conversely, every
non-zero-divisor of $C$ stays regular in the localization. It becomes a unit
there since $D$ is finite-dimensional over $F$ and hence Artinian. Thus
`IsLocalization.of_le` identifies $D$ as the total ring of fractions of $C$.
In particular $C\to D$ is injective, so its factorization `pullback` into
$B$ is injective as well.

Since $C$ is finite over $R$, it is integral over $R$. A monic equation over
$R$ gives one over $C$, and transitivity gives the converse implication for
integrality. Thus $B$ is also the integral closure of $C$ in $D$, by
`IsIntegralClosure.tower_top`.

## Generic comparison

The map `generic` sends $s\otimes b$ to $s b$. It is surjective by
`generic_pullback`, which gives a section by extending `pullback` to $F$.
For injectivity, regard $F\otimes_R B$ as the localization of the module
$B$ at the nonzero elements of $R$. By clearing a common denominator,
`IsLocalizedModule.injective_of_map_eq` reduces the check to elements
$1\otimes b$. Their images are the elements $b$ themselves in $D$, so
equality of the images implies equality in $B$.

## Finiteness, freeness and rank

By `Algebra.Etale.iff_exists_algEquiv_prod`, $D$ is a finite product of
finite separable field extensions $L_i/F$. Restrict the equivalence to
$R$ and apply `AlgEquiv.mapIntegralClosure` and `integralClosurePiEquiv`
from `StacksFrontier.RingTheory.IntegralClosure.Pi`. This identifies $B$
with the product of the integral closures of $R$ in the $L_i$. Each is
finite over $R$ by `IsIntegralClosure.finite`, since $R$ is Noetherian
and integrally closed and the extensions are separable. The product is
therefore finite over $R$.

As an $F$-vector space, $D$ is torsion-free over $R$, and so is its
subalgebra $B$. A finite torsion-free module over the principal ideal
domain $R$ is free. The generic comparison gives an $F$-linear equivalence
$F\otimes_R B\simeq F\otimes_R C$. Applying `Module.finrank_baseChange`
on both sides gives $\operatorname{rank}_R B=\operatorname{rank}_R C$.

This supplies the finite flat normalization used for the cameral cover in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8, printed p. 49,
paragraph before Proposition 3.8.2 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The algebraic argument allows disconnected generic fibres and requires no
completeness of the base or étaleness on the special fibre.
