# Characters of the finite levels of the global rigid band

In `Langlands.Endoscopy.Rigid.Global`, `characters` defines the finite
Galois module $M_{E,\dot S_E,N}$ of T. Kaletha, *Global rigid inner forms
and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.3 pp. 26, 28 (3.6)–(3.7), 30–31 (3.11) and Lemma 3.4.1 p. 32.

## Global and local indices

For a number field $F$, `Place F` lists all infinite places and all
height-one primes of its ring of integers. `Completion v` is the actual
completion at either kind of place. Fix `ι : Galois.PlaceEmbeddings F
(AlgebraicClosure F)` once for the whole system. Its component `embedding ι v`
chooses a lift $\dot v$ through an embedding of $\bar F$ into
$\overline{F_v}$. `decomp` is the associated continuous restriction
$\Gamma_v\to\Gamma$ of absolute Galois groups, as in
[PlaceEmbeddings](../../../Galois/RestrictedRamification/PlaceEmbeddings.md).

An `Index` consists of a [level](../Gerbe.md) and a finite set $S$ of places.
The level specifies an open normal subgroup $U=\operatorname{Gal}(\bar F/E)$
and a positive integer $N$. Write $D=\Gamma/U$. `Index.atPlace` uses the
preimage of $U$ under `decomp` and the same $N$. The induced `Index.incl`
embeds the resulting quotient $D_v$ into $D$, identifying the decomposition
subgroup at the chosen lift. Injectivity follows from the definition of
the preimage. For increasing indices `Index.quotMap_incl` proves that the
inclusions commute with the quotient maps by evaluating on representatives.

These definitions work for arbitrary finite $S$ and positive $N$. Application
to the distinguished finite classes requires the full sets, Conditions 3.3.1
and $N\in\mathbb N_S$ of the paper. This module imposes no such arithmetic
conditions and constructs no cohomology class.

## Coordinates and transition maps

`M ι i` is the additive group of the subgroup `characters ι i`. The
coordinate $\phi(v,\theta)=f(\theta,\theta\dot v)$ of Lemma 3.4.1 records
every possible nonzero entry of the matrix on p. 26. We use values in
`AddCircle (1 : ℚ)` $=\mathbb Q/\mathbb Z$ killed by $N$, extended by zero
off $S$. The two equations are

$$
\sum_{\tau\in D_v}\phi(v,\theta\tau)=0,\qquad
\sum_{v\in S}\phi(v,\theta)=0.
$$

Indeed, fixing the column $w=\theta\dot v$ allows precisely the indices
$\theta D_v$, and each row has one possible entry per base place.
Restriction to $S\times D$ injects the group into a finite product of
finite torsion subgroups. The action `M.smul_val` sends $\phi(v,\theta)$
to $\phi(v,\sigma^{-1}\theta)$.

`inflate` implements (3.7) together with the coefficient inclusion when
$N$ divides the larger exponent. With compatible lifts already chosen,
it pulls back the second variable along the quotient map and keeps the
zero extension. In a decomposition sum the multiplicity of each term is
the common fibre size (`sum_pullback` using `Rigid.card_fibre`). The sum
over places is unchanged by zero extension. `inflate_injective` tests on
representatives of the smaller quotient. `inflate_smul` and `inflate_trans`
express equivariance and compatibility over a tower.

## Restriction of characters

`augmentation` is $I_{E_v/F_v,N}$, the subgroup of functions on $D_v$
killed by $N$ and of sum zero. `localize` evaluates $\phi(v,\tau)$ via
`Index.incl`, which gives $f(\tau,\dot v)$ since $\tau$ fixes $\dot v$.
The first equation at $\theta=1$ proves the augmentation condition.
`localize_outside` gives the zero map for $v\notin S$, consistent with
first enlarging $S$. `localize_inflate` proves compatibility with the
local pullback `localInflate` using `Index.quotMap_incl`, and
`localize_smul` gives equivariance under $\Gamma_v$. These are the maps
on characters used to define (3.11).
