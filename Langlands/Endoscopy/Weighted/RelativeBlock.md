# Equisingularity and the relative discriminant

The equisingular comparison in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186, enters the
diagonal term of II.4.5, pp. 304–305. `RelativeBlock` gives a derived
criterion for the nonvanishing required by the block calculation in
`OrbitalSlices`. The determinants here take values in the ground field,
before taking an absolute value or a square root.

Let $G$ be an affine group scheme over a field $K$, let $i:T\to G$ be a
homomorphism from a commutative group scheme, and let $\sigma$ be an
automorphism of $G$ with $\sigma\circ i=i$. The differential preserves
each weight space for the adjoint action through $i$ by transport of
weights along the identity of $T$. Write $P$ for the zero weight space
and $Q$ for `transverse`, the sum of the nonzero weight spaces.
`leviAction` and `action` are the restrictions $a$ and $b$ of the
differential to $P$ and $Q$. Define
$$
  \texttt{delta}(\sigma)=\det(1-b).
$$
An intertwining automorphism which also fixes $i$ acts by conjugation on
this block, so `delta_eq_of_intertwine` gives equality of the determinants.

## Fixed vectors

Assume $G$ locally of finite type, $T$ a split torus and $K$ of
characteristic zero. Put $M=Z_G(i)$. Then `equisingular_iff` proves
$$
  (G^\sigma)^\circ\subset M
  \quad\Longleftrightarrow\quad \texttt{delta}(\sigma)\ne0.
$$
The left side means `Equisingular` as defined in `ShiftCentralizer`.
The fixed subgroup has a smooth affine representative. Its tangent space
is unchanged on passage to the identity component. Thus containment
puts every fixed Lie vector in the tangent space of $M$
(`Equisingular.fixed_mem`), which is $P$ by the torus centralizer
calculation. The split torus decomposition gives $\operatorname{Lie}(G)=P\oplus Q$.
There can be no nonzero fixed vector in $Q$, equivalently $1-b$ has
nonzero determinant. Conversely, under this determinant condition, the
$Q$ component of every fixed vector vanishes. Tangent containment now
implies the group condition by `equisingular_of_fixed`.

## Product formula

Write $d(c)=\det(1-c\mid V/\ker(1-c))$ for `twistedDiscriminant`.
Under the same assumptions and equisingularity, `discriminant` proves
$$
  d(\mathrm d\sigma)=d(a)\,\texttt{delta}(\sigma).
$$
Addition identifies $P\times Q$ with the full Lie algebra and
intertwines $a\oplus b$ with the differential. The proof transports
the determinant modulo the kernel by this equivalence, then applies
`Unramified.twistedDiscriminant_prodCongr` using the criterion above.
This calculation allows a nontrivial fixed space in $P$.
