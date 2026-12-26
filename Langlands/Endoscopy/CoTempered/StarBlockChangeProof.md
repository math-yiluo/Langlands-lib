# Shortening a good block: the proof

`Langlands.Endoscopy.CoTempered.starBlockChange` proves
[`StarBlockChangeStatement`](StarBlockChange.md), the calculation on a
single block used for the parameters of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Theorem C.4.3 and §§7.3–7.5. The argument below is the one implemented in
Lean. It works in the coordinates of the tensor catalog. The auxiliary
lemmas are private to the module.

## Coordinates

Write $(t,n,m)$ for `M.shape b`. Here $t$ indexes the Weil factor
$\tau_t$ (`M.τ t`, of rank `M.rank t`), $n$ is the Deligne length and $m$
the Arthur dimension, so `M.adim` identifies `B.C.arthurDim b` with $m$.
By `TensorCatalog.tensor` the common model `ρ b` on $V$ has, in a
reindexed basis, the entries of
$\tau_t(w)\otimes\mathrm{Sym}^{n-1}(d)\otimes\mathrm{Sym}^{m-1}(a)$ at
$((w,d),a)$. The matrices of the symmetric powers are given by
`arthurEntry`. `BlockModels.compare` conjugates the block of the family
at $x$ to `ρ b` along the Weil equivalence `M.weil x.G x.field_eq`.

The conjugation `familyConj x.G` acts on the Weil coordinate alone. The
datum `twist G` on `G.Weil` is `ConjugationData.untwisted` outside the
unitary family. In the unitary family it is `ConjugationData.ofLift` at
the element chosen in `quadraticAction`. The lemmas `family_c` and
`family_d` record, by `rfl`, that `familyConj G` applies `twist G` to the
Weil coordinate and has square $(((\texttt{twist}\ G).d,1),1)$. The datum
`moved M x` transports `twist x.G` to $V$ along the Weil equivalence.

## The Weil factor as an L-representation

`semisimple` shows that every $\tau_t$ is semisimple on Weil elements.
Since `M.shape` is an equivalence there is a block of shape $(t,1,1)$.
Both of its symmetric powers have dimension one and entry $1$
(`unitEntry`). Reindexing the basis along $i\mapsto e((i,0),0)$ therefore
identifies its model at $((w,1),1)$ with $\tau_t(w)$. Semisimplicity on
Weil elements is part of the A-parameter condition on that model, and it
transfers along this linear equivalence.

With continuity `M.continuous t` and constant polynomials for the matrix
entries, `base M t` is $\tau_t$ as an element of
`LRep archimedean V (M.rank t)`. The archimedean source is $V$ itself.
So `blockRep n (base M t)` is the representation
$\tau_t\otimes\mathrm{Sym}^{n-1}$ of $V\times\mathrm{SL}_2(\mathbb C)$,
and `tensorFormula_blockRep` gives its entries in the product basis.

## From a block to its Weil factor

`tensorParity`: suppose that the block of the family at $x$ has parity
$\varepsilon$ for `familyConj x.G`. Then the model `ρ b` restricted to
Arthur coordinate one has parity $\varepsilon$ for
`(moved M x).prodTrivial SL₂`. Here the restriction is
`(ρ b).val.comp (MonoidHom.inl (V × SL₂) SL₂)`. First
`HasParity.pullback`, with the element $1$, restricts the parity along
the map $(v,d)\mapsto((\mathrm{weil}^{-1}(v),d),1)$ from
$V\times\mathrm{SL}_2(\mathbb C)$ to the source of the family. Its
conditions on the conjugation and on the square are `family_c` and
`family_d`. Then `HasParity.pull` transports the
parity through the linear equivalence of `BlockModels.compare`.

`baseParity`: if moreover $m=1$, then $\tau_t$ has parity
$\varepsilon(-1)^{n-1}$ for `moved M x`. For $m=1$ the restricted model
equals `blockRep n (base M t)` after reindexing its basis along
$e(\cdot,0)$ and `finProdFinEquiv`, so it has the parity $\varepsilon$ by
`HasParity.pull`. `TensorFormula.parity_first` pairs the first and the
last Arthur columns and gives the parity of the Weil factor.

## From the Weil factor back to a block

`inverse_conjugate` conjugates every $d\in\mathrm{SL}_2(\mathbb C)$ to
$d^{-1}$ inside $\mathrm{SL}_2(\mathbb C)$. When $d$ is diagonal the
conjugator is $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. When
$d_{10}=0\ne d_{01}$ it is $\begin{pmatrix}i&0\\ \xi&-i\end{pmatrix}$ with
$\xi=i(d_{11}-d_{00})/d_{01}$. When $d_{10}\ne0$ it is
$\begin{pmatrix}i&\xi\\0&-i\end{pmatrix}$ with $\xi=i(d_{11}-d_{00})/d_{10}$.
Hence `slInv` gives `slTrace n d⁻¹ = slTrace n d`.

`fromBase`: suppose that $\tau_t$, where $t$ is the Weil index of a block
$c$, has a parity for `moved M x`. Its invariant pairing makes $\tau_t$
conjugate-dual to itself by `conjugateDualityPairing`, as
`DualModels (moved M x) τ_t τ_t`. By `DualModels.trace_eq` for `M.dual`,
the character of the block of `B.C.dualConj c` at $((w,d),a)$ is the
character of the block of $c$ at the inverse of the conjugate of
$((w,d),a)$. Through `BlockModels.trace` and `TensorCatalog.tensor_trace`
the latter is
$$\mathrm{tr}\,\tau_t\bigl(c_V(\mathrm{weil}(w))^{-1}\bigr)\cdot
\mathrm{slTrace}_n(d^{-1})\cdot\mathrm{slTrace}_m(a^{-1}),$$
where $c_V$ is the conjugation of `moved M x`. By `slInv` and
`DualModels.trace_eq` for the self-duality of $\tau_t$ this is
$\mathrm{tr}\,\tau_t(\mathrm{weil}(w))\cdot\mathrm{slTrace}_n(d)\cdot
\mathrm{slTrace}_m(a)$, the character of the block of $c$ at $((w,d),a)$.

The block characters at the index of $x$ are linearly independent
(`CatalogConditions.independent`, supplied by
`TensorCatalog.catalogConditions A`). So the character map is injective
and `B.C.dualConj c = c`. Write $\gamma$ for the conjugation of
`familyConj x.G` and $P$ for the block of $c$ at $x$. Then
`TensorCatalog.self_iff` gives an invertible $U$ with
$UP(z)=P(\gamma(z))^{-T}U$, so $P(\gamma(z))^{T}UP(z)=U$ for every $z$. The block is irreducible
(`M.irreducible`), so `invariantGramParity` gives it a parity
$\varepsilon$.

## Determinants

`detFormula`: for $m=1$ the block at $((w,1),1)$ is conjugate to `ρ b` at
$((\mathrm{weil}(w),1),1)$. After reindexing this model is the Kronecker
product $\tau_t(\mathrm{weil}(w))\otimes 1_n\otimes 1_1$, and
`Matrix.det_kronecker` gives the determinant
$\det\tau_t(\mathrm{weil}(w))^{n}$.

`detSq`: in an ordinary family, $K$ is `none`, so `x.G.extension = none`
and `twist x.G` is untwisted. Hence `moved M x` fixes every element of
$V$. If $\tau_t$ has a parity, its invariant pairing yields an invertible
$U$ with $\tau_t(w)^{T}U\tau_t(w)=U$. Taking determinants and cancelling
$\det U\ne0$ gives $\det\tau_t(w)^2=1$.

## The theorem

Let $b$ have Arthur dimension one and good type at $x$, and write $n_b$
for its Deligne length. By `TensorCatalog.good` its block has the parity
$s$ given by `x.G.blockSign`. So `baseParity` gives $\tau_t$ the parity
$s(-1)^{n_b-1}$.

If $n_b=2$ in an ordinary family, `detFormula` and `detSq` give the
determinant $\det\tau_t(\mathrm{weil}(w))^2=1$.

Let $c$ have Arthur dimension one, the same Weil index $t$ and Deligne
length $n_c$ with $n_b=n_c+2$. Then `fromBase` gives the block of $c$ a
parity $\varepsilon$, and `baseParity` gives $\tau_t$ the parity
$\varepsilon(-1)^{n_c-1}$. The factor $\tau_t$ is irreducible
(`M.simple`). So `HasParity.unique` gives
$\varepsilon(-1)^{n_c-1}=s(-1)^{n_b-1}$. Since $n_c\ge1$,
$n_b-1=(n_c-1)+2$, hence $\varepsilon=s$. Now `TensorCatalog.good` makes
$c$ of good type at $x$. This part uses no assumption on $K$, so it holds
also in a unitary family.

In an ordinary family `detFormula` gives the determinants
$\det\tau_t^{\,n_c}$ for $c$ and
$\det\tau_t^{\,n_c+2}=\det\tau_t^{\,n_c}\cdot\det\tau_t^{\,2}$ for $b$,
evaluated at $\mathrm{weil}(w)$. They agree by `detSq`.

The packet coordinates `A` enter only through
`TensorCatalog.catalogConditions` in `fromBase`.
