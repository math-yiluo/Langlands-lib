# The two embedding triangles for a twisted Levi

`LeviTrianglesStatement` gives a characteristic-zero formulation with
aligned pinned inputs. It combines the formulas for the covered triangle
in Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), Definition 6.4.1, Lemma 6.4.3 and Fact 6.4.4,
pp. 1283–1284, with (6.2.1), Corollary 6.2.2 and Proposition 6.3.1,
pp. 1280–1282. It uses (4.1.1) on p. 1252, the χ-data comparison of
§§5.3–5.5, especially pp. 1264–1268 and 1274, and the orbit construction
in §6.1, pp. 1277–1280. Source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
This is a derived statement. This module contains no proof.

## Geometric and pinned inputs

Let $S\xrightarrow{j}M\xrightarrow{m}G$ be a maximal torus in a twisted
Levi over a locally compact nontrivially normed field $F$ of characteristic
zero, and $a:M\to T$ the torus quotient by the derived subgroup. Fix a
finite Galois normed extension $K/F$ splitting $S$. The statement gives
maximality in $G$ and a signed partition $A\sqcup C\simeq D$ of the full
root set into the roots in $M$ and their complement. It supplies an
orbit datum $Q$ on $T$ and the projection $\pi:C\to Q$ with the actual
Weyl orbits and their integral sums.

Use reduced split root pairings with a base for $M$ whose simple roots
are simple for $G$. Present the fundamental group by an equivariant
surjection $l:X_*(S_K)\to N$ with kernel the coroot span for $M$. Then
$(a\circ j)_*$ factors through a surjection $f:N\to X_*(T_K)$ with
torsion kernel. Given a continuous surjection $q:W\to\mathrm{Gal}(K/F)$
from a topological group, use ordinary matrix L-groups `L,H` with pinned
realizations for $M,G$. Write $i:\widehat S\to\widehat M$ for the
homomorphism into `L.dual` and $h:\widehat M\to\widehat G$ for the
continuous injection into `H.dual`. The matrices of $i$ and $hi$ are the
two specified torus realizations. The ordinary extensions `X,O` have the
matrix inclusions and projections. Both are topologically exact, for
`X` by the supplied `DualExtension` $Y$. Its splitting has matrix $\sigma$
and its centre parametrization on $N^\vee$ is $i\circ l^*$. Then

$$c_T=Y.\mathrm{center}\circ f^*=i\circ(a\circ j)^*$$

embeds $\widehat T$ topologically onto the identity component of the
centre of `L.dual`.

The pinning alignment consists of an internal lift $k(w)$ and a continuous
section $n(w)$ of `O` which induces the action of the splitting of `X`
on the image of $h$. The matrices of $k(w)$ and
$h(k(w))n(w)_1\sigma_G(w)^{-1}$ must be the respective pinned lifts,
where the subscript denotes the matrix coordinate. These assumptions
express the aligned action and representative product of §6. The statement
does not construct the pinned realizations or prove independence under
changes of pinning. `LeviEmbeddingStatement` and `LeviFactorizationStatement`
formulate the corresponding changes of representatives.

## The covered maps

For arbitrary Tits systems on $A,D,Q$ there are base gauges on $A,D$
with complementary gauge pulled back from $Q$. Let $u,v$ be the internal
and full cocycles and let $t$ be the orbit cocycle mapped by $f^*$. The
statement gives `IsLeviSection` and the identity on factors over $W$

$$i(v)=i(u)\,Y.\mathrm{center}(t).$$

In particular the multiplier of $n$ is the image of the orbit cocycle
through $h c_T$. To see the origin of the formula, factor the full Tits
product by the root partition, then group the complementary terms by
Weyl orbit. The two pinned product equations and the action of $n$ allow
one to cancel the internal lift, leaving this central multiplier.

There are canonical torus embeddings `uM,vG` into the ordinary groups
for the respective cocycles. There are continuous injective homomorphisms
over $W$ from the **full** torus twist to `CoveredLGroup Y t` and from
there to `H.group`. The first has the same underlying formula as `uM`,
namely $(z,w)\mapsto X.\mathrm{inl}(i(z)k(w))Y.\mathrm{splitting}(w)$.
The second, `emb`, uses the section $n$. Their composite equals `vG`.
These maps are chosen before any χ-data or reciprocity family.

## The ordinary maps

Given continuous χ-data $\alpha$ on $A$ and $\beta$ on $Q$, the full
χ-data $\chi$ restrict to $\alpha$ and the norm inflation of $\beta$ on
$C$. Use one Artin family on all four data satisfying the stabilizer norm
identity. For every Weil choice on $Q$, let $r(w)$ be its cochain for
$\beta$ in the orbit gauge mapped by $c_T$. The isomorphism $\tau$ from
`L.group` to the covered Levi multiplies a point over $w$ on the left
by $X.\mathrm{inl}(r(w))$. Thus the ordinary embedding on a point with
coordinates $(d,w)$ is

$$\mathrm{emb}(\tau(d,w))=O.\mathrm{inl}(h(d\,r(w)))n(w).$$

This identification uses χ-data and a Weil choice. The two classical
Langlands–Shelstad matrix parts for $\chi$ exist. Every pair is realized
by injective continuous torus homomorphisms $\xi,\xi'$ satisfying

$$\mathrm{emb}\circ\tau\circ\xi=\operatorname{Ad}(h(i(z)))\circ\xi'$$

for one $z\in\widehat S$ on the entire source. The comparison follows
by pulling the orbit cochain back to $\widehat S$, using the complementary
χ-cochain identity in `LeviRootFactorsStatement` and the matrix comparison
`LeviMatrixStatement`. The reciprocity hypotheses are explicit, so the
statement applies to any realization satisfying those hypotheses.
