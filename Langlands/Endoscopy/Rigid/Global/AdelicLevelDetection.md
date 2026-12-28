# Detecting degree-two adelic equality at all places

For each finite index $i$ use the two-term resolution $T_i\to U_i$ in
degrees zero and one from [AdelicLevel](AdelicLevel.md). Let $j_v$ denote
the homomorphism of the local absolute Galois group into the global one
associated with the chosen embedding, and $e_v$ the specialization of
geometric adelic points at that embedding. For a total two-cocycle
$c=(a,b)$ put
$$
 a_v(\sigma,\tau)=e_v(a(j_v\sigma,j_v\tau)),\qquad
 b_v(\sigma)=e_v(b(j_v\sigma)).
$$
These are `Cocycle.localA` and `Cocycle.localB`. For $d=(a',b')$ a
`LocalChange` at $v$ consists of a continuous one-cochain $t$ with values
in $T_i(\overline{F_v})$ and a point $u$ in $U_i(\overline{F_v})$ satisfying
$$
 a_v(\sigma,\tau)t(\sigma\tau)=t(\sigma)\,{}^\sigma t(\tau)a'_v(\sigma,\tau),
 \qquad b_v(\sigma)\,{}^\sigma u=f_i(t(\sigma))u b'_v(\sigma),
$$
where $f_i$ is the isogeny. `Change.localize` restricts and specializes an
adelic change. The two equations follow by equivariance of specialization
and its compatibility with the isogeny.

`AdelicLevel.DetectionStatement` asserts the converse on classes. If there
exists such a change at every place, then $[c]=[d]$ in
$H^2(\mathbb A,T_i\to U_i)$. No compatibility of the given local changes
is assumed. The conclusion means there exists an adelic change and does
not prescribe its specializations. The module states this implication
without proving it.

This is the injectivity part in degree two of R. E. Kottwitz and
D. Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999),
Lemma C.1.B, pp. 145–146, `kottwitz-shelstad-1999-foundations-twisted-endoscopy`
(PDF SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`).
That lemma identifies the adelic group with a restricted product of local
groups, which embeds into the product. This implication is used in
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations* (2018), §3.5, proof of Proposition 3.5.2
before Lemma 3.5.3.
