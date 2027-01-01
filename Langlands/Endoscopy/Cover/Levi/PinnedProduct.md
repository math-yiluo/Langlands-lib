# Multiplying the aligned Tits representatives

`LeviPinnedProductStatement` is the Weyl and representative calculation
of Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §6.2 p. 1280, proof of Proposition 6.3.1
p. 1282 and proof of Lemma 6.4.3 pp. 1283–1284. The source is
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The representative identity there uses the Tits multiplication formula
of Langlands–Shelstad, Lemma 2.1.A, formalized as `DualTits.tits_mul_tits`.

Use the common character and cocharacter lattices $X,Y$ of a maximal
torus. The two reduced root pairings $P,R$ have the same pairing on
these lattices, and `SameTorusRootDatumEmbedding R P` identifies the
roots and coroots of $P$ with a subsystem of $R$. The bases $a,b$ must
be adapted so that the simple roots of $P$ are simple in $R$.
The first conclusions give the injective Weyl homomorphism $E$, its
actions on both lattices and the root indices, and agreement of the two
signs of an internal root.

Use `DualTits.TwistData` for the two matrix splittings. The actions
$\delta,\varepsilon$ of $\Gamma$ agree on $X$ and have the common
contravariant action $\rho(\sigma^{-1})$ on $Y$. Write $u=\omega_{S,M}(w)$
and $z=\omega_{S,G}(w)$ for the relative Weyl elements determined by the
splittings at $w\in W$. Their based actions on root indices are those of
$u^{-1}\delta(q(w))$ and $z^{-1}\varepsilon(q(w))$, respectively.
The relative element $v=E(u)^{-1}z$ carries the ambient based action on
an internal root to the internal based action on it. In particular
$v^{-1}$ preserves the sign of every internal root, even if its image is
outside the subsystem.

Suppose $h$ is a homomorphism of the dual groups agreeing with both
torus and pinned simple root parametrizations. The assertion identifies
$h(n_M(t))$ with $n_G(E(t))$ for every internal Weyl element $t$, gives
triviality of the Tits multiplication defect for $(E(t),v)$, and yields

$$z=E(u)v,\qquad h(n_M(u))\,n_G(v)=n_G(z).$$

These are identities with the chosen splittings and aligned root maps.
The existence of a pinned subgroup with these alignments and conjugation
of its pinning by the twisted section are separate questions.
