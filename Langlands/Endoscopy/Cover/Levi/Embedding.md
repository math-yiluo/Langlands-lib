# Extending the inclusion of the dual Levi

`LeviEmbeddingStatement` isolates the extension argument of Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. 148 (2026), Lemma 6.4.3(1), pp. 1283–1284. The section calculation
is the one in Lemma 6.2.1 and Corollary 6.2.2, with the auxiliary
cochain omitted as in the proof of Lemma 6.4.3. For the torus gauge
transition see Definitions 3.3.2–3.3.3, p. 1242. The general central
transition follows Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, §§2.5–2.6, pp. 29, 32–33. In
the central case of (2.6.3) the source cocycle \(z_2\) is `t` and
the target cocycle \(z_1\) is `u`.

Write `S` for the split ordinary L-extension of the Levi with dual
group `D`, splitting supplied by `A`, and `T` for the ambient L-extension
with dual group `H`. Both extensions are topologically exact over `W`.
The representation `υ` describes the character group of the full centre
of `D`. In the application, `t` is the image of the Tits cocycle for the
abelianization in this centre, as in `LeviPushoutStatement`. The
projection `q` transports the cocycle from `Γ` to `W`.

`IsLeviSection` specifies the inputs to the extension argument. The
continuous inclusion `j` on the dual groups is injective. The continuous
section `n` of `T` includes the ambient Galois or Weil coordinate. It
implements the same action on `j(D)` as the splitting of `S` implements
on `D`, and its section factor is the image of `t`, multiplied on the
left. These are identities to be checked for the chosen pinned data.
The statement allows general topological groups with those identities.

For fixed data there is a unique continuous homomorphism satisfying
`IsLeviEmbedding`. It is injective, preserves projection, restricts to
`j` and sends \(d\boxtimes w\) to \(j(d)n(w)\), with the inclusion of
`H` in `T` understood. A change of cocycle from \(t\) to \(u\) uses a
continuous cochain \(c\) satisfying
\[
c(wv)t(w,v)=u(w,v)c(w)\,{}^wc(v).
\]
The transition multiplies the source coordinate by \(c(w)\) on the
left. Thus, after conjugation by \(g\in H\), the new section satisfies
\(j'(c(w))n'(w)=g n(w)g^{-1}\), using `A.center` on the coefficients.
The conclusion includes the new section identities and conjugacy on
the entire twisted group. The proof that geometric pinnings give these
input comparisons is separate from this statement.
