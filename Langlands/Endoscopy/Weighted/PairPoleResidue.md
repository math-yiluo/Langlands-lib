# Leading residues of simple poles

For the simple-pole part of Halleck-Dubé, Lemma 16.21, pp. 159–160,
let $L$ be the inertia fixed field and choose $z\in L^\times$ of
normalized valuation one. For $s\in L$ of valuation $-1$,
`PoleParameter.lead` is the residue of $zs$. The following coordinate
calculations derive the residue description from the valuation on $L$.

The residue is nonzero since $zs$ has valuation zero. To realize a
nonzero residue, lift it to an integer $y$ of $L$ and take $s=z^{-1}y$.
`lead_eq_iff` says that two residues agree exactly when $t-s$ is
integral. Indeed, the residue of $z(t-s)$ vanishes exactly when its
valuation is positive, and nonzero elements of $L$ have integral
valuation. The zero test follows by embedding the residue field into
that of the separable closure.

`opposite` replaces $s$ by $(zs)^{-1}z^{-1}$, another simple pole.
The normalized coordinates multiply to one, so `lead_opposite` gives
inversion on residues. For arithmetic Frobenius $\phi$ and any coefficient
$c$ of valuation zero, `lead_transport` gives
\[
  \operatorname{lead}(c\phi(s))=a\operatorname{lead}(s)^q,
  \qquad a=\operatorname{lead}(c\phi(z^{-1}))\ne 0,
\]
where $q$ is the cardinality of the residue field of the base. This is
the reduction of $zc\phi(s)=zc\phi(z^{-1})\phi(zs)$ using the action of
arithmetic Frobenius on integral residues.
