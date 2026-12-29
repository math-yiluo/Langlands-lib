# Representatives for the χ-embeddings and the value of ΔIII₂

`Weil.Auxiliary.embedding` implements the representative formula from Langlands
and Shelstad, *On the definition of transfer factors*, §§2–3, for one of the two
root pairings on $T$. The ψ-data here are the Weil characters constructed in
[ChoiceCharacters](ChoiceCharacters.md).

Pull back the finite root action along $q$ and take a representative of each orbit
under $W$ and negation. Each pair stabilizer contains the kernel of a permutation
action on a finite set, so it has a finite right transversal. For the stabilizer
inside the pair stabilizer use $1$ and `flipElement` as in
[ChiParameterProof](../Cover/ChiParameterProof.md). The inverse translates of the
orbit representatives by the transversal elements define the gauge. This constructs
`WeilChoice` directly for the action of $W$, including when the Galois group is
infinite. `chiChoice` translates these choices to the actual characters of $T$.

For each $w$ take a Weyl correction with Tits representative $m(w)$ and form
$$
  c(w)=j(r(w))\,m(w)\,s(w),
$$
where $r$ is `chiCochain` for this gauge and base, and $s$ is the pinned section.
The three factors lie over $1,1,w$ respectively. `restrict_psi` gives the same
Weil data on the roots of the subpairing, so this construction applies to both
groups with the same dual torus embedding $j$.

In `third_value`, $c_H(w)c_G(w)^{-1}$ lies over $1$ in the ambient group.
The two representatives act on the torus by the same dual action. Applying this
fact to the translate of a torus point by $w^{-1}$ shows that the quotient
centralizes the entire torus. The centralizer condition of the dual splitting
therefore gives $z(w)$ with $j(z(w))=c_H(w)c_G(w)^{-1}$. Pairing $z$ with the
given torus point gives the witness for `IsDeltaIIITwoValue`.
