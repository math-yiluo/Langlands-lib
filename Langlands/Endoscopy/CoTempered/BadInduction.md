# Standard data for irreducible induction

`Langlands.Endoscopy.CoTempered.BadInductionStatement` gives a conditional step of the proof of AGIKMS, Lemma 7.1.1, pp. 119–120. It isolates what irreducibility gives once the subquotient assertion of Tadić, *On reducibility and unitarizability for classical p-adic groups, some general results*, Proposition 1.3, p. 429, is available. The notation for segments and classical standard modules is that of `HighlyNonTempered`.

Let $S$ specify the groups and segment representations. For a GL multisegment $d$, `centralPart d` consists of the segments with doubled midpoint zero. `S.positive d` discards these segments, keeps the segments of strictly positive midpoint and replaces each segment of strictly negative midpoint by its conjugate contragredient. The latter operation negates the midpoint, applies `S.dual` to the cuspidal label, and preserves length.

Fix three models of normalized parabolic induction.

* `D` (`GLModel`) orders $d$ by decreasing midpoint, with ties allowed. Its ranks sum to the prescribed GL rank. `D.Head γ` means the induction of the external tensor product of those segment representations has irreducible head $\gamma$ in the sense of `HasHead`.
* `A` induces a GL class $\gamma$ and a classical class $\pi_0$ to the group $H$. Write $I=\gamma\rtimes\pi_0$ for `singleInd A γ π₀`.
* `T` induces the segments of `centralPart d` and a residual class $\tau_0$ to the group $K$. `CentralMember T τ₀ σ` means that the admissible irreducible class $\sigma$ embeds in this induction.

`TadicOccurrence D A T` is the following input. Whenever $\gamma$ is as above and $\pi_0$ has standard data $(m,\tau_0)$, each central member $\sigma$ yields an irreducible subquotient of $I$ with standard data $(m+S.\mathrm{positive}(d),\sigma)$. Here `Occurs` requires a surjective intertwining map from an invariant subspace. This formulation uses only occurrence. It asks for no multiplicity formula. Standard choices of the parabolics and the correspondence of the labels with cuspidal representations matter when establishing this input. The definition of an abstract parabolic model alone does not ensure it. In particular, Tadić discusses the extension to the full even orthogonal group as an expectation, so use there requires its own justification.

Assume `TadicOccurrence`, and assume uniqueness of the tempered class in the standard data when both the multisegment and the residual group are fixed. Take $\gamma,\pi_0,m,\tau_0$ satisfying the two head conditions. Suppose $I$ is equivalent to the model of an irreducible class $\pi$, and the central induction has a nonempty finite splitting `Summands` into admissible irreducible classes. Then there is a tempered $\tau$ of $K$ such that

$$
\pi\text{ has standard data }(m+S.\mathrm{positive}(d),\tau),\qquad
\sigma\text{ is a central member }\iff \sigma=\tau.
$$

Every class of the specified splitting equals $\tau$. Repetitions in the splitting are allowed. This gives uniqueness of a class and leaves its multiplicity open. The positive multisegment increment and the central GL segments depend only on $S,d$, so they are the same for different choices of $\pi_0$ and $\tau_0$.
