# Recovering paths from induction in stages: proof

`Langlands.Endoscopy.CoTempered.stagePaths` proves `StagePathsStatement` from the module `StagePaths`. The first part is `stage_separated` and the second is `stages_of_stageMaps`. Both proofs use only the occurrence bijections, the chosen inclusions and projections, and Schur's lemma for the irreducible models. They use no further property of the inductions.

## Separation on the packet stage

`stage_separated` proves `(J.stage N H S).Separated` from `(B.packet x).MultiplicityFree`. The final level is `M.level`. Its label map is `(B.packet x).toSupport`, whose value at an occurrence is the ambient label paired with membership in the support. Two occurrences with the same support label therefore have the same ambient label. They are equal by multiplicity-freeness of the ambient packet.

For the second clause, labels in the support are admissible irreducible classes of `B.group x` and the model of `c` is `(B.group x).model c.val`. Take distinct labels and an intertwiner $f$ between their models. If $f$ were nonzero, `Representation.IsIrreducible.bijective_or_eq_zero` would make it bijective. By `SmoothRep.irreducibleIsoClass_eq_of_equiv`, the resulting equivalence would identify the two classes, since each chosen model represents its own class by `IrreducibleIsoClass.exists_eq`. This is the private lemma `model_map_zero`. The same argument appears in the module `LocalHalvingProof`.

For the third clause, the direct inclusions of `LiftData.stage` over the class of a residual occurrence $d$ are the inclusions `(S c).inc` of the splitting at $c$, the support class of $d$. The projections `(S c).proj` satisfy the required sum identity by `(S c).total`. Only the first clause uses multiplicity-freeness.

## Two facts about projections

Let $\rho$ be a representation with inclusions $e_b$ of finitely many representations $\tau_b$ and maps $\pi_b$ from $\rho$ to $\tau_b$, such that $\sum_b e_b\pi_b$ is the identity. Let $K$ be an intertwiner from an irreducible representation $\sigma$ to $\rho$.

* `exists_projection_ne_zero`: suppose $K$ is injective and $\pi_b K = 0$ whenever $b$ fails a predicate $P$. Then $\pi_b K \neq 0$ for some $b$ satisfying $P$. Otherwise every $\pi_b K$ vanishes and $K y=\sum_b e_b\pi_b K y = 0$ for every $y$. Irreducibility makes $\sigma$ nontrivial, by `IsSimpleModule.nontrivial`, which contradicts injectivity.
* `factors_of_unique`: suppose $\tau_b$ is irreducible, $\pi_b K\ne 0$ and $\pi_{b'}K=0$ for every $b'\ne b$. Then every $e_b v$ equals $K w$ for some $w$. Indeed $K z = e_b\pi_b K z$ for every $z$, and $\pi_b K$ is bijective by `Representation.IsIrreducible.bijective_or_eq_zero`. Take $w$ with $\pi_b K w = v$.

## Identifying the direct summand

The private lemma `matched_summand` applies these facts to the direct induction over an inducing occurrence $d$ with class $c$, under the three clauses of `Presentation.Separated`. Let $z$ be a final occurrence with label $\ell$ and let $K$ be an injective intertwiner from the model of $\ell$ to the induction from $c$. The conclusion is that some direct summand $b$ over $c$ has `D.data.matchOcc ⟨d, b⟩ = z` and its inclusion factors through $K$.

By `D.data.preserves`, the label of $b$ is the label of `D.data.matchOcc ⟨d, b⟩`. If this occurrence differs from $z$, multiplicity-freeness of the final packet makes the two labels distinct. The second clause of separation then gives $\pi_b K = 0$. The first fact gives $b$ with $\pi_b K\ne 0$, whose matched occurrence is therefore $z$. Any other $b'$ has a different matched occurrence by injectivity of `D.data.matchOcc`, so $\pi_{b'}K=0$. The second fact gives the factorization.

## Constructing the stages

Fix a direct occurrence $j$. The private lemma `nonempty_through` lifts the endpoint `D.data.matchOcc j` through the outer bijection `O.data.matchOcc` to an intermediate occurrence $q$ and an outer summand $o$. It then lifts $q$ through the inner bijection `I.data.matchOcc` to an inner occurrence $j'$. Apply `matched_summand` over the inducing occurrence of $j'$ to the composite of the outer inclusion of $o$ with the staged inclusion `(G.outer j').incl` of `StageMaps`. This composite is injective, and its source is the model of the outer label of $o$, which is the label of the endpoint by `O.data.preserves`. The lemma gives a direct summand $b$ over the inducing occurrence of $j'$ whose matched occurrence is the endpoint. By injectivity of `D.data.matchOcc`, $j$ is the pair of the inducing occurrence of $j'$ and $b$. This identifies the inducing occurrence of $j$ with that of $j'$.

The path has inner summand that of $j'$ and outer summand $o$. Its endpoint condition is the equality from the first lift. The fields `value`, `incl`, `injective`, `values` and `last` of `Through` are those of the `StageInclusion` for $j'$. The field `factors` is the factorization from `matched_summand`. Since `Through` is data, the lemma produces it inside `Nonempty`. `stages_of_stageMaps` chooses one for each direct occurrence and copies `keep`, `last`, `gl`, `view`, `faithful` and `descend` from `StageMaps`. The outer restriction hypothesis gives `restrict`.

## Source

The second part formalizes a step in the proof of Lemma 6.2.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`), §6.2, pp. 104–105. On p. 105 the authors assert that for every irreducible component $\pi\subset I_P(\pi_M)$ there is a unique $\pi_{M'}$ in the intermediate packet with $\pi_{M'}\subset \operatorname{Ind}_{P\cap M'}^{M'}(\pi_M)$ and $\pi\subset I_{P'}(\pi_{M'})$. The proof here supplies such an intermediate constituent for each chosen direct summand. It shows that the chosen inclusion of that summand factors through the staged inclusion. Multiplicity-freeness enters only through `Presentation.Separated`.
