# A full lift or three distinct exceptional members

`HasExactExceptions` describes a genuine discrete subspace in the prescribed central character which lifts outside a finite set, fails the local lift identity at every place in that set, and has a nonzero elliptic star value at each failure. The empty set thus gives a lift at all finite places.

`ShareLocalType` requires two subspaces to have a common irreducible isotypic model at a specified place. `HasPeriodicCancellation` fixes a local splitting and Haar measure. There must be a periodic elliptic coset test with nonzero isotypic trace on a given subspace $X$. For **every** such test $f$, some member $Z$ of a specified set must satisfy
$$
\operatorname{Re}\left(\frac{\Theta_Z(f)}{\Theta_X(f)}\right)<0,
$$
where $\Theta$ denotes the isotypic distribution character for the local embedding. The member $Z$ may depend on $f$.

For distinct $b,w$, `HasThreeExceptionalMembers` requires members $X,Y$ of a given family with exact exceptions $\{b\}$ and $\{w\}$ respectively. Require periodic cancellation at $w$ for $X$ by members $Z$ of the same family with exact exceptions $\{b,w\}$ and sharing the type of $X$ at $b$. The three different sets of failures distinguish the subspaces even if the original family is indexed with repetitions.

`HasCommonTypeComparisons.alternative` assumes the common comparisons, fixed-centre targets and three distinct selected places $a,b,w$. It requires the source components at $b,w$ to be essentially square-integrable and the free-place transfer hypotheses for both ordered pairs $(a,b)$ and $(a,w)$. Either the family contains a member with empty exception set or `HasThreeExceptionalMembers` holds.

To prove this, use `globalLift_iff_target_equiv` on the selected set and the given lift outside it. A nonzero trace on an elliptic period test gives an elliptic star value by support and the character formula. In the absence of a full lift, select $X$ and $Y$ by the two comparisons as in the three-type argument. Each must fail at its one remaining place. The type of $X$ at $w$ matches the target, so every periodic test detecting $X$ there gives a comparison. Apply `HasKPTypeComparison.variation` to the fixed member $X$ using its mismatch at $b$. The resulting member $Z$ has the same selected types away from $w$, so its trace at the original detecting coset at $b$ is nonzero. It fails to match at $w$ and the negative trace ratio gives detection there too. The isotypic character identifies the ratios with those for the actual subspaces. This argument leaves the exclusion of the second alternative open.
