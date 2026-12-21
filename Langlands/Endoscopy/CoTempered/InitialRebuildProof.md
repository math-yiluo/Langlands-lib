# Proof of the restoration calculation

`initialRebuild` proves [InitialRebuildStatement](InitialRebuild.md), the multiset calculation underlying the reconstruction in Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4, p. 398, used in AGIKMS, Lemma 7.2.2(2), p. 123. The file also proves `mem_initialOnes`: a class $b$ lies in `initialOnes φ` if and only if $(b,1)\in\phi$. Write $m_b$ for the multiplicity of $(b,1)$ in $\phi$, $k_b=\lfloor m_b/2\rfloor$ and $y_b$ for `initialY φ b`.

**Splitting the losses (private lemma `split_loss`).** For every class $b$, `initialLoss φ b` is $2\cdot{}$`initialUnits φ b` copies of $(b,1)$, plus `removedPair b y_b` $=\{(b,1),(b,2y_b+1)\}$ when $b\in{}$`initialPositive φ`.

- If $m_b$ is positive and even with $y_b>0$, the loss is $2k_b-1$ copies of $(b,1)$ together with $(b,2y_b+1)$. Since $m_b\ge 2$, this is $2(k_b-1)$ copies plus the removed pair, and `initialUnits φ b` $=k_b-1$.
- If $m_b$ is positive and even with $y_b=0$, the top block also has length one. The loss consists of all $m_b=2k_b$ copies, `initialUnits φ b` $=k_b$, and no pair is removed.
- Otherwise the loss is $2k_b$ copies of $(b,1)$, already a union of pairs, and `initialUnits φ b` $=k_b$.

**The restoration identity (private lemma `restore`).** Sum `split_loss` over `initialOnes φ`. The classes of `initialOnes φ` lying in `initialPositive φ` are all of `initialPositive φ`, since the classes of positive height have $(b,1)\in\phi$. The hypothesis becomes

$$\delta+\sum_{b}\,2\,\mathrm{initialUnits}(\phi,b)\cdot(b,1)+\sum_{b\in\mathrm{initialPositive}\,\phi}\mathrm{removedPair}(b,y_b)=\phi.$$

By `initialRest_add` and the oddness hypothesis, `initialRest φ (initialPositive φ)` plus the same sum of removed pairs is also $\phi$. Cancelling the removed pairs gives the first clause.

**Support.** At a length $d\ne 1$ the restored blocks do not contribute, so membership in $\delta$ and in `initialRest φ (initialPositive φ)` agree by the first clause. At length one, `mem_initialRest_one` shows that $(b,1)$ lies in `initialRest φ (initialPositive φ)` exactly when $(b,1)\in\phi$. If $(b,1)\notin\phi$, then $(b,1)\notin\delta$, because $\delta$ is contained in $\phi$. If $(b,1)\in\phi$, the private lemma `at_one` counts $(b,1)$ in the loss equation, where only the term for $b$ contributes:

- For $m_b$ even, the count in $\delta$ is $1$ if $y_b>0$ and $0$ if $y_b=0$. It is $0$ exactly when $b\in{}$`initialGaps φ`.
- For $m_b$ odd, the count in $\delta$ is $m_b-2k_b=1$, and $b\notin{}$`initialGaps φ`.

This gives the second clause.
