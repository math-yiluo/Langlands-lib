# Conjugate self-dual characters on local Weil groups

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.6 and Lemma 4.1.2 use twists by conjugate self-dual characters regarded as characters of the Weil group. This module derives boundedness directly at a finite place and specializes the character twist of Arthur classes. The input is already a continuous Weil character.

Let $W_E$ be the subgroup in a common closure, $c$ a norm-preserving automorphism, and $\chi$ a continuous complex character with $\chi(c(w^{-1}))=\chi(w)$. The hypothesis includes the ordinary self-dual case by taking $c$ to be the identity. The equivalence `standaloneWeilEquiv` identifies the inertia of this subgroup with local inertia for $E$. Pulling back the character and using `localCharacterInertia` shows that its image on inertia is finite.

For every $w$, the element $w c(w^{-1})$ has degree zero. Its image is $\chi(w)^2$. Each square has at most two square roots, so the full image lies in a finite union of finite sets. This proves `finite_selfDual_character`. Raising to the cardinality of the finite image gives one. Taking norms then gives `norm_selfDual_character`.

In the quadratic case, changing a lift by right multiplication by $a\in W_E$ changes its action by inner conjugation. Characters ignore this conjugation. Its square picks up two factors with character values $\chi(a)^{-1}$ and $\chi(a)$, so the value on the square is independent of lift. Since conjugation fixes the square, its character value is its own inverse and hence lies in $\{1,-1\}$.

`selfDualTwist` uses finiteness to supply the required compact closure for `twistAClass`. Thus `infinitesimalPairs_selfDualTwist` gives invariance of the pair count of a finite family for the quadratic action with only the continuous character and the conjugate self-duality equation as character inputs. This does not prove the twisted Aubert identity or construct the character by local reciprocity.
