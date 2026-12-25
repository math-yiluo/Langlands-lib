# Proof of descent for normalizer characters

This module proves `normalizerCharacter`, the statement `NormalizerCharacterStatement`. The normalizer `p.Normalizer`, its generators and the component homomorphism `p.componentHom` are those of `Langlands.Endoscopy.Classification.NormalizerGroup`. That module models the group $\mathcal N_\psi$ and the map $u \mapsto s_u$ of AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3), §1.10. The argument is finite linear algebra over $\mathbf F_2$. It uses `characterParity` (`Langlands.Endoscopy.Packet.ComponentDescent`), `GoodFamily.gen_eq`, `GoodFamily.central_zero` and `GoodFamily.descends` (`Langlands.Endoscopy.Packet.ComponentProjection`), and `GoodFamily.addChar_ext` (`Langlands.Endoscopy.Packet.CharacterExtension`).

## Equal blocks have equal reflection values

The auxiliary lemma `permute` takes two positions $j, k$ with the same block class, `p.gl j = p.gl k`. The transposition $\sigma = (j\,k)$ preserves `p.gl`, so it lies in `p.blockStabilizer`. In the semidirect product it satisfies
$$\mathrm{permGen}(\sigma)\cdot\mathrm{reflGen}(j) = \mathrm{reflGen}(k)\cdot\mathrm{permGen}(\sigma).$$
Since $\chi$ is trivial on `permGen`, applying $\chi$ gives $\chi(\mathrm{reflGen}\,j) = \chi(\mathrm{reflGen}\,k)$.

## Existence

Let $\chi_0$ be the character of the residual quotient obtained from $\chi \circ \mathrm{residualGen}$, and $\chi_1$ the character of $(\mathbf Z/2)^t$ obtained from $\chi \circ \mathrm{flipGen}$. By `characterParity` their values are `parityCharacter` of $\mathbf F_2$-linear forms. Write $a_k$ for the parity of $\chi_0$ at the residual generator `gen k`, and $b_j$ for the parity of $\chi_1$ at the basis vector $\delta_j$. Thus $b_j$ is the parity of $\chi(\mathrm{reflGen}\,j)$.

The occurrences of the ambient parameter are indexed through the equivalence `p.places` by the residual occurrences $k$ and the pairs $(j, d)$, with $j$ a good inserted block and $d$ a Boolean. On the coordinate module $A = (\mathbf Z/2)^{I}$ of the ambient parameter, let $L$ be the linear form with coefficient $a_k$ at the occurrence of the residual index $k$ and coefficient $b_j$ at both occurrences $(j, \mathrm{true})$ and $(j, \mathrm{false})$.

`GoodFamily.descends` requires two properties of $L$.

1. *Equal coefficients on isomorphic occurrences.* There are three kinds of pairs.
   - Two residual occurrences with equal blocks (`p.keeps`) have equal generators in the residual quotient (`GoodFamily.gen_eq`), so their parities agree.
   - A residual occurrence $k$ and an inserted occurrence $(j, d)$ with equal blocks (`p.keeps`, `p.inserts`) give $b_j = a_k$. This is the third hypothesis of the statement, transported through the injectivity of `parityCharacter` on $\mathbf Z/2$ (the lemma `parity_inj`).
   - Two inserted occurrences $(j, d)$, $(j', d')$ with equal blocks give $b_j = b_{j'}$ by `permute`.
2. *Vanishing on the central vector.* The central vector $z$ is the sum of all basis vectors. Reindexing this sum by `p.places` splits $L(z)$ into $\sum_k a_k$ and $\sum_j (b_j + b_j)$. The first sum is the parity of $\chi_0$ at the class of the residual central vector, and that class is $0$ by `GoodFamily.central_zero`. The second sum vanishes in characteristic $2$.

So $L$ descends to a linear form on the full component quotient `(B.P x).family.Full`. Let $\theta$ be `parityCharacter` composed with it. Then $\theta(\mathrm{gen}\,k) = $ `parityCharacter` $(L(e_k))$ for every occurrence $k$.

The pullback $\theta \circ \mathrm{componentHom}$ equals $\chi$. Both are homomorphisms, so it suffices to compare them on the generating set of `closure_generators`, using `MonoidHom.eq_of_eqOn_dense`.

- *Residual elements.* `componentHom_residual` identifies `componentHom` with the residual inclusion `p.blockInclusion.inclusion`. By `inclusion_gen` that inclusion sends residual generators to the generators of the retained occurrences, where $\theta$ takes the values `parityCharacter` $a_k = \chi_0(\mathrm{gen}\,k)$. By `GoodFamily.addChar_ext` for the residual family, $\theta$ composed with the inclusion is $\chi_0$.
- *Unsigned permutations.* `componentHom_perm` gives $1$, and $\chi$ is $1$ there by the first hypothesis.
- *Good reflections.* `componentHom_refl_good` gives the generator of the occurrence $(j, \mathrm{false})$, where $\theta$ takes the value `parityCharacter` $b_j = \chi(\mathrm{reflGen}\,j)$.
- *Bad reflections.* `componentHom_refl_bad` gives $1$, and $\chi$ is $1$ there by the second hypothesis.

## Uniqueness

The auxiliary lemma `component_gen` shows that every generator `gen i` of the full component quotient lies in the image of `componentHom`. A residual occurrence is the image of the corresponding residual generator, and an inserted occurrence $(j, d)$ is the image of `reflGen j`, by `componentHom_refl_good` and `gen_place`. If $\psi$ is another character with $\psi \circ \mathrm{componentHom} = \chi$, then $\psi$ and $\theta$ agree on every generator `gen i`. Hence $\psi = \theta$ by `GoodFamily.addChar_ext`. Existence and uniqueness are proved for every presentation and on the whole quotient `Full`, not on a subgroup of it.
