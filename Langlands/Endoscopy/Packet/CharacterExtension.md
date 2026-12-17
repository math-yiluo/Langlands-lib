# Extending component characters across added blocks

AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Lemma 7.1.3 (3), pp. 120–122, considers a parameter $\phi = \phi_{\mathrm{GL}} \oplus \phi_0 \oplus {}^c\phi_{\mathrm{GL}}^\vee$ with $\phi_{\mathrm{GL}} = \rho_{\mathrm{GL}} \boxtimes S_{2\alpha+1}$, $2\alpha+1$ odd, in the case where $\phi_0$ contains no $\rho_{\mathrm{GL}} \boxtimes S_d$. There are then exactly two highly non-tempered summands $\pi \subset I_P(\pi_M)$, and $\langle s_u, \pi\rangle_\psi$ takes each value $\pm 1$ on one of them. This module proves the computation on component characters behind that count. The two added blocks form one isomorphism class that meets no block of $\phi_0$, so a character of the old component quotient extends in exactly two ways, one for each sign at a new generator. The module states and proves this for arbitrary finite families of blocks.

## Characters of the component quotient

For a good family `G` on a finite index type, the characters of `G.Full`, the quotient $\mathcal A = A/(A^0 + \langle z\rangle)$ of the coordinate module $A = (\mathbb Z/2)^\iota$, are characters of an elementary abelian $2$-group. `characterParity` (from `Langlands.Endoscopy.Packet.ComponentDescent`) writes such a character $\chi$ as `parityCharacter` composed with a $\mathbb Z/2$-linear form.

- `GoodFamily.addChar_ext` shows that a character is determined by its values on the generators `G.gen j`, the images of the basis vectors. Indeed, the two linear forms agree on every basis vector, because `parityCharacter` is injective on $\mathbb Z/2$.
- `GoodFamily.addChar_sign` shows that every value of such a character is $1$ or $-1$.

## Extension across added blocks

`GoodFamily.exists_extension` takes a family `F₀` on `ι` and a family `F` on `ι ⊕ κ`. It assumes that two old blocks isomorphic in `F` are isomorphic in `F₀`, and that no old block is isomorphic in `F` to a new one. Let `χ₀` be a character of `F₀.Full` and let `t : κ → ZMod 2` be constant on isomorphism classes of new blocks with $\sum_k t_k = 0$. Then some character $\psi$ of `F.Full` agrees with `χ₀` on the old generators and takes the value `parityCharacter (t k)` at each new generator.

The proof builds the linear form
$$L(y) = \lambda_0\bigl(\bar y|_\iota\bigr) + \sum_{k \in \kappa} t_k\, y_k$$
on $A(\iota \oplus \kappa)$, where $\lambda_0 = $ `characterParity χ₀` and $\bar y|_\iota$ is the class of the restriction of $y$ in `F₀.Full`. It then checks that $L$ vanishes on the central relations of `F`. $L$ takes the same value on isomorphic generators, by the two compatibility hypotheses and the constancy of `t`. It also vanishes at $z$, because $\lambda_0$ kills the central vector of `F₀` and $\sum_k t_k = 0$. `GoodFamily.descends` then makes $L$ a form on `F.Full`, and $\psi$ is `parityCharacter` composed with it.

## Two-choice branching

`GoodFamily.TwoChoiceBranching F₀ F P χ₀ k₀` is a property of a paired packet `P` on `F.Full`, a character `χ₀` of `F₀.Full` and a new block `k₀`. Consider the members whose characters agree with `χ₀` on the old generators. Each of them has value $\pm 1$ at the generator of `k₀`, and each of the two values is taken by exactly one of them.

`GoodFamily.twoChoiceBranching` proves this property under four hypotheses. Old blocks isomorphic in `F` are isomorphic in `F₀`, and no old block is isomorphic to a new one. All new blocks are mutually isomorphic, and their number is even. The pairing `P.pairing` is a bijection from the members of `P` onto the characters of `F.Full`. For a sign $\varepsilon = $ `parityCharacter s`, the constant parity $t \equiv s$ has sum $|\kappa|\, s = 0$ because $|\kappa|$ is even. `exists_extension` gives a character with the required values, and surjectivity of the pairing gives a member realizing it. A second such member has a character that agrees with the first on all generators, since the new generators are all equal in `F.Full`. By `addChar_ext` the two characters are equal, and injectivity of the pairing makes the members equal. In the source, the new blocks are the two summands $\phi_{\mathrm{GL}}$ and ${}^c\phi_{\mathrm{GL}}^\vee$, which are isomorphic because $\phi_{\mathrm{GL}}$ is of the same type as $\phi_0$.

`GoodFamily.twoChoiceBranching_coTempered` gives the same uniqueness for the pairing of `F.coTemperedPacket D M h P dual` at `k₀`, still with the members selected by the tempered pairing on the old generators. The co-tempered pairing is the tempered pairing multiplied by `overlapCharacter`, the correction of the co-tempered packet, whose value $c$ at the generator of `k₀` satisfies $c^2 = 1$ (`overlapCharacter_sq`). The co-tempered value $\varepsilon$ is therefore the tempered value $c\varepsilon$, and the tempered branching applies to the sign $c\varepsilon$.

## Scope

The module works only with component characters and paired packets. The bijectivity of the pairing is a hypothesis, and so is the identification of the old-generator restriction with the character of $\pi_0$. The module does not construct the induced representation $I_P(\pi_M)$, its highly non-tempered summands or their standard modules. It also does not identify $s_u$ with a new generator or prove the evaluations of $\langle s_u, \pi\rangle_\psi$ in parts (1) and (2) of the source lemma.
