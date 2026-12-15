# A lift of order four and the two signs on a line

The namespace `Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour` specializes [the extension criterion](UnitaryExtension.md) to $N=1$. Let $W=\mathbb Z/4\mathbb Z$, written multiplicatively, and let $c$ be the residue of $1$. Take $H=\{1,c^2\}$. The class of $2$ is $d=c^2\ne 1$, and conjugation by $c^{-1}$ is trivial. This choice makes the factor $\chi(d)$ visible even in dimension one.

Lean checks subgroup closure and the index-two test by finite computation. For the latter, $c$ is outside $H$ and every $w$ satisfies $wc\in H$ or $w\in H$. The definition `chi` uses $\chi(1)=1$, $\chi(d)=-1$. Its multiplication law follows by the four cases and $d^2=1$. The two elements are fixed by conjugation and their values are self-inverse. `chi_conj` and `chi_square` prove the two character conditions with $\kappa=-1$.

## Specialization

`trivialSection` is the right inclusion $w\mapsto (1,w)$. The closed proposition `LineStatement` states the following facts together.

* Its restriction is the trivial representation, and $\rho=1$, $C=1$ satisfy `Relations`.
* The restriction satisfies `ForUnitary` and has matrix parity $+1$.
* Twisting the restriction by `chi` gives `lineRepresentation chi`. This line has matrix parity $-1$ and does not extend by ordinary restriction.

To see the expected signs, $\Phi_1=1$ and $\theta(z)=z^{-1}$. Every ordinary restriction must have $\rho(d)=C\theta(C)=1$. The twist changes this value to $-1$. For each of these lines the scalar Gram matrix $A=1$ gives invariance since both character values square to one. The transpose equation is $1=\eta\rho(d)$ for the line in question, which forces the displayed sign. Thus the negative parity on this line comes from the lift square in the symmetry condition.

The four `example` terms take the respective general statements as hypotheses. They specialize reconstruction to `trivialSection`, obtain the relations from the Gram equations for $C=1$ using symmetry of a one-by-one matrix, specialize ordinary extension to parity $+1$, and apply the twisted image criterion to `lineRepresentation chi` at parity $-1$. These are conditional applications. The file states `LineStatement` without proving it.

## Origin

This finite example is a specialization of the algebraic relations extracted from C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, `mok-1206-0882-v5`, p. 6 (1.0.2), §2.1 pp. 6–7 (2.1.1) and Weil action, p. 9 (2.1.7)–(2.1.9), §2.2 pp. 11–13 (2.2.2)–(2.2.8) and Lemma 2.2.1. PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`. The cyclic group is chosen for the calculation and carries no Weil group interpretation here.
