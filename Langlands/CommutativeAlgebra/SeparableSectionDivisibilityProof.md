# Testing scalar divisibility on integral sections

The theorem `separableSectionDivisibility` proves
`SeparableSectionDivisibilityStatement`. Write $S$ for the integers
of the separable closure, $A$ for the smooth $S$-algebra and $d$ for
the nonzero scalar. The argument for vanishing on the special fibre
adapts the one in `Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof`.
To divide repeatedly we put finitely many coefficients in a discrete
valuation ring.

## Vanishing on the special fibre

Let $K$ be the residue field of $S$. If $a$ takes values in the maximal
ideal on all sections, its image $b$ in $K\otimes_S A$ is zero. Indeed,
the special fibre is smooth and reduced. If $b$ were nonzero, inverting
it would give a nonzero smooth $K$-algebra. As $K$ is separably closed,
this algebra has a $K$-point. By `HenselianSections.exists_lift_of_smooth`
the induced special point of $A$ lifts to an integral section, contradicting
the invertibility of the value of $b$. This proves `residue_zero` using
the quotient description of the special fibre.

## Descent and division

Choose a finite presentation $f:S[X]\twoheadrightarrow A$, a polynomial
representative $p$ of $a$ and finitely many generators of the kernel.
Adjoining all their coefficients and $d$ to the original local field
gives a finite extension in the separable closure. Its spectral integers
form a discrete valuation ring $R$ with an injective local map to $S$,
as used in `coefficients`. Write $k$ for its residue field, $\pi$ for a
uniformizer and $I$ for the contraction of $\ker f$ to $R[X]$.
By construction $p$ lifts to $R[X]$ and $I$ generates $\ker f$ upstairs.

In `reflect` we set $B=R[X]/(\mathfrak m_R R[X]+I)$. Evaluation at the
classes of the variables defines a map
$S[X]\to K\otimes_k B$ killing both $\mathfrak m_S$ and the extension
of $I$. Its restriction to $R[X]$ factors through the injection
$B\to K\otimes_k B$ given by $b\mapsto 1\otimes b$. Thus membership
in the extended ideal modulo $\mathfrak m_S$ implies membership
in $I$ modulo $\mathfrak m_R$.

If $\pi$ divides all section values of $a$, `residue_zero` puts the
polynomial representative upstairs in $\mathfrak m_S S[X]+\ker f$.
By reflection the representative downstairs belongs to $(\pi)+I$.
Consequently $a=\pi f(q)$ for a polynomial $q$ whose coefficients
still lie in $R$, with the coefficient inclusion understood. This is
`divide_once`. Write $d$ as a unit times $\pi^n$. After each division
one cancels the nonzero image of $\pi$ in the section values in $S$.
Induction on $n$ in `divide` gives $d\mid a$ in $A$.
