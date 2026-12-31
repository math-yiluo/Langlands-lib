# Counting by successive images in eigenspaces

For a predicate $P(s,x)$ on a real parameter and a vector in a complex vector
space, `HasPolynomialRowSpan` bounds the dimension spanned by any finite
family satisfying $P$ with $|s|\le R$ by $CR^k$, for all $R\ge1$. This is
an algebraic form of a spectral count, intended for functions and their
constant terms before any choice of Hilbert norm on the image.

## Elimination at a fixed constraint

Suppose $(e_i,b_i)$ belongs to a linear relation $L(s_i)\subseteq E\times B$
and $A b_i=s_i b_i$ for a fixed complex linear operator on $B$.
`HasPolynomialRowSpan.eliminate` constructs $v_i$ with
$(v_i,0)\in L(s_i)$ such that

$$
 \dim\operatorname{span}\{e_i\}\le
 \dim\operatorname{span}\{v_i\}+\dim\operatorname{span}\{b_i\}.
$$

Choose a basis $b_{u(j)}$ among the image vectors. Apply $A$ to each
expansion $b_i=\sum_j c_{ij} b_{u(j)}$. Uniqueness of the coefficients
shows that $s_{u(j)}=s_i$ whenever $c_{ij}\ne0$. Thus subtracting the same
combination of the pairs leaves a pair in $L(s_i)$ with second entry zero.
The original rows are spanned by the adjusted rows and the selected lifts,
which proves the inequality. This works with repeated parameters, zero
images and multivalued relations.

`HasPolynomialRowSpan.of_image` combines a polynomial bound for the rows
allowed in the zero fibre with one for the allowed images. It uses the
sum of the constants and the larger of the two exponents.

## Finite families of constraints

`HasPolynomialRowSpan.of_flag` starts with all constraints imposed and removes
them in decreasing order of a natural number degree. For each step it
suffices to treat sectors that still satisfy every strictly lower-degree
constraint. Strong induction on the set of omitted constraints restores
one of least degree and then uses the step. In the application to standard
parabolics, degree is the size of a subset of simple roots. This order keeps
all strictly smaller constant terms zero when applying the image argument.
