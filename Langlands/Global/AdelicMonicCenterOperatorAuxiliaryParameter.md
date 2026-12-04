# Central separation with an auxiliary parameter fixed on the modulus lines

## Statement

`MonicCenterOperatorAuxiliaryParameterStatement` concerns a real normed space \(E_1\),
topological spaces \(E_2\) and \(E_0\), a complex algebra \(A\) and a finite-dimensional complex
algebra \(D\). Let \(Y \subseteq E_1 \times E_2\) and \(v \in E_1\) be such that \(Y\) contains the
whole real test line \(\{(y_1 + t v, y_2) : t \in \mathbb R\}\) through each of its points. Let
\(c : E_1 \to E_0\) be continuous and constant along these lines on \(Y\). Let
\(\kappa(y_1) = \kappa_0 + \kappa'(y_1)\) be affine with continuous real-linear part
\(\kappa'\) of nonzero slope \(\kappa'(v) \ne 0\). Let \(z_0, \dots, z_{n-1} \in A\) and
algebra maps \(f(x, y_2) : A \to D\) for \(x \in E_0\), \(y_2 \in E_2\), such that the images
of the lower coefficients \(z_i\) are continuous under every complex-linear observation of
\(D\).

Then there is a closed set \(Z\) with \(Y \subseteq \overline{Y \setminus Z}\) such that for every
\(y \notin Z\), with \(s = \kappa(y_1)\), the image of the monic operator
\(s^n \cdot 1 + \sum_{i<n} s^i z_i\) under \(f(c(y_1), y_2)\) has a right inverse coming from
\(A\): there is \(w \in A\) with
\(f(c(y_1), y_2)\bigl((s^n + \sum_i s^i z_i)\, w\bigr) = 1\).

## Proof

Apply the published determinant test `exists_closed_exception_of_monic_center_operator` to
the image of \(Y\) under the graph map \(y \mapsto (y_1, c(y_1), y_2)\). The image again
contains the test lines because \(c\) is constant on them. The resulting closed set pulls
back under the continuous graph map to a closed set in \(E_1 \times E_2\). Projection forgetting
the middle coordinate is continuous and maps the graph of \(Y\) outside the exceptional set
into \(Y\) outside its preimage, so density passes to \(Y\).

## Source

In a derived archimedean centre-operator argument for the generic separation step of Lapid's
Proposition 5 (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
Clay Math. Proc. 13, 2011, §6, printed p. 323), applied on the Levi in §7, printed p. 324, the
coefficient map for the second family depends on the outer split exponent of the first
family. That exponent is fixed along the lines in the intrinsic modulus direction of the first
parameter, which is the role of \(c\).
