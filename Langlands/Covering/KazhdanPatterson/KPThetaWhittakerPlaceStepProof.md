# Removing one place from a Whittaker expansion

`kpThetaWhittakerPlaceStep` proves `KPThetaWhittakerPlaceStepStatement`, the
one-place relation of Kazhdan and Patterson, *Corrections to Metaplectic forms*
(1985), p. 419. For all sufficiently large finite sets \(S\) and every \(v\notin S\),
let \(c'\) be any coefficient function at \(S\cup\{v\}\). A coefficient function
at \(S\) is then given by
\[
  c_S(\eta)=
  \begin{cases}
    T_v\,c'(\eta) & \eta\in\widetilde H_{\mathbb A}(S),\\
    0 & \text{otherwise},
  \end{cases}
  \qquad T_v=\texttt{kpWhittakerCorrection}\ r\ \{v\}.
\]

The proof applies `kpThetaWhittakerPlaceStepStatement_of_fibre` to
`kpThetaWhittakerPlaceFibreStatement`. The reduction enlarges the exceptional
set by the finitely many places where the lifted level in the torus need not
lie in the chosen maximal abelian subgroup. It then groups the expansion at
\(S\cup\{v\}\) by torus cosets at \(S\). The coefficient and the Whittaker
integral transform by inverse factors, so their product is independent of
the representative. For each representative \(\eta\), the fibre identity
evaluates the sum over local cosets at \(v\) as \(T_v c'(\eta)\) times the
Whittaker integral at \(S\). Summing gives the required expansion. The
restriction preserves the transformation law, and extension by zero gives
the support condition.
