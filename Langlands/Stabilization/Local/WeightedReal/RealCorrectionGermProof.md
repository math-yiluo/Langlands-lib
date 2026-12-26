# Proof of the real correction expansion

`realCorrectionGerm` proves `RealCorrectionGermStatement` of
`Langlands.Stabilization.Local.WeightedReal.RealCorrectionGerm`. In
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 567, the recursion (4) is built from the
coefficients \(r_{\tilde L}^{\tilde L'}(\gamma,\exp(H_L),B)\), and the
authors note after it that the resulting function lies in the space of
logarithmic functions of V.6.1, pp. 564–565. The theorem computes these
coefficients for the ordinary root scale \(B=1\) and shows that they
are logarithmic. It covers the modified
prescription of II.1.4, pp. 191–192, the original one of II.1.2–1.3,
pp. 186–189, and their difference, as in the comparison of II.1.5,
pp. 194–196. The proof has two steps. First, every pole vector lies on
the line of its root. Then the root-product calculation
`projectedCorrection_spec` of
`Langlands.Stabilization.Local.WeightedReal.ProjectedCorrectionProof`
applies. It is combined with the volume expansion
`Weighted.Expansions.rootExpansion` of MW II.3.2, pp. 281–282.

## The pole vectors lie on their root lines

Write \(\ell(v)=\mathbb R v\) for the line of a vector \(v\). The proof
uses only that \(\ell(v)\) is a submodule. It contains every
\(\ell(n v)\) for \(n\in\mathbb N\) (`on_multiple`).

*Rank-one coefficients.* By definition, `rankOneLeading` at a root
\(\beta\) of `C.roots` is a real multiple of the coroot of the rank-one
test at \(\beta\). The hypothesis of the statement puts this coroot on
\(\ell(\beta)\). So `C.leading β` lies on \(\ell(\beta)\) for every
\(\beta\) in `C.roots` (`real_lines`, first step).

*Subtracting higher multiples.* `split_on_line` shows: if \(f(\beta)\)
lies on \(\ell(\beta)\) for every \(\beta\in S\), then so does
`splitRho S f β`, for every vector \(\beta\). The proof is by induction
on the depth \(k\) of the recursion `splitRhoAux S f k`. Depth zero
gives the zero vector. At depth \(k+1\) a vector outside \(S\) again
gives zero. A vector \(\beta\in S\) gives \(f(\beta)\) minus a sum over
the higher multiples \(\gamma=n\beta\) in \(S\). By induction, each
subtracted term lies on \(\ell(n\beta)\subseteq\ell(\beta)\).

*Projection.* `project_on_line` proves the same statement for
`projectedRho L S f`. At \(\alpha\in L\) this is a sum over the
\(\beta\in S\) with restriction \(\alpha\), of the restrictions of
\(f(\beta)\). If \(f(\beta)=t\beta\), linearity of the orthogonal
projection gives the restriction \(t\alpha\). Every summand therefore
lies on \(\ell(\alpha)\).

*Transport to the Levi.* `RealCorrection.descendVector` projects to the
twisted split space `C.b` at the image of \(\alpha\) under the isometry
`C.coord` and pulls back by the inverse isometry. `pull_on_line` shows
that its value at \(\alpha\) lies on \(\ell(\alpha)\) as soon as the
input vectors lie on their root lines. This uses linearity of
`C.coord.symm` and `LinearIsometryEquiv.symm_apply_apply`.

`real_lines` combines these steps. `C.modifiedVector` projects
`splitRho C.roots C.leading` to `C.B`, so its values lie on the root
lines. `C.modified` descends it. `C.arthurVector` at \(\beta\) sums over
the positive multiples \(\delta=n\beta\) of \(\beta\) among the real
roots. Each summand is the projection of the leading coefficients of
the indivisible roots, evaluated at \(\delta\). By `project_on_line` it
lies on \(\ell(\delta)\subseteq\ell(\beta)\). `C.original` descends
`C.arthurVector`. So \(\rho(\alpha)\in\ell(\alpha)\) for every
\(\alpha\in L\) when \(\rho\) is `C.modified` or `C.original`. Since each
line is a submodule, the same holds for `C.modified - C.original`.

`scalar_eq` turns the line property into the first assertion of
`RealPoleExpansion`. If \(\rho(\alpha)=t\alpha\) and \(\alpha\ne0\),
then \(\langle\alpha,\rho(\alpha)\rangle/\langle\alpha,\alpha\rangle=t\),
since \(\langle\alpha,\alpha\rangle\ne0\). This quotient is `poleScalar`.
If \(\alpha=0\), both sides of \(\rho(\alpha)=q_\alpha\alpha\) vanish.

## The chamber values

`pole_expansion` proves `RealPoleExpansion` for every \(\rho:L\to L\)
with the line property and the family
\(H\mapsto\)`correctionFamily L ρ (expRootBase H)`. The families
`C.mwFamily` and `C.arthurFamily` are of this form by definition, as is
the comparison family in the statement.

Take \(q=\)`poleScalar L ρ` and the constant scale \(t_\alpha=1\).
`realRootBase` with this scale at \(H\) is \(|e^{x}-e^{-x}|\) with
\(x=\langle\alpha,H_L\rangle\). This is
`expRootBase (L.orthogonalProjectionOnto H) α`, by unfolding `pullRoot`
and `innerSL`. Replacing \(\rho\) by \(\alpha\mapsto q_\alpha\alpha\)
(`scalar_eq`) then shows that `realLeviValue R a L K` of the family is
`projectedCorrection R a L K q t`, for every \(K\).

`projectedCorrection_spec R a` gives, for \(L\in\)`leviSpaces R a`:

- for each nonzero restricted root \(\alpha\) of `R` on \(L\), the form
  `pullRoot a L α` lies in `projectedForms R a`;
- `projectedRootSum R a L L q t = 1`;
- for \(K\in\)`leviSpaces R a` with \(K\le L\), the sum
  `projectedRootSum R a L K q t` lies in `logFunctions R a`, and it equals
  `projectedCorrection R a L K q t` under `RootExpansionStatement`.

The volume expansion `Weighted.Expansions.rootExpansion` discharges this
hypothesis. Hence the chamber value at \(K\) is the Gram sum
`projectedRootSum` with unit scales. It is a logarithmic function, and
at \(K=L\) it is one. Applied to `C.modified`, `C.original` and their
difference, `pole_expansion` gives the three expansions of the
statement.

## Regularity of the projected heights

Let \(H\) be in the regular set `regular R a` and let \(\alpha\) be a
nonzero restricted root of `R` on \(L\). By the first item above,
`pullRoot a L α` is one of the forms in `projectedForms R a`. These
forms define the regular set, so
\(\langle\alpha,H_L\rangle=\)`pullRoot a L α H`\(\ne0\). This is the
membership of \(H_L\) in `regularHeights ((restrictedRoots L R).erase 0)`.
The first item holds for any \(q\) and \(t\); the proof uses the
coefficients of `C.modified` and unit scales.
