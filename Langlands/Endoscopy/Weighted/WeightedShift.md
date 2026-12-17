# Constant terms of the shifted weighted forms

`Langlands.Endoscopy.Weighted.Unramified.WeightedShiftStatement` applies
the finite recursion of `LogGerm.LeviRecursion` to the forms of
`WeightedForms`. The source is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
II.1.5(3) p. 196, II.1.7 pp. 199–201, II.3.1–2 pp. 276–282,
II.4.1–3 pp. 300–304 and II.4.7 pp. 307–308
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Ordinary terms

Fix a starting Levi $M$. Write $r_M^H$ for the weighted unit-test form
with ambient Levi $H$. A `WeightedDescent` specifies a family of these
forms and, for $M\subsetneq L\subseteq H$, the maps $\gamma\mapsto
\gamma^L$ and forms $r_L^H$. Its `space` is the complex span of specified
orbital generators. For every generator $\gamma$, `BasisSum.value` gives
$b_L(\gamma,a)$ as a finite sum of monomials in the roots of $L$, each
multiplied by a real scalar. The independent root families have positive
length for each such $L$. In the formula on p. 282 the scalars are signed
covolumes. Their values are inputs here.

`Realizes` identifies the top form, requires that shifts preserve the
span and specifies two separate inputs. `Estimate` is the deformation
bound of II.1.5(3) at the hyperspecial test. On each generator in row
$H$, the expression
$$r_M^H(\gamma)-r_M^H(a\gamma)-
\sum_{M\subsetneq L\subseteq H} b_L(\gamma,a)r_L^H((a\gamma)^L)$$
must be bounded in absolute value by $C d(a)^e$ with $C,e>0$ in general
position near one. Here the orbital argument on $L$ is expressed by
induction, as appropriate at shifts preserving the connected centralizer.
The constants may depend on the generator and row. `Descends` requires
II.4.1(1) for each intermediate form, so that
$$r_L^H(\eta^L)=\sum_R d_M^H(L,R)r_M^R(\eta)$$
for every $\eta$ in the span. The root and partner hypotheses are those
of `LeviDiagram`.

`OrdinaryShiftStatement` asks for the explicit representative given by
`approximate` at depth $|S_H|$ on every generator. Its difference from
$r_M^H(\gamma)$ must lie in the positive span for $S_H$, and its error
must have a power saving on the common admissible domains. Indeed each
admissible domain lies in general position, and substitution of the
descent identity gives the rows of `LeviRecursionStatement`. For an
arbitrary element of the span, the conclusion is an expansion of the
top form with its actual unshifted value as constant. Linearity applies
to the expanded functions and constants even if the coefficients
$b_L(\gamma,a)$ depend nonlinearly on the generator.

## Stable and endoscopic terms

At a node of the stable recursion and for a fixed stable distribution
$\delta$, `Auxiliary.ShiftData` requires ordinary descent data and a
finite set of disjoint central cosets resolving the integral for $\delta$
and uniformly for its shifts near one. The translated lifts at the
representatives must be in the ordinary span, and lifting must intertwine
the shifts locally there. The finite set may vary with $\delta$ and the
node. These hypotheses concern the particular choices of lifts and the
supports of the integrands.

`StableShiftStatement` gives expansions at the three successive operations.
The central average is a finite sum locally by `CentralSumStatement` in
`EquisingularComparison`. The recursion defining `Tower.s` subtracts a
finite sum at smaller dimension. The final `Tower.rE` sums over the
elliptic lifts. At each operation the specified constant is the value of
the same operation on the unshifted distribution. The common root set on
the stable split center may contain the roots for all these terms. The
pullback to the twisted center and uniqueness of constants are separate
steps. This formulation uses the analytic estimates and the geometric
realization of descent as inputs and leaves the individual $\rho_J$
unidentified.
