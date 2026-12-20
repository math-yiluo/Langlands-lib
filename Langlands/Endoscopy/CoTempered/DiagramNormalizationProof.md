# Comparing the two graded multipliers

`MainDiagram.diagramNormalization` proves
`MainDiagram.DiagramNormalizationStatement`, the scalar calculation in Step 3
of the proof of Theorem 6.5.1 of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
pp. 115–116. For $T_Y=\phi_A\otimes Y^\vee$ and $T_Z=\phi_A\otimes Z^\vee$
over $E$, the two multipliers factor as
$a_Y(s)=C(s)\gamma_A(s,T_Y,\psi_E)$ and $a_Z(s)=C(s)\gamma_A(s,T_Z,\psi_E)$
with the common factor
$C(s)=\lambda(w)^{-1}\lambda(E/F)^{mn}\gamma_A(2s,R,\psi_F)$, and the three
factors are nonzero on a punctured neighborhood of zero. The Lean proof
applies induction to the epsilon factor and to both Euler denominators, and
then uses nonvanishing of the normalized gamma factors off zero.

**Dimension of the mixed grade.** The private lemma `mixed_dimension` shows
`GradedPair.dimension F E (mixedPair A Y) = m * n`. This dimension is the
rank of the dual of the geometric realization of $T_Y$. Taking the dual
preserves rank (`FiniteRepresentation.rank_dual`), and the underlying space is
a universe lift of the space of complex functions on $\operatorname{Fin}(mn)$.

**Induction of the modified gamma factor.** The private lemma
`induced_mixed_eq` proves, for every complex $s$,

$$
\gamma_A(s,\operatorname{Ind}_{E/F}T_Y,\psi_F)
 =\lambda(E/F)^{mn}\,\gamma_A(s,T_Y,\psi_E),
$$

that is, `inducedMixed μ A Y s = fieldLambda μ ν ^ (m * n) * mixedFactor A Y ψE ν s`.
Both sides are Arthur's modified gamma $\varepsilon(s)L(1+s)/L(s)$ for the
normalized epsilon system. The induced grade has weight one, so its spectral
argument is $s$. For the epsilon factor, `GradedPair.epsilon_induced` is
applied with the normalized system, the two parameter Frobenius elements, the
trace character and the inputs `systemInductionCorrection` and
`inducedPairFactors`. It gives the constant $\lambda(E/F)$ raised to the
dimension of the grade, which is $mn$ by `mixed_dimension`. The first
component of `inducedPairFactors` identifies the Euler denominators of the
induced pair and of the original pair. Inverting them gives the same
L-factors before and after induction, at $s$ and at $1+s$.

**Pointwise factorization.** The private lemma `multiplier_eq` substitutes
`induced_mixed_eq` in `gradedMultiplier`, expands the inverse of the product
and rearranges the factors into
`commonMultiplier μ ν R I (m * n) s * mixedFactor A Y ψE ν s`. For $Z$ the
hypothesis `w.rep = w₀.rep` rewrites `I w₀.rep` to `I w.rep`, so both
multipliers use the same Weyl product and the same common factor.

**Nonvanishing near zero.** In `commonMultiplier` the Weyl product and the
induction constant are units, so the first two factors are nonzero. The
lemma `normalizedGamma_eventually_ne_zero` gives nonvanishing of
$\gamma_A(\cdot,R,\psi_F)$ on a punctured neighborhood of zero. It is pulled
back along $s\mapsto 2s$, which maps the punctured neighborhood filter of
zero into itself and keeps nonzero arguments nonzero (`twice_tendsto`). The
same lemma, applied over $E$ to $T_Y$ and to $T_Z$ with $\psi_E$, gives the
nonvanishing of the two mixed factors. The intersection of these three
events, together with the pointwise factorization, is the second assertion.
