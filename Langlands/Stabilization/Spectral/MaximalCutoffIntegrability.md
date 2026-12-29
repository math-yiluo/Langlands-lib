# One-sided cutoff integrability at a maximal parabolic

`MaximalCutoffIntegrabilityStatement` gives the absolute convergence
needed to unfold a single maximal parabolic term when smaller constant
terms vanish. It specializes the mixed Levi pairing estimate to the
full ambient group.

Fix induction data for a connected reductive group over a number field,
a maximal split torus, a generic cocharacter, reflection data and the
character comparison at the minimal parabolic. Assume Iwasawa decomposition
for the given maximal compact at every standard parabolic and positive
torus compatibility for every Siegel setup.

There is a real $c$ such that for $\alpha(T)>c$ on every simple relative
root the following holds. Take two representatives $f,g$ given by
`RepresentsEigenrow`, writing the same letters for their evaluations on
$G(\mathbb A_F)$. Their levels, differential directions and eigenvalues
may differ. Let $P=P_S$ be a standard parabolic for which $S$ omits exactly
one simple root. Assume $C_I g$ vanishes identically for every $I\subsetneq S$.
Then the function

$$
q\longmapsto C_S g(q)\,\widehat\tau_S^G(H_0(q)-T)\,\overline{f(q)}
$$

is integrable for the Haar quotient measure on
$P(F)\backslash G(\mathbb A_F)^1$. The Lean formula evaluates the product
at the chosen representative of $q$.

The vanishing hypothesis makes the relative truncation of $g$ at $S$
equal its constant term. For a maximal proper parabolic the alternating
cone identity has two terms and identifies $\tau_S^G$ with
$\widehat\tau_S^G$. These two identities explain why the mixed estimate
applies without imposing a vanishing condition on $f$.
