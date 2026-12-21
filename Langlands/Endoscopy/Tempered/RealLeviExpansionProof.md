# Computing the archimedean matrix trace

`Langlands.Endoscopy.Tempered.WeakGlobalization.realLeviExpansion` proves `RealLeviExpansionStatement`. The input data and their relation to the real packet formulas are described in the statement. The argument computes a trace of the actual block without an additional numerical trace identity.

## Finite trace coordinates on a constituent

First suppose $A$ is an operator on a complex Hilbert space with a finite expression

$$
 A x=\sum_j\phi_j(x) w_j
$$

for continuous linear functionals $\phi_j$. Take $B$ from finite-dimensional Euclidean space sending the coordinate vectors to $w_j$ and let $C$ have coordinates $\phi_j$. Then $A=BC$. The Library results `operatorTrace_finite_compression` and `operatorTrace_eq_sum_diagonal` compute its trace as $\operatorname{tr}(CB)=\sum_j\phi_j(w_j)$. There is no independence requirement on $w_j$.

Fix an occurrence with inclusion $I$, projection $p$ and class $i$ over $m$. Write $f=\psi(t)$, $W$ for its ambient operator model and $A_W=W.R\,W.\mathrm{action}(f)$. If $v_j,\ell_j$ are the basis vectors and dual functionals in the finite trace model at $f$, set

$$
 w_j=pv_j,\qquad \phi_j(x)=\ell_j(A_W I x).
$$

Continuity of these last functionals is a hypothesis. Apply $p$ to the finite image expansion of $A_W I x$. The integrated action, the normalized relation and $pI=1$ identify $pA_W I$ with $c_m\chi_i(b)\pi_i(t)$ at the ambient component $b$. The finite trace computation, `operatorTrace_smul` and the global character property thus give

$$
 \sum_j\ell_j(A_W I p v_j)=c_m\chi_i(b)\Theta_i(t).
$$

## Reassembling the trace

`Model.integrated` turns each diagonal matrix integral into $\ell_j(A_W v_j)$. Insert the identity $\sum_{m,k}I_{mk}p_{mk}=1$ on $v_j$, exchange the finite sums, and apply the occurrence calculation. The localization square for normalizers and the lift identity give the specified local component. Its based expression and character multiplicativity give

$$
 \chi_i(x_0+\iota(P.\mathrm{restrict}(e(b))))=
 \chi_i(x_0)\,\mathrm{parityCharacter}(P.\mathrm{label}(m)(P.\mathrm{restrict}(e(b))))
$$

for $b$ in the global comparison index. Factoring the common Levi sign and normalization gives `Expands`.

Character values at the origin are units and are constant under outer conjugation. Hence `realLeviSeparation` supplies independence, and the zero test gives nonemptiness. The final example checks the specialization to `Simultaneous.Family.arch`. Given coverage, `WeakLeviTestsStatement` and `LeviIsolationStatement`, the tuple $v\mapsto\psi_v(t_v)$ realizes the Levi product in `Family.comparison` for every component at once. The example derives independence of the products and the implication from `Factors` to `LeviFactors` with those inputs.
