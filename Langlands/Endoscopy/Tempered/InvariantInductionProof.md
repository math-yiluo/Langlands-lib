# An invariant test detecting the operator sum on the fixed inductions

`Langlands.Endoscopy.Tempered.invariantInduction` proves
[`InvariantInductionStatement`](InvariantInductionStatement.md). The module
also contains the public lemma
`Langlands.Endoscopy.Tempered.invariantOperatorNonvanishing`, the same
conclusion for an arbitrary finite family of admissible representations with
finite splittings, before the specialization to induced representations.

Write $W(V)$ for the space `functionals U χ` of $(U,\chi)$-equivariant linear
functionals on a representation $V$, $\Theta_\sigma$ for the character
distribution `Character.distribution μ σ` of an admissible representation
$\sigma$, and
$$\operatorname{outerAverage}_c(t)=\tfrac12\bigl(t+t\circ c^{-1}\bigr)$$
for a Schwartz–Bruhat function $t$ and a topological group automorphism $c$
of $G$.

## Why averaging needs prepared values

The required test is invariant under the involution $c$. Averaging an
arbitrary test under $c$ makes it invariant, but changes its character values:
$\Theta_\sigma(t\circ c^{-1})$ is the value of the pulled back representation
$\sigma\circ c$ at $t$, not of $\sigma$. The proof therefore chooses $t$ so that
the prescribed values hold both on the original representations and on their
pullbacks along $c$; the average then keeps them. No assumption that $c$
permutes the original family, fixes its classes or commutes with the
operators is needed.

## Step 1: interpolation on a finite family (`interpolate`)

Let $\rho_a$, $a\in F$, be a finite family of irreducible admissible
representations of $G$, possibly with repetitions up to equivalence. Group the
indices into equivalence classes of the relation "$\rho_a\simeq\rho_b$" and
choose a representative of each class. The representatives are pairwise
inequivalent, so `BaseChange.exists_twistedDistribution_test_values`, applied
with the identity twist (its compact open subgroups come from
`BaseChange.exists_compact_openSubgroup_symm_mem`) and with the identity
operators, gives a test $t$ whose ordinary character value
(`BaseChange.twistedDistribution_one`) on each representative is
$1$ if the representative has a nonzero Whittaker functional and $0$
otherwise. Both sides transport along an equivalence:
`Character.distribution_eq_of_equivariant` for the character value and
`hasFunctional_iff_of_equiv` (with the reformulation `hasLine` of a nonzero
functional as nontriviality of $W$) for the existence of a functional. Hence
$$\Theta_{\rho_a}(t)=\begin{cases}1,&W(\rho_a)\neq0,\\0,&W(\rho_a)=0\end{cases}$$
for every $a\in F$.

## Step 2: the invariant test (`invariantTest`)

Assume that $c$ is involutive and preserves the Haar measure $\mu$, and that
$c(u)=d(u)$ on $U$ for an automorphism $d$ of $U$ with $\chi\circ d=\chi$.

1. Apply Step 1 to the doubled family indexed by $\mathrm{Bool}\times F$,
   consisting of the $\rho_a$ and the pullbacks $\rho_a\circ c$. The
   pullbacks are admissible and irreducible by
   `isAdmissible_comp_continuousMulEquiv` and
   `isIrreducible_comp_continuousMulEquiv_iff`.
2. For each $a$, $W(\rho_a\circ c)=W(\rho_a)$ as subspaces of the dual
   (`sameFunctionals`): a functional is $(U,\chi)$-equivariant for
   $\rho_a\circ c$ exactly when it is for $\rho_a$, because $c$ acts on $U$
   through the bijection $d$ and $\chi(d(u))=\chi(u)$. So the prescribed value
   on $\rho_a\circ c$ is the same indicator as on $\rho_a$.
3. Put $f=\operatorname{outerAverage}_c(t)$. Since $c$ is involutive,
   $c^{-1}=c$, hence $f\circ c=f$ and $\operatorname{outerAverage}_c(f)=f$.
4. By `BaseChange.distribution_comp_equiv`, together with
   $c_*\mu=\mu$, the value $\Theta_{\rho_a}(t\circ c^{-1})$ equals
   $\Theta_{\rho_a\circ c}(t)$. Therefore
   $$\Theta_{\rho_a}(f)=\tfrac12\bigl(\Theta_{\rho_a}(t)+\Theta_{\rho_a\circ c}(t)\bigr)$$
   is the average of two equal indicators, which is the indicator itself.

## Step 3: the finite-family lemma (`invariantOperatorNonvanishing`)

Let $Y_b$, $b\in J$, be a finite family of admissible representations with
intertwining endomorphisms $T_b$ and finite splittings $\Delta_b$ into
irreducible admissible occurrences. Assume $\dim W(Y_{b_0})=1$,
$W(Y_b)=0$ for $b\neq b_0$, and $T_{b_0}$ surjective. Write
$A=\operatorname{operatorSum}(T)$, so that
$A(f)=\sum_b\operatorname{tr}(Y_b(f\,d\mu)\,T_b)$.

1. `operatorNonvanishing` gives a test $t$ with $e:=A(t)\neq0$ and
   $\Omega\circ T_{b_0}=e\,\Omega$ for every $\Omega\in W(Y_{b_0})$.
2. Put $S_b=e^{-1}T_b$. The hypotheses of `fixesGenericOfWhittaker` hold for
   $S$: only $b_0$ has a nonzero functional, $W(Y_{b_0})$ is a line, and a
   nonzero $\Omega$ on it satisfies $\Omega\circ S_{b_0}=\Omega$. Hence
   `FixesGeneric S Δ U χ` holds, and `genericCoefficient` gives coefficients
   $c_a$ on the occurrences with
   $\operatorname{operatorSum}(S)=\sum_a c_a\,\Theta_a$ and
   $\sum_{a\text{ generic}}c_a=1$.
3. Step 2, applied to the family of all occurrences $(\Delta_b)_a$, gives a
   test $f$ with $f\circ c=f$, $\operatorname{outerAverage}_c(f)=f$ and
   $\Theta_a(f)$ equal to the generic indicator of each occurrence. Hence
   $\operatorname{operatorSum}(S)(f)=\sum_{a\text{ generic}}c_a=1$.
4. Each summand of the operator sum is linear in the operator
   (`BaseChange.twistedDistribution_smul`), so
   $\operatorname{operatorSum}(S)=e^{-1}A$ and $A(f)=e\neq0$.
5. On $W(Y_{b_0})$, composition with $T_{b_0}$ is multiplication by
   $e=A(f)$ by the first item. For $b\neq b_0$ every functional is zero, and
   the identity $\Omega\circ T_b=A(f)\,\Omega$ is trivial.

## Step 4: the fixed inductions (`invariantInduction`)

Here the family is $Y_b=\operatorname{Ind}_P(\rho_b)$ over the Weyl-fixed
classes $b\in I$ (`FixedClass ρ w.levi.toMulEquiv`), and
$T_b=w.\mathrm{selfMap}(\rho_b,R_b,A_b)$ is the composite of $R_b$ with the
map `P.map (A b)` induced by the paired Levi equivalence $A_b$.

1. `Whittaker.bruhatHeredity`, whose closedness, compactness, localization,
   openness, geometry and smoothness hypotheses are those of the statement,
   gives a linear equivalence
   $W_{U_M,\chi_M}(\rho_b)\simeq W_{U,\chi}(Y_b)$ for each fixed class $b$.
2. The unique generic Levi index $b$ is Weyl-fixed by hypothesis, so it
   defines an element $b_0\in I$. By the multiplicity hypothesis and the
   equivalence, $\dim W(Y_{b_0})=1$. If $W(Y_{b'})\neq0$ for some $b'\in I$,
   the equivalence makes the Levi functionals of $\rho_{b'}$ nontrivial, so
   $b'=b_0$ by uniqueness.
3. `P.map (A b₀)` is the intertwining map of an equivalence, hence surjective
   (`ontoEquiv`), and $R_{b_0}$ is surjective by hypothesis, since $b_0$ is
   generic. So $T_{b_0}$ is surjective.
4. `invariantOperatorNonvanishing` applied to $Y$, $T$ and $\Delta$ gives the
   conclusion of the statement.

## Dependencies

Beyond the statement, the proof uses `operatorNonvanishing` (module
`Langlands.Endoscopy.Tempered.OperatorNonvanishingProof`), with
`fixesGenericOfWhittaker` and `genericCoefficient` from the modules it
imports, `Whittaker.bruhatHeredity` from
`Langlands.Representation.Whittaker.BruhatHeredityProof`, the transport of
admissibility and irreducibility along group automorphisms
(`Langlands.Representation.CuspidalSupport.GroupTransport` and
`Langlands.Representation.CompactCoefficient.GroupTransport`), and the
transport of character distributions from
`Langlands.BaseChange.TwistedLocalGroupTransport`. It uses no stabilization,
local intertwining relation or co-tempered input, and does not determine the
eigenvalue $A(f)$ beyond its nonvanishing. The sources for the statement are
listed on its page.
