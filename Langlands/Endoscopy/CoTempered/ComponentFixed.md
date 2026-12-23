# Fixed orbit criterion for the component Euler sum

This is an internal reduction for the comparison in the setting of AGIKMS,
Appendix B. Write $P=P_s$ and $U=U_s$ for a stable term. If $Y$ is a
model of an original support grade with outside operator $T$, `Matches`
asks for an equivalence from smooth induction of the unnormalized $Y_U$
to the prescribed piece $F$. The operator condition uses representatives.
For sections $f,k$, suppose that at each $x$ one can choose $y\in Y$ with
$f(\theta^{-1}x)=[y]$ and $k(x)=[Ty]$. The equivalence must then carry
$k$ to the result of applying the prescribed operator to the image of $f$.

`fixed_of_matches` induces the `compareGrade` equivalence. To verify the
operator condition, lift a value of the original section through
`gradeClass`, then use `compareGrade_class` and `compareGrade_action`.
This gives `Fixed` for the actual Jacquet image filtration.

For a fixed orbit represented by $Qw^{-1}$, `OrbitMatch` uses compact
induction from its stabilizer in $P$ as $Y$. It asks for corrections
$\theta(w^{-1})=y w^{-1}a$ with $y\in Q$, $a\in P$, and the above
comparison for any operator with formula
$$
(Tk)(b)=B(\sigma(y)k(a\theta(b))).
$$
Here $\sigma$ and $B$ are the inducing representation and coefficient
operator on the common induced realization. The restriction and operator
computations of `ComponentOrbit` supply this particular $T$ on the
saturated support grade. `models_of_orbitMatches` applies the ordered
support construction using an embedding onto the fixed indices.

`filteredTerms_of_orbitMatches` applies the result to all stable terms.
It assumes a locally compact nonarchimedean, $\sigma$-compact identity
component in the local group model, closed parabolics, compact inducing
quotient, compact containment for each radical, and a common realization
with the specified action on functions. The ordered double-coset covers,
identification of the fixed indices with folded minimal representatives,
and `OrbitMatch` comparisons with the pieces at their simple intersections
remain input. The conclusion is `FilteredTerms`, including the exchanged
steps and the actual unsigned operator on every fixed grade.
