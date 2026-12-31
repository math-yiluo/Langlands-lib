# Transport of the principal terms in the stable recursion

In Arthur, *A stable trace formula I*, §8, (8.1)–(8.2) and the proof of
Proposition 8.1, pp. 104–106, the recursive formula for the stable integral
starts from an ordinary transferred value and subtracts the terms for the
other extensions. Here is a sufficient comparison of the input data for
two such recursions at one added finite place.

`PrincipalModel` uses an `ArithmeticRow` for the trivial Levi datum. The
subgroup is full, the semisimple element is the identity and the model
label maps to the principal label. The model includes a global enumeration,
with the identity in the self coset, and assigns the coefficients `iLevi`
from that list.

`ordinary` writes (8.1) as the sum over the finite support of the model
transfer vector. For two principal models, `Change` assumes a bijection
between these supports. For corresponding classes $k,k'$ and a factor $c_k$
it asks for $\Delta(k)=c_k\Delta'(k')$ and $r'(k')=c_k r(k)$. Hence the
products agree. `Change.transferred` reindexes the finite sum to obtain
equality of the ordinary terms.

By `elements_injective` in `GlobalExtensionElements`, each model's semisimple
cosets index its extensions bijectively. A bijection of the two sets of
cosets taking the self coset to one containing the identity must therefore
preserve the self index. `Change.other` restricts the resulting bijection
to the remaining extensions. `levi_order` identifies the barred centre
order at the principal Levi datum with one, since both fixed subgroups are
the same. As each listed extension is elliptic, equality of the barred
centre orders for corresponding ambient data gives equality of the
coefficients by the formula for `iLevi`.

`ArithmeticMatching` asks for agreement on activity and, at related active
entries, such a pair of models and a change taking each other branch to a
related branch. The preceding equalities give `Matching.step`, hence equal
profiles at every depth. `Enumeration.profiles_of_arithmetic` uses these
comparisons on generators of the finite actions to compare each extension
with its selected representative. `atAdded_of_arithmetic` uses them at a
proper Levi with the given parametrization of its stable integrals and a
principal test whenever its parameter is active. The model changes, the
closure of the relation under the indicated branches and the arithmetic
inputs to those tests remain hypotheses.
