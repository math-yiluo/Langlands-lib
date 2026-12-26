# The second-order coefficient of an element of a symmetric algebra

Let \(R\) be a commutative ring and \(M\) an \(R\)-module. An element \(\Phi\) of the symmetric
algebra \(\operatorname{Sym}_R M\) is a polynomial function on the dual of \(M\). This module
extracts from \(\Phi\) a symmetric bilinear form: the second-order term of \(\Phi\) at the
origin, polarised. Nothing in the construction needs a grading of \(\operatorname{Sym}_R M\),
a basis of \(M\) or the invertibility of \(2\): the form is read off a two-variable jet.

## The test algebra and the coefficient

- `Test A` is \(A[\varepsilon_1,\varepsilon_2]/(\varepsilon_1^2,\varepsilon_2^2)\), realised
  as the dual numbers over the dual numbers over \(A\) (the outer square-zero variable is
  \(\varepsilon_2\)).
- For \(R\)-linear maps \(a,b : M\to A\), `firstSecond a b` is the \(R\)-linear map
  \(m\mapsto\varepsilon_1a(m)+\varepsilon_2b(m)\) into `Test A`, and `taylor a b` is the
  \(R\)-algebra map \(\operatorname{Sym}_RM\to\) `Test A` extending it, that is, evaluation of
  \(\Phi\) at the point \(\varepsilon_1a+\varepsilon_2b\).
- `secondCoeff Φ a b` is the coefficient of \(\varepsilon_1\varepsilon_2\) in
  `taylor a b Φ`.

## Jets

`IsJet Φ c m Q` says that \(Q\in M\otimes_RM\) is fixed by the swap of the factors and that,
for every commutative \(R\)-algebra \(A\) (in the universe of `A`) and all \(a,b\),
\[
  \Phi(\varepsilon_1a+\varepsilon_2b)
  = c + \varepsilon_1a(m) + \varepsilon_2b(m) + \varepsilon_1\varepsilon_2\,(a\otimes b)(Q),
\]
where `pair a b` is the map \(m\otimes m'\mapsto a(m)\,b(m')\) on \(M\otimes_RM\).

- `isJet_algebraMap`, `isJet_ι`, `isJet_add`, `isJet_mul`: constants, elements of \(M\), sums
  and products have jets; for a product the jet is
  \((cc',\ c\,m'+c'\,m,\ c\,Q'+c'\,Q+m\otimes m'+m'\otimes m)\), the Leibniz rule.
- `exists_isJet`: every \(\Phi\) has a jet, by induction on \(\Phi\)
  (`SymmetricAlgebra.induction`).
- `IsJet.secondCoeff_eq`: if \(\Phi\) has the jet \((c,m,Q)\) then
  `secondCoeff Φ a b = pair a b Q`.

## Properties of the coefficient

- `secondCoeff_add_left`, `secondCoeff_add_right`, `secondCoeff_smul_left`,
  `secondCoeff_smul_right`: the coefficient is \(A\)-bilinear in \((a,b)\); this is read off
  the jet, through the corresponding lemmas `pair_add_left`, … for `pair`.
- `secondCoeff_comm`: it is symmetric in \((a,b)\), because the quadratic term \(Q\) of a jet
  is swap-invariant (`pair_swap`).
- `map_secondCoeff`: it commutes with every \(R\)-algebra map \(f : A\to B\):
  \(f(\text{secondCoeff}\,\Phi\,a\,b)=\text{secondCoeff}\,\Phi\,(f\circ a)\,(f\circ b)\)
  (`map_pair`).
- `secondCoeff_add`, `secondCoeff_smul`, `secondCoeff_sum`: it is \(R\)-linear in \(\Phi\),
  since `taylor a b` is.
- `secondCoeff_ι_mul_ι`: for \(m,m'\in M\),
  `secondCoeff (ι m * ι m') a b` \(=a(m)\,b(m')+a(m')\,b(m)\).

## The form

For an \(A\)-module \(N\) and an \(A\)-linear map \(\kappa : N\to\operatorname{Hom}_R(M,A)\),
`secondForm Φ κ` is the bilinear form \((x,y)\mapsto\) `secondCoeff Φ (κ x) (κ y)` on \(N\)
(`secondForm_apply`); it is symmetric (`secondForm_isSymm`).
