# Regrouping the refined transfer terms by Lie class: proof

`Langlands.Endoscopy.Weighted.Unramified.classDescentStatement` proves
`Langlands.Endoscopy.Weighted.Unramified.ClassDescentStatement`, the passage
from formula (2) to formulas (5) and (6) in J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §5.4, pp. 153–155.
The statement, its data and its two hypotheses `ClassDescent.IntegralExpansion`
and `ClassDescent.FactorExpansion` are described on the page of the module
[`Langlands.Endoscopy.Weighted.ClassDescent`](ClassDescent.md).

The proof is a finite regrouping of sums. It uses two results of the Library:

- `SurvivingClasses.fibre` (module `Langlands.Endoscopy.Weighted.SurvivingClasses`):
  under `InducedRegular.Comparison`, for every original label \(r\),
  $$
  T_r=n^{-1}\sum_{q=(y,x)}[\mathrm{label}(q)=r]\,\mathrm{index}(q)\,T_{\mathrm{label}(q)},
  $$
  where \(T\) is `InducedRegular.transferTerm`, \(q\) runs over the pairs of a
  surviving twist \(y\) and a class index \(x\) of `ι y`, and `index` is
  `SurvivingClasses.index`;
- `ClassDescent.refined_term` (module `Langlands.Endoscopy.Weighted.ClassDescent`):
  under the two expansions,
  $$
  \mathrm{index}(y,x)\,T_{\mathrm{label}(y,x)}
  =\sum_L\sum_{c'}\kappa_y\,\mathrm{term}_L\bigl(\mathrm{classes}_{y,L}(x,c')\bigr),
  $$
  where \(c'\) runs over the refined orbit indices `(C.A y).orbit x`,
  \(\mathrm{term}_L\) is `LieDescentRow.term` of the row `W L` and
  \(\mathrm{classes}_{y,L}\) is the equivalence `ClassDescent.classes y L` from
  the pairs \((x,c')\) to the Lie classes of `W L`.

## The label of a Lie class

`ClassDescent.toLabel y L c` is the original label
\(\mathrm{label}(y,x)\) of the class index \(x\) of the pair
\((x,c')=\mathrm{classes}_{y,L}^{-1}(c)\).
`ClassDescent.toLabel_classes` records that
\(\mathrm{toLabel}_{y,L}(\mathrm{classes}_{y,L}(x,c'))=\mathrm{label}(y,x)\).

## The regrouped transfer term

`ClassDescent.transferTerm_eq` proves, under `InducedRegular.Comparison` and the
two expansions, that for every label \(r\)
$$
T_r=n^{-1}\sum_y\sum_L\sum_{c}[\mathrm{toLabel}_{y,L}(c)=r]\,\kappa_y\,\mathrm{term}_L(c),
$$
where \(c\) runs over the Lie classes of `W L` (the finite type
`(W L).D.C`, summed with `Fintype.ofFinite`). The Lean proof:

1. rewrites \(T_r\) by `SurvivingClasses.fibre` and splits the sum over the
   pairs \(q=(y,x)\) into sums over \(y\) and \(x\) (`Fintype.sum_sigma`);
2. for each \(x\) with \(\mathrm{label}(y,x)=r\) replaces
   \(\mathrm{index}(y,x)\,T_{\mathrm{label}(y,x)}\) by the double sum of
   `ClassDescent.refined_term`; for the other \(x\) both sides vanish;
3. exchanges the sums over \(x\) and \(L\) (`Finset.sum_comm`) and recombines
   the sums over \(x\) and \(c'\) into one sum over the pairs \((x,c')\)
   (`Fintype.sum_sigma`);
4. reindexes that sum along the equivalence \(\mathrm{classes}_{y,L}\)
   (`Fintype.sum_equiv`), the condition \(\mathrm{label}(y,x)=r\) becoming
   \(\mathrm{toLabel}_{y,L}(c)=r\) by `ClassDescent.toLabel_classes`.

## The two conclusions

`LieDescentRow.Groups W J` asks for a positive integer \(m\) and maps
\(\mathrm{toClass}_d : \mathrm{Fin}\,m\to C(W_d)\to R\) with
\(J(r)=m^{-1}\sum_d\sum_{s<m}\sum_c[\mathrm{toClass}_d(s,c)=r]\,\mathrm{term}_d(c)\).

- For the rows `C.scaled` indexed by the pairs \((y,L)\), the proof takes
  \(m=1\) and \(\mathrm{toClass}_{(y,L)}(s,c)=\mathrm{toLabel}_{y,L}(c)\): one
  auxiliary index per row. By the definitions of `ClassDescent.scaled` and
  `LieDescentRow.term`, the term of `C.scaled (y, L)` at \(c\) is
  \(n^{-1}\kappa_y\,\mathrm{term}_L(c)\); the sum over the pairs splits into
  sums over \(y\) and \(L\) (`Fintype.sum_prod_type`), the sum over `Fin 1`
  has one summand, and the factor \(n^{-1}\) is moved inside the sums of
  `ClassDescent.transferTerm_eq`.
- If \(\kappa_y=1\) for every \(y\), the proof takes \(m=n\), which is positive
  by `SurvivingClasses.pos`, and
  \(\mathrm{toClass}_L(s,c)=\mathrm{toLabel}_{s,L}(c)\): the \(n\) auxiliary
  indices of each row are the surviving twists. The formula of
  `ClassDescent.transferTerm_eq` becomes that of `Groups W` after exchanging
  the sums over \(y\) and \(L\) and removing the factors \(\kappa_y=1\).
