# Transfer and inversion of a sum over local Levis

Arthur, *A stable trace formula I. General expansions*, pp. 83–85, (6.1)–(6.5), prescribes weighted values on extended endoscopic arguments and uses inversion over $F_V$ to determine the ordinary coordinates. As noted after (6.5), data over $F$ alone need not determine the answer. The all-place expansion is motivated by Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.1.11 (1), p. 606, and VI.4.5 (2)–(3) and Proposition (i), pp. 686–687. This module proves a compatibility of these constructions used in the invariant comparison in Arthur, *A stable trace formula III*, pp. 22–23.

Let $z_{v,L_v}(a)$ be the local weighted values in ordinary coordinates, with the test fixed. Write $r_v(\delta_v,a)$ for the local transfer rows, including the chosen normalizations. For a family of coefficients $c(L)$, `familyValues` and `familyRows` are respectively
$$
X(\gamma)=\sum_L c(L)\prod_v z_{v,L_v}(\gamma_v),\qquad
Y(\delta)=\sum_L c(L)\prod_v
   \sum_a r_v(\delta_v,a)z_{v,L_v}(a).
$$
`transfer_family` proves $\Delta X=Y$ on the entire extended basis. Interchange the finite sum over local Levi families with the finite transfer row. For each fixed family use `AmbientProducts.contract`, so the height restriction on the ordinary indices causes no extra multiplicity. `match_row` compares this result with an independently given expansion at one datum using the local transfer equations for the contributing families. `invert_family` and `family_unique` follow by applying the inverse linear equivalence.

For local weighted linear forms `ProductEvaluation.familyForm` builds a global linear form by extending each product of functionals and summing with coefficients $c(L)$. Its values are canonical on the span of products. `LeviTerm.withFamily` sets the invariant field using this construction, and sets the endoscopic field by first forming `familyPrescription` in extended coordinates from the local endoscopic forms and then applying inverse transfer. The two product theorems compute these fields. Evaluation at a product commutes with the finite inverse row, so the resulting ordinary-indexed endoscopic field has the same expansion shape as the invariant field.

`endoscopic_of_rows` applies to a previously given endoscopic field satisfying the extended equations at the product in question. `endoscopic_of_support` requires these equations only for the support of one inverse row. No assertion is made about that field off the product span. The arguments use tensor realizations of the bases and the indicated local values as inputs. In particular the algebraic construction does not assert analytic splitting outside the domains of VI.4.5, or derive the extended prescription solely from the globally defined endoscopic data.
