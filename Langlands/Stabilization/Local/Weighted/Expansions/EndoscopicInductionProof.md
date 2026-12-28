# Proof of induction for the endoscopic germ coefficients

`endoscopicInduction` proves `EndoscopicInductionStatement`, the tensor
form of the lemma and of the variant of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.3.12, printed p. 300. The
printed proof is a single sentence: the argument is similar to that of
II.1.14(i). The Lean proof carries out that argument, the regrouping of
II.1.14, formulas (3)–(6) on printed pp. 234–238, for the coefficients
$\rho^{\tilde G,\mathcal E}_J(M',\delta)$ of II.3.8, printed pp. 293–294.

## Source and normalization

- The coefficient $\rho^{\tilde G,\mathcal E}_J(M',\delta)$ (II.3.8,
  p. 294) is the sum over the parameters $\tilde s$ of
  $i_{\tilde M'}(\tilde G,\tilde G'(\tilde s))$ times the transfer of the
  stable coefficient $\sigma^{G'(\tilde s)}_{J'}(\delta)$ over the single
  class $J'\mapsto J$, if there is one. In Lean it is `rhoEndoscopicJ`,
  and the weight $i_{\tilde M'}(\tilde G,\tilde G'(\tilde s))$ is
  `matrixEndoscopicFactor`: the ratio of the index for the Levi to the
  index for the ambient datum when the ambient datum is elliptic, and $0$
  otherwise (`endoscopicFactor`, after II.1.12).
- The coefficient in the sum over Levi spaces is $d^{\tilde G}_{\tilde
  R}(\tilde M,\tilde L)$, `descentD D.aG D.aR D.aM l`, computed with the
  Euclidean measures on the split components. Page 300 prints
  $d^{\tilde G}_{\tilde M}(\tilde M,\tilde L)$. The proof that page 300
  refers to, II.1.14(i), obtains $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$
  (p. 234 and formula (5) on p. 237). The Markdown of
  `EndoscopicInduction` explains this reading.
- The class spaces are the spaces of germs of signed logarithmic class
  sums with integral numerators for a common denominator $N>0$. For
  $N=1$ these are the classes of ordinary roots of the lemma. Other $N$
  allow the rescaled roots of a system of functions $B$, as in the
  variant.
- The input is stable, as in II.3.8 and II.1.14(i). Page 300 writes the
  input without the stable superscript.
- The quasi-split inner identity case is the convention of II.3.8, p. 294:
  the summand of $\tilde s=1$ is replaced by $\sigma^{\tilde G}_J(\delta)$,
  so that $\rho^{\tilde G,\mathcal E}_J(M,\delta)=\rho^{\tilde G}_J(\delta)$.
  The second conjunct of the statement treats this case.

## The transferred terms

`transferredInduction` proves the first conjunct,
`TransferredInductionStatement`, through `EndoscopicDiagram.regroup`. Its
hypothesis gives, for every elliptic upper parameter $i$, the stable
induction identity in primed coordinates: the stable tensors of
`EndoscopicRow.source` over the classes above $J$, evaluated at the induced
stable input `C.stable δ`, are the sum over the Levi spaces $l$ of the
descent coefficients $e(i,l)$ (`DescentDiagram.e`) times the projected
lower stable tensors (`EndoscopicDiagram.projected`). The proof has three
steps.

1. *Writing the coefficient as a sum of transfers.*
   `EndoscopicRow.sum_source` identifies the image of `rhoEndoscopicJ` in
   the full germ space with
   $\sum_i i_{\tilde M'}(\tilde G,\tilde G'_i)\cdot
   \mathrm{push}_i(\mathrm{source}_i)$. Here `push` pulls back the germ
   factor along the split isogeny `Q.e` and applies transfer on the
   induction quotients. On a pure tensor, `push_pull` shows that including
   the class space after the pullback `EndoscopicRow.pull` equals `push`
   after including the primed class space. The general case follows by
   linearity in the tensor product and in the sum over classes.

2. *Transfer commutes with induction.* The square of constant terms
   `C.square` commutes modulo the sum of the tests vanishing near the
   primed semisimple fibre and the stable kernel, and every stable
   geometric input annihilates this sum (`Submodule.dualAnnihilator_sup_eq`).
   Transposing the square gives `transfer_induce`: transfer of the
   induced stable input `C.stable δ` is induction (`induceAt`) of the
   transfer of `δ`. In `push_primed`, a pure tensor of the primed lower
   quotient is lifted to a stable representative. On the quotient factor
   `transfer_induce` then gives the equality, after passing to the upper
   quotient. On the germ factor, the isogeny `Q.e` cancels its inverse in
   the conjugated restriction `Q.e.symm ∘ R l ∘ P₀.e` used by
   `EndoscopicDiagram.primed`. Hence `push` after the primed induction map
   equals the unprimed transport (`EndoscopicDiagram.transport`) after
   `push`.

3. *Regrouping.* Applying `push` to the assumed identity and using
   `push_primed` termwise gives, for each $i$, the expression
   `DescentDiagram.terms` of II.1.14(3) with the lower values
   `lowerValue`. A nonelliptic projection, recorded by `none`, contributes
   zero (`push_projected`). The diagram fields `indices` and `top` turn the
   upper weights `matrixEndoscopicFactor` into the weights of the diagram.
   `DescentDiagram.sum_terms` (MW II.1.14(3)–(6)) then regroups the sum
   over upper parameters by Levi spaces and projected parameters,
   replacing the individual weights by $d^{\tilde G}_{\tilde R}(\tilde
   M,\tilde L)$ times the lower weights. Finally `lower_sum` interchanges
   the lower sums over parameters and classes and applies `sum_source` to
   the lower rows. This recovers the lower endoscopic coefficients
   $\rho^{\tilde L,\mathcal E}_{J'}(R',\delta)$, transported by
   restriction of germs and induction of quotients. The fields `spaces`
   of the diagram identify the split spaces with those of the
   `LeviRootRestriction`.

The hypotheses $N>0$ and `D.Restricts N R` of the first conjunct are not
used in this calculation.

## The identity convention

For the second conjunct, `rhoIdentityJ_eq` (in `EndoscopicLawsProof`)
rewrites the identity-case coefficient of every row as its ordinary
coefficient on the underlying geometric distribution: `StableRow.rho` is
`StableRow.ordinary` after `forgetStable`. The hypothesis on the two
inputs replaces the upper geometric distribution by the induced lower
one. The conclusion is then the ordinary induction formula of
`RowInductionStatement` (MW II.3.10, pp. 296–299), applied through its
proof `rowInduction` to the distribution underlying the lower stable
input and the given restriction maps `R`.
