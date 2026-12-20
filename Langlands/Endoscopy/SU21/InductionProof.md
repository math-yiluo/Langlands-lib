# Proof of the induction formula for rank-one local constants

The module `Langlands.Endoscopy.SU21.InductionProof` proves
`Langlands.Endoscopy.SU21.inductionStatement : InductionStatement K` for every
$p$-adic field $K$, in the universe of $K$ for both the field and the
representation carriers. `InductionStatement` is stated in
`Langlands.Endoscopy.SU21.Induction`, whose Markdown page gives the source
(Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §1.7 and
§2.6) and the conventions. It has three parts:

1. a reciprocity family $e$ and an epsilon assignment $\epsilon$ satisfying
   `NonabelianSystem.IsSystem` exist;
2. for every such pair, finite intermediate fields $F\subset E$, a character
   $\psi$ of $F$ with $\psi_E=\psi\circ\operatorname{Tr}_{E/F}$, and Haar
   measures $dx,dz$, the ratio
   $l(E/F)=\epsilon_F(1/2,\operatorname{Ind}_E^F1,\psi,dx)/\epsilon_E(1/2,1,\psi_E,dz)$
   (`towerLambda`) is nonzero, and for every character $\chi$ of $E^\times$ and
   every $s\in\mathbf C$
   $$\epsilon_F(s,\operatorname{Ind}_E^F\chi,\psi,dx)\,
     \frac{L_E(1-s,\chi^{-1})}{L_E(s,\chi)}=l(E/F)\,\gamma_E(s,\chi,\psi_E,dz);$$
3. for a further finite intermediate field $A\supset E$ with Haar measure $da$,
   $l(A/F)=l(A/E)\,l(E/F)^{[A:E]}$, where $l(A/E)$ uses $\psi_E$ and $dz$.

Here $\epsilon_F(s,x,\psi,dx)$ is the assignment evaluated on the spectral twist
`CommonClosureSpectral.virtualTwist K F s x`, and $\gamma_E$ is
`TateRecovery.tateGamma`, built from Tate's local factors
`LocalFactor.PadicAbelian.lFactor` and `LocalFactor.PadicAbelian.epsilon`.

The identities are standard consequences of inductivity in degree zero of
Deligne's local constants. With self-dual measures, $l(E/F)$ gives the
convention of §1.7 for Langlands' $\lambda$-factor (see `Induction.md`), and
the tower law is the usual multiplicativity of $\lambda$-factors in towers. The
proof below allows arbitrary Haar measures. It derives the identities from the
four laws of `NonabelianSystem.IsSystem` and from results of the Library on the
common-closure Weil subgroups.

## Auxiliary results

Namespace `Langlands.Endoscopy.SU21.MonomialInduction`:

- `exists_isSystem`: a pair $(e,\epsilon)$ with `IsSystem K e ε` exists.
  `LocalClassField.commonClosureReciprocityExistence`, applied to the canonical
  topological data of $K$, gives a family $e$ with `NormalizedReciprocity K e`.
  `NonabelianSystem.exists_system` then gives $\epsilon$.
- `value_zsmul`: an additive assignment satisfies
  $\epsilon(n\cdot x)=\epsilon(x)^n$ for $n\in\mathbf Z$. This is `map_zsmul`
  for `NonabelianSystem.valueAddHom`.
- `degree_trivialLine` and `degree_centralTrivial`: the trivial line
  `trivialLine K e E` and its twist by $1/2$ have dimension one
  (`degree_characterClass`, `degree_virtualTwist`).
- `relIndex_weilSubgroup`: the index of $W_A$ in $W_E$ is $[A:E]$.
  `NonabelianSystem.DeligneHenniart.weilSubgroup_index` gives
  $[W_K:W_A]=[A:K]$ and $[W_K:W_E]=[E:K]$. `Subgroup.relIndex_mul_index`
  gives $[W_E:W_A][W_K:W_E]=[W_K:W_A]$, and `Module.finrank_mul_finrank` gives
  $[A:K]=[E:K][A:E]$. Cancel the positive factor $[E:K]$.
- `value_induce`: for every class $x$ in the exact virtual group of $W_E$,
  $$\epsilon_F(\operatorname{Ind}_E^Fx,\psi,dx)=\epsilon_E(x,\psi_E,dz)\,
    l(E/F)^{\dim x}.$$
  Put $y$ for the twist of the trivial line by $1/2$ over $E$ and $d=\dim x$.
  Then $x-d\,y$ has degree zero, so the induction law (`InductionRelation`)
  gives $\epsilon_F(\operatorname{Ind}(x-dy))=\epsilon_E(x-dy)
  =\epsilon_E(x)\,\epsilon_E(y)^{-d}$, by additivity and `value_neg`. By
  additivity again, $\epsilon_F(\operatorname{Ind}x)=\epsilon_E(x)\,
  (\epsilon_F(\operatorname{Ind}y)\,\epsilon_E(y)^{-1})^d$. Twisting commutes
  with induction (`CommonClosureSpectralAnalytic.virtualTwist_induce`), so
  $\operatorname{Ind}y$ is the twist by $1/2$ of $\operatorname{Ind}_E^F1$, and
  the bracket is $l(E/F)$.
- `value_twist_characterClass`: for a character $\chi$ of $E^\times$,
  $\epsilon_E(s,\chi,\psi,\mu)$, the assignment at the twist by $s$ of
  `characterClass K e E χ`, equals `PadicAbelian.epsilon (fieldData K E) χ ψ μ s`.
  `CommonClosureSpectral.conditionalDeligneValue_characterClass` identifies the
  left side with the abelian epsilon expression of the field character attached
  to the Weil character `character K E s * weilCharacter K e E χ`.
  By `CommonClosureSpectralAnalytic.fieldCharacterEquiv_isAbsTwist`, which uses
  the normalization of $e$, that field character is $\chi\,|\cdot|_E^s$, that
  is `normalizedAbsPowerCharacter s * χ`. Finally
  `PadicAbelian.abelianEpsilonExpression_normalizedAbsPower_mul` identifies the
  abelian epsilon expression of $\chi\,|\cdot|_E^s$ with Tate's epsilon factor
  of $\chi$ at $s$.

## Proof of `inductionStatement`

The first part is `exists_isSystem`. Fix a system $(e,\epsilon)$ and
$F,E,h,\psi,dx,dz$.

- *Nonvanishing.* `towerLambda` is a quotient of two values of the unit-valued
  assignment, hence nonzero.
- *Induction formula.* Both sides are `ordinaryGamma` expressions with the same
  Euler factors $L_E(s,\chi)$ and $L_E(1-s,\chi^{-1})$; they differ only in the
  epsilon factor. By `virtualTwist_induce`, the twist of
  $\operatorname{Ind}_E^F\chi$ by $s$ is the induction of the twist of $\chi$.
  `value_induce` applies to this class, which has dimension one, and gives
  $\epsilon_E(s,\chi,\psi_E,dz)\,l(E/F)$. `value_twist_characterClass` gives
  $\epsilon_E(s,\chi,\psi_E,dz)=\epsilon(s,\chi,\psi_E,dz)$, Tate's factor. The
  formula follows by commutativity.
- *Tower law.* Fix $A$, $i:E\le A$ and $da$. Induction is transitive
  (`CommonClosure.induce_trans`), so
  $\operatorname{Ind}_A^F1=\operatorname{Ind}_E^F\operatorname{Ind}_A^E1$, and
  twisting by $1/2$ commutes with the outer induction. Apply `value_induce` to
  $x$, the twist of $\operatorname{Ind}_A^E1$ by $1/2$. Its dimension is
  $[W_E:W_A]\cdot1=[A:E]$ (`degree_virtualTwist`, `CommonClosure.degree_induce`
  and `relIndex_weilSubgroup`). Hence the numerator of $l(A/F)$ equals
  $\epsilon_E(x,\psi_E,dz)\,l(E/F)^{[A:E]}$. The trace characters agree:
  $\psi\circ\operatorname{Tr}_{A/F}=\psi_E\circ\operatorname{Tr}_{A/E}$
  (`CommonClosure.traceCharacter_trans`). So the denominators of $l(A/F)$ and
  of $l(A/E)$ are the same value, and
  $l(A/F)=l(A/E)\,l(E/F)^{[A:E]}$.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
