# Proof of the quadratic induction constant

The module `Langlands.Endoscopy.SU21.QuadraticConstantProof` proves
`Langlands.Endoscopy.SU21.quadraticConstant : QuadraticConstantStatement K`
for every $p$-adic field `K : PadicField.{u} p`.
`QuadraticConstantStatement` is stated in
`Langlands.Endoscopy.SU21.QuadraticConstant`; see `QuadraticConstant.md`.
It is the quadratic case of the induction constant of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed p. 62,
source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Fix a reciprocity family $e$ and an epsilon assignment $\varepsilon$ with
`NonabelianSystem.IsSystem K e ε`, finite intermediate fields $F\subseteq E$
of the common closure with $[E:F]=2$, and the quadratic character $\eta$ of
$F^\times$ with kernel $N_{E/F}E^\times$ (`IsNormSign`). The theorem has two
parts, both proved for every such system:

1. *The induced class.* In the continuous exact virtual group of $W_F$,
   $$\operatorname{Ind}_{W_E}^{W_F}\mathbf 1=\mathbf 1+[\eta\circ\mathrm{rec}_F].$$
2. *The central epsilon ratio.* For self-dual pairs $(\psi,dx)$ on $F$ and
   $(\psi\circ\operatorname{Tr}_{E/F},dz)$ on $E$,
   $$\frac{\varepsilon_F(1/2,\operatorname{Ind}_{W_E}^{W_F}\mathbf 1,\psi,dx)}
   {\varepsilon_E(1/2,\mathbf 1,\psi_E,dz)}=\epsilon_F(1/2,\eta,\psi,dx),$$
   the right side being Tate's local constant (`quadraticLambda`).

The first part is the decomposition of the permutation representation of
$W_F$ on $W_F/W_E$, a group of order two, into its trivial and sign
characters, together with the identification of that sign with $\eta$ by
local class field theory. The Lean proof derives both parts from the
properties bundled in `IsSystem` and from the Library results named below.

## Induction from a subgroup of index two

Namespace `Langlands.Endoscopy.SU21.QuadraticInduction`, section `IndexTwo`.
Let $S$ be a subgroup of index two of a group $G$, let $R$ be a
representation of $S$ on which $S$ acts trivially, with a linear isomorphism
$e_R\colon R\cong\mathbf C$, and let $\chi\colon G\to\mathbf C^\times$ be the
sign of $G/S$: $\chi=1$ on $S$ and $\chi=-1$ off $S$. The induced space
`induce S R` consists of the functions $f\colon G\to R$ with
$f(sx)=s\cdot f(x)=f(x)$ for $s\in S$.

- `coind_eq_of_mul_inv_mem`: such an $f$ satisfies $f(x)=f(y)$ whenever
  $xy^{-1}\in S$.
- `constLinear`, `constMap`: the constant functions
  $c\mapsto(x\mapsto e_R^{-1}(c))$, an intertwining map from the trivial
  character line.
- `diffLinear`, `diffMap`: for a fixed $t\notin S$, the map
  $f\mapsto e_R(f(1))-e_R(f(t))$ onto the line of $\chi$. It intertwines:
  for $x\in S$, both $f(x)=f(1)$ and $f(tx)=f(t)$ (as $txt^{-1}\in S$, $S$
  being normal); for $x\notin S$, $f(x)=f(t)$ and $f(tx)=f(1)$, so the
  value changes sign, which is $\chi(x)=-1$.
- `ofRepresentation_induce_eq`: the sequence
  $$0\to\mathbf 1\to\operatorname{Ind}_S^G R\to\chi\to0$$
  of these two maps is short exact. The first map is injective (evaluate at
  $1$). The second is surjective: the function equal to $e_R^{-1}(c)$ on $S$
  and to $0$ off $S$ maps to $c$. The kernel of the second is the image of
  the first, because a function with $f(t)=f(1)$ is constant on both cosets.
  So `ExactGrothendieckGroup.ofRepresentation_shortExact` gives
  $[\operatorname{Ind}_S^G R]=[\mathbf 1]+[\chi]$ in the continuous exact
  virtual group, for a topological group $G$ and continuous $\chi$, provided
  the induced representation is continuous.

## The common closure

Section `CommonClosure`, over `K : PadicField.{u} p`.

- `induce_trivialLine_eq`: if the nested Weil subgroup $W_E$ has index two in
  $W_F$ and $\chi$ is a continuous sign of $W_F/W_E$, then
  `induce K F E h (trivialLine K e E)` is the sum of the classes of the
  trivial character and of $\chi$. The trivial line is by definition the
  class of `continuousCharacterLine (weilCharacter K e E 1)`, on which $W_E$
  acts trivially. `CommonClosure.induce_ofRepresentation` turns the
  induction of virtual classes into actual induction of this line, and
  `ofRepresentation_induce_eq` applies with $e_R$ given by
  `ULift.moduleEquiv`.
- `weilCharacter_sign`: if $W_E$ has index two in $W_F$ and $\eta$ satisfies
  `IsNormSign`, then the pulled-back character `weilCharacter K e F η` is
  the sign of $W_F/W_E$, assuming only that $e$ is normalized
  (`NormalizedReciprocity`, the first component of `IsSystem`).
  - *Trivial on $W_E$.* The norm compatibility of a normalized reciprocity
    family says that, for $w\in W_E$, the reciprocity image in $F^\times$ of
    $w$ regarded in $W_F$ is the norm of its reciprocity image in
    $E^\times$. So it lies in $N_{E/F}E^\times$, the kernel of $\eta$.
  - *$-1$ off $W_E$.* Since $\eta\ne1$, pick $a$ with $\eta(a)\ne1$. The
    reciprocity map of the family is an isomorphism from the abelianized
    Weil group, so composing it with the quotient map
    (`QuotientGroup.mk_surjective`) gives $y\in W_F$ with
    $\mathrm{rec}_F(y)=a$. Then $y\notin W_E$ by the previous point. For any
    $g\notin W_E$, $gy^{-1}\in W_E$ since the index is two, hence the
    character takes the same value $\eta(a)$ at $g$ and at $y$. As
    $\eta(a)^2=1$ and $\eta(a)\ne1$, `eq_neg_one_of_sq_eq_one` gives
    $\eta(a)=-1$.
- `towerLambda_eq`: given the decomposition of the first part,
  `towerLambda` equals `quadraticLambda`. Unfolding `towerLambda`, the
  additivity of the assignment (`hε.2.1`, the `AdditiveRelation` component)
  splits the numerator into $\varepsilon_F$ of the twisted trivial class
  times $\varepsilon_F$ of the twisted class of $\eta$.
  `MonomialInduction.value_twist_characterClass` identifies each of the
  three rank-one values (two on $F$, one on $E$) with Tate's epsilon factor
  `PadicAbelian.epsilon` at $s=1/2$, and
  `NormInduction.epsilon_one_half_trivial` gives the value $1$ for the
  trivial character with a self-dual measure, on $F$ and on $E$. What
  remains is $\epsilon_F(1/2,\eta,\psi,dx)$, which is `quadraticLambda` by
  definition.

## Proof of `quadraticConstant`

Introduce the system, the fields, the inclusion algebra
`(IntermediateField.inclusion h).toAlgebra`, the topology of $F$, the
quadratic-extension instance and $\eta$. The index of $W_E$ in $W_F$ is
$[E:F]$ (`MonomialInduction.relIndex_weilSubgroup`), which is $2$
(`Algebra.IsQuadraticExtension.finrank_eq_two`). By `weilCharacter_sign`
the character `weilCharacter K e F η` is the sign of $W_F/W_E$, so
`induce_trivialLine_eq` gives the first part; the right side is
`trivialLine K e F + characterClass K e F η` by definition. The second part
is `towerLambda_eq` applied to the first.

The ratio is computed for every system satisfying `IsSystem`; no uniqueness
of the system and no unramified hypothesis is used.
