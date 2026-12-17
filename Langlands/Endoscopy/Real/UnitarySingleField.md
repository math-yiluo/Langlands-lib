# One CM extension for independently normalized auxiliary places

`Langlands.Endoscopy.Real.Unitary.SingleFieldPrescriptionStatement` asks for a
globalization of **parameter data**. This file states the existence problem
and proves some consequences of a solution. It also proves the arithmetic
obstruction directly by reciprocity.

AGIKMS, Appendix E.3, pp. 197–199, uses a common auxiliary parameter in
(♭) to eliminate an unknown scalar by comparing two powers. If one has
already evaluated every auxiliary scalar independently, a single product
identity suffices. This changes the problem of prescribing infinity types.
One can choose the auxiliary weights separately at each real place, subject
to global compatibility. In particular one can work with a CM extension
unramified at every finite place.

## The prescription

Use the two positive ranks $n_b$ and embedding signs $\kappa_b$ of `Datum`
in `UnitaryPrescription`. The two signatures
$\eta_b=(-1)^{n_b-1}\kappa_b$ are opposite. Fix an arbitrary distinguished
profile $P$ and natural numbers $r,t$. The statement asks for the following
data together, with `SphericalPrescription P r t A X Q`.

* `Base` gives a totally real number field $K$, a totally imaginary quadratic
  extension $E/K$ with involution $\sigma$, and a real place $u_0$ of $K$.
  Require $d=[K:\mathbb Q]\ge\max(2,r)$ and $S=\varnothing$. The auxiliary
  index is the set of all other infinite places of $K$, of size $d-1$ by
  `Base.auxCard`. The definition leaves $d$ free. `CharacterLaws` requires
  the local norm kernels, the equivalence between unramifiedness and every
  local base unit being a norm from the local tensor algebra, and the
  restricted product formula for the quadratic character.
* `Base.profileAt P Q` uses $P$ at $u_0$ and $Q_a$ at each auxiliary place
  $a$. In any profile, write $m_{bi}$ for the doubled standard weights and
  $e_b$ for the doubled embedding weight. Thus the corresponding characters
  of $\mathbb C^\times$ are powers of $z/|z|$. The $m_{bi}$ within block
  $b$ are distinct of parity $n_b-1$, and $(-1)^{e_b}=\kappa_b$.
  The embedded weights are $w_{bi}=m_{bi}+e_b$. At each auxiliary place
  `Profile.Gap t` requires
  \[
    |m_{bi}-m_{bj}|>2t\quad(i\ne j),\qquad
    |w_{bi}-w_{cj}|>2t\quad((b,i)\ne(c,j)).
  \]
  The second inequality includes pairs from different blocks after both
  twists. This gives an arbitrarily large prescribed gap in the ordinary
  half-integral weights. At $u_0$ only the profile conditions are imposed.
* `Base.Characters` supplies the two embedding characters $\chi_b$ and
  the embedded lines $\mu_{bi}$ as unitary conjugate self-dual Hecke
  characters of $E$. The signs of their restrictions to the base are
  $\kappa_b$ and $\eta_b$ respectively, with positive sign denoting the
  trivial character and negative sign denoting the quadratic character.
  `Fits` prescribes $e_b$ and $w_{bi}$, allowing a permutation within
  each block at each real place. For **each** character with doubled
  weights $k_v$, `Hecke.Matches` requires
  \[
  \prod_{v\mid\infty}\left(y_v/|y_v|\right)^{k_v}
       \prod_{w\in B}\chi_w(y)=1
  \]
  for $y\in E^\times$ and every finite set $B$ containing the retained
  primes and all primes where $y$ is a nonunit. Here $y_v$ uses the chosen
  complex coordinate above $v$. Thus even spherical finite characters
  must compensate for the specified weights on principal idèles.
* `Base.Artin` and `Base.Characters.Realized` require rank-one Artin
  localization with the character evaluation formula, the global generic,
  elliptic, self-dual formal sums of the specified degrees in `Parameter.GlobalGL`,
  and the local parity and compatibility conditions of `UnitaryPrescription`.
  They apply to the sum and both embedded parts. The local data include
  complex conjugation with lift square $-1$ at infinity, the nonsplit
  finite case with lift square in the nonnorm class, and both projections
  with duality in the split case. A simple endoscopic datum can have many
  lines in its parameter. No simplicity of such a sum is assumed.

`SphericalPrescription.unramified` and `.upstairs` use the empty exceptional
set and its full inverse image $T$ to show that the extension is unramified
at all finite primes and $T$ is empty. Then `.spherical` gives triviality
on local units at **every** finite prime of $E$ for every $\chi_b,\mu_{bi}$.
For $y\in E^\times$ such that $y/\sigma y$ is a unit at all finite primes,
`.central` specializes `Centre` to
\[
  \prod_{v\mid\infty}\prod_i (y_v/|y_v|)^{m_{bi,v}}=1
  \qquad\text{for each } b.
\]
This evaluates the untwisted determinant on a lift of the integral rational
norm-one element. The distinguished place is included. The retained finite
product in `Centre` is empty here.

## Arithmetic and separation proved in Lean

`principalProduct` takes a quadratic extension of number fields and a
principal idèle defined by $x\in K^\times$. Outside a finite set $S$ assume
that every prime above the given prime is unramified and that $x$ is a local
unit. The chosen finite Artin symbols are then trivial there. Restrict the
finite product in `chosenLocalArtin_product_principalIdele` to $S$. On the
product of the single-place idèles the global Artin map now gives one,
so its inverse in the arithmetic normalization also gives one. Applying
the quadratic sign yields the product formula on this diagonal.

For the CM extension, `minusOneReciprocity` substitutes $x=-1$, a unit
everywhere finite. `archProduct` counts the actual real places and gives
\[
 (-1)^d \prod_{v\in S}\omega_v(-1)=1.
\]
`evenDegreeOfUnramified` takes $S=\varnothing$, and
`SphericalPrescription.even` applies this result to a solution.
These arithmetic implications do not require `CharacterLaws` as an
extra hypothesis. They establish neither its full local norm criteria
nor its product formula for arbitrary idèles.

`Datum.Profile.injective_weight` recovers a block from the sign
$(-1)^{w_{bi}}=\eta_b$ and cancels the common shift within that block.
`Base.Characters.Realized.realNodup` proves that the embedded standard
sum has distinct localized constituents at every real place. Conjugacy
of two rank-one realizations gives equal determinants, hence equal
angular characters by the localization formula. Distinct integer powers
cannot agree on the circle, since the nonzero difference power would
attain $-1$. Injectivity of the weights and the placewise permutations
then recover the original line index.

`SphericalPrescription.auxiliaryGap` exhibits the weights in the labelling
of the global characters at each auxiliary place. Dividing $\mu_{bi}$ by
$\chi_b$ subtracts the embedding exponent, so the quotient has precisely
the corresponding standard angular character. The block permutations and
their disjoint union are injective, which transports the two strict gap
bounds to these labels.

## Use in the product comparison

`SphericalPrescription.compare` takes a `LocalFormFamily` indexed by
these auxiliary places and by $S$. It assumes a product identity on
independently chosen tests after removal of the spherical finite factors,
proportionality $T_{u_0}=cS_{u_0}$, each equality $T_a=S_a$, and nonzero
stable test values available at each real place. There is no retained
finite index. `localFormProduct` gives $c\,1^{d-1}=1$, hence $c=1$ and
agreement of all the real forms. The forms are abstract linear maps.
Identifying them with the distributions of the prescribed parameters
requires the pinned Whittaker normalization, the twist `Base.twist`
from `Langlands.Endoscopy.glTwist`, compatible Artin conventions and
measures, and transfer on the chosen test spaces.

The product identity, cancellation of spherical factors and independent
auxiliary normalizations are external inputs to this application. Spherical
character data alone give no local spectral identity. The arithmetic and
linear algebra here use no real tempered comparison at the ambient degree,
Arthur Lemma 6.6.3, Mok Proposition 7.7.1, or induction. Applications must
establish those inputs and the globalization independently of the desired
comparison and its scalar, including any dependence through classification,
stabilization or multiplicity formulas. A lower-degree induction would need
an explicit strict decrease.

## Source and scope

* AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
  Appendix E.3, especially Lemma E.3.1 on p. 197 and (♭) on p. 198, motivates the
  product argument. The one-field variant here is a derived formulation
  for separately normalized auxiliary forms.
* Mok, [arXiv:1206.0882v5](https://arxiv.org/abs/1206.0882v5),
  §§2.1–2.3, especially Lemma 2.2.1, gives the signature conventions.
  Lemma 7.2.1 allows a lower bound on the number of real places with
  finite unramifiedness for real distinguished place. Lemma 7.2.2 concerns
  extending a character at that place. Lemma 7.2.3, (7.2.2) and Remark
  7.2.8 explain the central restriction. Proposition 7.3.1(ii) concerns
  sphericity and distinct one-dimensional constituents in its setting.
  The joint choice of all rank-one characters with the specified
  restrictions, central products, local realizations and arbitrary
  quantitative gaps is an extra existence problem. This file does not
  deduce it from these results.
