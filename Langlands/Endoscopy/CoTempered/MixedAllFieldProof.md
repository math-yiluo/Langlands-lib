# Field models for the two ordered factors

`MixedAllField.allField` proves [AllFieldStatement](MixedAllField.md). The
first conclusion gives one Weil character for all blocks twisted by a given
catalog character. It is available before assuming alignment. Once alignment
and the remaining field data are given, the second conclusion constructs
`MixedAllCharts.Data` for the specified move, Aubert family and expansion.

The comparison comes from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
[§7.6](https://arxiv.org/abs/2410.13504v3), pp. 132–135. The hatted residual
parameter on p. 132 contains $\rho_1\boxtimes S_{2x}\boxtimes S_2$. In the
proof of Lemma 7.6.2 on p. 135 this summand belongs to the positive factor
while the negative factor is $\phi_{\rm GL}$. The field comparison here is
an auxiliary step for working with these ordered factors in the packet table.
It assumes complete reducibility, the ordered catalog criterion and the
charted change of keys. The charts and matching conditions are inputs.

## Recovering the class and dimension

`class_of_trace` compares Arthur representations on the same Weil subgroup
whose traces agree at every $((w,d),a)$, including both special linear
variables. At $((1,1),1)$ the traces are the matrix dimensions. After
identifying these dimensions, `trace_toLin'_eq` converts the trace identity
into equality of characters. Complete reducibility for the full Arthur
actions allows `equiv_of_character_eq` to give an intertwining equivalence.
Its matrix $Q$ satisfies $Q\rho(z)=\tau(z)Q$ for all $z$. This proves equality
in `ECR.SizedArthur`, the type of pairs of a dimension and an Arthur class
of that dimension. Conversely, `parity_of_class` extracts a change of basis
from such an equality and uses `parityChangeBasis` to transport a given sign.

## Pulling back the twisting character

Let $\eta$ be a catalog character with
$\eta(\overline{z})=\eta(z)^{-1}$. The lemma `twist` produces a continuous
character $\chi$ of the common Weil subgroup with
$\chi(cw)=\chi(w)^{-1}$ for the conjugation $c$ of the place. In each case
`finite_selfDual_character` gives finite image, hence compact closure.

* **Quadratic case.** `Realization` specifies a lift and a Weil catalog $R$.
  Take $\chi=\eta\circ R.\mathrm{pull}.\mathrm{toUnits}$. Equivariance of the
  pullback gives the required law for the chosen lift. Replace the field
  classes of both the original and the twisted block by their realizations
  in $R$. The equality of classes with dimensions is then `R.twist`.
* **Ordinary case.** The lift is absent. Let $f$ be the inclusion of the
  Weil subgroup followed by the inverse of the ground identification
  `H.base`. For the ordinary catalog $O$ take
  $\chi=\eta\circ O.\mathrm{toUnits}\circ f$. The image of `O.toUnits` is
  fixed by catalog conjugation, so $\chi(w)=\chi(w)^{-1}$.

In the ordinary case one must also move the class identity from $O$ to the
field model $M$. At a fixed key, write $w$ in the surjective coordinates of
`M.models`. By `M.agrees` and `ordinary_weil`, applying $f$ to this coordinate
gives the corresponding ordinary coordinate. Thus `M.at_key` and
`O.models.trace` identify the field trace at $w$ with the ordinary trace at
$f(w)$ for every block, with $d,a$ unchanged.

For a block $b$, `O.twist` gives a character $\xi$ with underlying
homomorphism $\eta\circ O.\mathrm{toUnits}$. The lemma `twisted_trace`
uses invariance under conjugation and the trace of a scalar multiple. Applied
to the ordinary class identity, it multiplies the original trace by
$\xi(f(w))$. Applied to the actual field twist, it multiplies the field
trace by $\chi(w)$. The two multipliers agree, so `class_of_trace` gives the
required field class identity.

Using `χ.toMonoidHom` for every block yields `CommonTwist`. For a side with
factor character `eta`, `side_twist` retains the conjugation law and restricts
the block identity to the side's multiset, giving `MixedAllCatalog.TwistAt`.
The two sides may have different factor characters.

## The GL block and the residual occurrences

`class_at_key` compares the coordinate map `e.move` with `M.models.weil`.
Their values in the ground Weil group coincide by the two `agrees` laws.
Surjectivity of `e.move` and `M.at_key` therefore turn a trace identity at
the key into the full trace hypothesis of `class_of_trace`.

* At the ambient key, `c.T.gl` identifies the field class of the marked block
  with that of `c.X.D.factors.gl`. Applying `infinitesimalClasses` to this
  equality transports `d.weights` to `classes_block`.
* At the residual key, `c.blocks.identifies j` gives the class of the Arthur
  representative at each occurrence $j$. By `c.pres.keeps` the same block
  occupies a good position in the ambient parameter. Thus `M.good` gives
  its field representative the ambient sign, as it does for the GL block
  by the assumed good type. `parity_of_class` transfers that sign to all the
  specified representatives.

Take `R.rep` for the Weil family. The chain contains $(C.\rho,C.d)$ at its
lower endpoint, so `MixedKeys.label_of_mem` finds a residual occurrence
labelled $C.\rho$. At that occurrence `R.realizes` gives the required
singleton constituent. The mixed shape is the supplied `d.mixed` for this
same family.

## Applying the ordered catalog criterion

The proof keeps the row context, lift, class correspondence and duality law.
It also keeps the charts for the whole hatted list at zero and the shortened
list at the inverse image of the flip, the matching hypotheses at those two
labels and the degree-zero comparison.

At any other label, `Ordered` supplies transfer towards GL and charts for an
enumeration of the source block multiset with multiplicities. Together with
`side_twist` these form `MixedAllCatalog.Input`. For a positive side of
nonzero degree, the first implication of `AllCatalogStatement` uses
`(align.pos s).group`. For a negative side of nonzero degree whose target is
outside the co-tempered range, the second uses `(align.neg s).group`. Each
yields `MixedAllCharts.Side` for its own pair of keys, completing the data.
