# The ordinary source with the retained GL block

In the two Jacquet reductions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, the ambient rank drops while the distinguished GL data stay
fixed. The construction here reconciles the parameter representatives
obtained from the smaller standard module with those of the original GL block.

`JacquetSource.Tail` records Weil coordinates and the ordinary parameter
of a tempered key over the common place. `JacquetSource.Reading` adds the
Weil and segment representatives, the segment formula along the chosen
multisegment and the realization of the ordinary inducing parameter by the
tempered part and the paired segments. Indexing these data by place and
degree lets `readSource` transport them along the two equalities, even
when other entries of the factor records differ.

For `JacquetSource.tempered`, consider two inducing data at the same GL
index of one presentation. Assume their places agree. The tensor formula
at the identity of the Arthur factor gives

$$
\operatorname{tr}(\mathrm{GL}((w,d),1))=b\operatorname{tr}(\delta(w,d)).
$$

The Arthur length $b$ agrees by the catalog index and is positive. Lift
a Weil element of the tempered key to the ambient key over the same ground
element. Reading the same catalog trace with both sets of coordinates and
cancelling $b$ yields the required equality for the generator in the odd
good case. Its dimension is the common first dimension in the catalog.
The empty generator in the other odd case is preserved directly.

`JacquetSource.restore` reuses the original GL factors and replaces the two
residual parameters. It requires the same first length, the same Weil
representatives, agreement of the marked Weil class, a rank change and the
catalog match. It uses the transported reading for the ordinary parameter
and the previous argument for every permitted central induction.

At a [restored smaller presentation](JacquetRetained.md),
`JacquetRetained.Smaller.inRange` first checks the ambient range using
only the residual swap and the retained block. The auxiliary ordinary
parameter in this check is the Artin restriction of the transported
Arthur parameter. `Smaller.source` then uses the standard row and
`StarSourceFieldStatement` to produce the ordinary parameter of the
actual standard module. Assume packet coordinates, the row's existence
inputs and equality of its marked cuspidal label with the original label.
The output retains the multisegment, tempered key and occurrence, gives
the same existence inputs at the original GL lengths, and satisfies
[`JacquetRank.FieldSource`](JacquetMembership.md). The equality of
cuspidal labels is an input independent of the equalities of Weil classes.
