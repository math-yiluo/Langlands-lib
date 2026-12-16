# Elliptic coordinates determine a simultaneous family

`Langlands.Endoscopy.SimultaneousTransfer.projectionInjective` proves
[`ProjectionInjectiveStatement`](../SimultaneousTransfer.md#the-two-image-assertions)
directly from coverage and the relevant constant term equation in
`Diagram.simultaneous`.

Let $x$ and $y$ be simultaneous families with equal projections. Evaluating
this equality at any elliptic index $e$ gives
$x_{\mathrm{top}(e)}=y_{\mathrm{top}(e)}$ by the definition of `projection`.
By `Covered`, each extended index is either of this form or equal to
$\mathrm{pair}(e,r)$ for some relevant occurrence $r$ at $e$. In the latter
case, write $R_{e,r}$ for `D.restrict e r`. Compatibility for the two
families gives

$$
x_{\mathrm{pair}(e,r)} = R_{e,r}(x_{\mathrm{top}(e)})
= R_{e,r}(y_{\mathrm{top}(e)}) = y_{\mathrm{pair}(e,r)}.
$$

One occurrence suffices even if several elliptic data share the same pair.
Function extensionality identifies the underlying families, and `Subtype.ext`
then gives $x=y$ in the simultaneous subspace. The argument assumes coverage
and requires no transfer map.
