# Contracting tests on an ordered factor

This is an ordinary induction calculation for the packet distributions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.6 and 1.10. A factor carries the parameter **after** twisting. Its test and packet are read at the corresponding key in the fixed table.

## Padded classes at an assigned packet

Fix a proper induction $p$ with residual key $y$ and ambient key $x$. Let $C$ be an `OriginChart` and $d$ a decomposition into irreducible summands with character restriction along the retained places. Assume `d.Assigned`, which identifies the resulting packet with the table packet at $x$ up to reindexing. Write $C_*f$ for `C.fullResidual f`, the ordinary constant term evaluated against the character of the inducing GL product.

Under the ordinary induction trace formula `assigned_pad` gives

$$
  \Theta_{x,\operatorname{pad}(s)}(f) = \Theta_{y,s}(C_*f)
$$

for every residual representative $s$ and every ambient test $f$. The Arthur elements agree under padding in the component quotient. Reindex by the decomposition, then group the terms by residual occurrence. The restriction property pulls the common character value out of each inner sum. `Summands.trace_scalar` at the identity identifies the inner sum of characters with the trace on the induction, which `trace_full` evaluates. The two group kinds agree and give the same normalizing index. The proof allows repeated labels, and makes no self-duality assumption on the individual GL blocks.

## A test on one side

`FactorStep` records such an induction, chart and assigned decomposition between two specified keys. The parameters of a chosen side and its key agree by an equality. `Side.value_atKey` transports the packet and test along it. For unchanged keys `Side.carry` simply transports the test. For a `FactorStep`, `Side.contract` slices the connected test by the inducing character in the chart. Its support stays on the identity component. `carry_value` and `contract_value` preserve the connected packet value, the latter by `assigned_pad` at zero. They require no comparison by principal transfer on the two factors. The existence of the factor step and compatibility of transfer with the resulting tests are separate questions.
