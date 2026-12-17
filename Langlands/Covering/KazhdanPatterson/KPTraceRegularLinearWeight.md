# Ordinary trace weight with an extra regular place

`KPTraceCoverData.regularLinearWeight` proves `RegularLinearWeightStatement`.
It is a specialization of `kpTraceLinearOperator.distribution` to a family
of finite tests with a distinguished place, as needed when inserting a test
on the regular set. The formula itself does not impose a support condition
at that place.

Fix a finite set $V$, local data $d_v$ defining the test coordinates and
measures, positive finite scales, central Haar measures and a reference
central test giving the central measure and cutoff. Take a Haar measure
on the split factor and a nonzero normalization there. For an ordinary
cuspidal class $S$ with the specified central character and integral fixed
vectors outside $V$, assume the tensor factor, tameness and linear
regularity conditions in the statement. At each $v\in V$ the tensor uses
`selectedLinear` applied to $x_v$. At infinity its product is the smooth
compact kernel $g$. Enumerate $V$ by an equivalence from `Option J`, writing
$k$ for the image of `none` and $v_i$ for that of `some i`. Assume realized
twists $s_i$ at $v_i$ for all $i\in J$.

For the ordinary operator $P$ of this centrally averaged tensor,
`linearClassWeight P (kpLinearClass S)` is

$$
 R\,\mathrm{modelWeight}_{S,k}(x_k)
   \prod_{i\in J}\mathrm{twistedLinear}_{v_i}(s_i,x_{v_i})
   \operatorname{tr}(\mathrm{kpLinearInfiniteOperator}(S,g)).
$$

Here `modelWeight` is the local transfer factor times the character
distribution of `kpLinearModel` for $S$ with the measure from $d_k$.
The representation in $d_k$ need not realize the local class of $S$.
The constant $R$ is `kpTraceLinearDistributionScale` for the reference
central test divided by the product of the local transfer factors at $V$.
It is nonzero and independent of $S$, the tests $x_v$, $g$ and the enumeration.

The proof first identifies the character of the chosen local model with
that of a realized twist by equivalence of components of the same class.
Reindexing the product then leaves the model character at $k$ untouched.
For the global calculation, the tensor supplies a continuous compactly
supported test with the prescribed central character and the reference
cutoff. Apply the ordinary distribution formula with the chosen models
at every selected place. The scale agrees with that for the reference
test by `kpTraceLinearDistributionScale_congr`. Factoring the transfer
constants out of the product gives the stated normalization.
