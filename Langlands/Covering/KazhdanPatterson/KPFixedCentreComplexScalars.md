# The full centre at a complex place

Write $F=K_v$ for a complex completion, $A=\mu_n(K)$, and $E$ for the
local extension in `KPTraceCoverData`. The isomorphism `splitEquiv` of
`KPArchComplexCoordinates` identifies $E$ with $A\times\mathrm{GL}_r(F)$.
The map `centrePower` from $A\times F^\times$ to the centre of $E$ has
split coordinates $(b,a^n I)$ on input $(b,a)$. `centrePower_eq` expresses
it as the product of the included coefficient and the $n$th power of the
local section at $aI$. The first coordinate of that power is trivial since
$A$ has exponent dividing $n$.

The projection of any central element is scalar. Surjectivity follows by taking
an $n$th root in the complex model of the completion. For continuity with $A$
discrete, the proof uses `continuous_lift_of_isLocalHomeomorph` for the split
section as in `locallyConstant_phase`. In positive rank the composite with
linear projection is proper. Indeed the first factor of the domain is finite,
the power on the second factor is proper by `proper_units_pow` and the scalar
embedding is closed. Hausdorffness of the centre then implies properness of
`centrePower`.

`exists_centreMeasure` pushes forward probability Haar on $A$ times prescribed
Haar on $F^\times$. The resulting Haar measure on the centre integrates any
continuous function whose pullback is a continuous function of the scalar
alone by integrating that function against the prescribed measure. This follows
by the change of variables for pushforwards and the second marginal of the
product measure. The normalization absorbs the size of the coefficient group.
