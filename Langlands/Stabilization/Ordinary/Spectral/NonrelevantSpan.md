# Nonrelevant factors in the semi-global splitting formula

This is a conditional vanishing criterion toward Arthur, *A stable trace formula I*, §6, Proposition 6.4 and (6.6), p. 89. The local descent calculation is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.4.4(ii), pp. 1193–1195. The semi-global formulas are X.4.6, pp. 1197–1198 and X.4.7 (1)–(2), pp. 1198–1199. The first case in the proof of the lemma on p. 1199 uses an inducing Levi at a place that need not come from a global Levi. The comparison and passage to zero are in X.4.8, p. 1200.

## Local cancellation inside a tensor

At one place, `NonrelevantInduction` supplies elliptic blocks with auxiliary twists and compatible descent and expands the upper values on their support. In [`LocalCharacter.cancel`](../../Local/WeightedCharacters/PlaceVanishingProof.md) the sum is zero for empty support. Otherwise one supported index extends the data to all translates. The induced sum in `nonrelevantDescent` vanishes and reindexing over its support identifies it with the local endoscopic sum. In particular the centre weights are included before taking the local zero.

Fix a compound branch, regular parameter $z$, height variable $h$ and tuple $\ell$ of local Levi subgroups. `nonrelevantSpan` is the complex span of tensors of local orbital classes for which at least one place has this descent at the local height. The evaluation functional sends a pure tensor to the product of the local invariant evaluations. `span_le_kernel` uses the local comparison at $z$ to substitute the endoscopic evaluation at the specified place. Its vanishing puts the tensor, and hence the span, in the kernel.

## Passing to the limit

`LocallyNull` requires that eventually near zero on the regular set, for each $\ell$ of nonzero splitting determinant, the orbital constant term of the specified test belongs to this span almost everywhere on the height fibre. The place and decomposition can depend on the tensor, tuple, parameter and height. No measurable choice of decompositions is required.

`regular_zero` uses `semiGlobal` on the actual invariant recursion. For a nonzero determinant the integrand vanishes almost everywhere, with the fibre measure, height maps and orbital normalization of the given comparison. All other tuples have coefficient zero. `row_zero` takes the invariant limit along the nontrivial regular filter. `transferred_zero_of_span` identifies the completed sum of stable terms with this row at the ambient group.

At the inducing Levi, `delta_zero_of_span` assumes the span condition on all level tests and a separating kernel algebra for the ordinary measures. `interpolateLevi` supplies a test isolating each class on the finite support. Uniqueness of its inducing limit makes the corresponding coefficient zero. This step requires no product formula for the full inducing trace.

The argument consumes the branch's local comparisons, ordinary descent and proper stable limits. The implication from specific nonrelevant inducing data to the span hypothesis and the separate cancellation for globally nonrelevant auxiliary data are not proved here. No unpublished transfer assertion is used.
