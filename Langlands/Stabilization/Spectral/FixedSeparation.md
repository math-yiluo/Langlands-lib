# Fixed-label separation using the inducing Levi traces

`FixedSeparationStatement` gives a sufficient condition for the height-zero
formula at fixed infinitesimal character and away data in the normalized
realization of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, pp. 1204–1206. It combines decay of the selected main
compression, inversion for the proper terms and the Weyl group count.

For any `ProperFamily` the proper induction inputs and finite enumerations of
Levis and regular classes can be supplied. Assume `CanonicalDiscreteTraceClass`
for each inducing Levi. There is no trace-class hypothesis on the ambient
discrete spectrum.

The conclusion `SeparatesAtEveryLabel` includes existence of a height slice.
For any such slice, adelic levels, finite set of places, label and family of
restricted tensors, the normalized coefficient at zero is the selected
canonical compression trace plus `orbitSum`. The label is adjusted by the
normalizing character and is unchanged when this character is trivial. The
constructed transfers and returns satisfy the realization and standardness
conditions. The frequency traces are integrable, each proper compression on
the zero fibre is trace class, and the integral of the independent proper sum
for every such realization equals the orbit-weighted sum of these traces.
The statement treats each label separately, without a sum over a radius.
