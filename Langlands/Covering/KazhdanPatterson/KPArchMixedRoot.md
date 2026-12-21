# Joint smooth representatives of radial double cosets

`KPArchRadial.mixedRoot n` acts on rank-two archimedean matrices in mixed real and complex coordinates. For positive `n` it is smooth. Its meaning here is a representative of the desired **double coset** at every place. No matrix power identity is needed.

`mixedTuple` passes to matrices over the individual completions. Reading a component in its real or complex model agrees with `readPlace`. In those coordinates `placeRoot` uses the smooth `radialRoot` supplied by the local radial construction. Each single-place contribution to `mixedRoot` is therefore a composition of smooth reading, radial substitution and inclusion maps. `smooth_mixedRoot` multiplies those contributions by induction on the finite set of places.

For a family of matching operators admitting radial models, `eval_mixedRoot` compares substitution by all their point maps with evaluation at this smooth representative. In each slice the local double coset equality gives the same value by biunitary invariance. Applying the finite slice identity `prod_slice` with all weights equal to one then replaces every coordinate. This works for a joint spherical test without any factorization hypothesis.

These constructions are derived from the local radial representative and the mixed-coordinate decomposition of the archimedean group.
