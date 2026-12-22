# Detecting geometric adeles by local evaluation

Kaletha, *Global rigid inner forms*, §3.5, p. 37, uses the realization of
geometric local units as a smooth induced module. `GeometricAdeles.evaluate`
gives the ring map underlying the corresponding local coordinates of a
geometric adele. We fix lifts of the places through embeddings $\iota_v$.
For $a\in\bar F$, $c\in\mathbb A_F$ and $t\in\Gamma_F$ the map is

$$
 e_{v,t}(a\otimes c)=\iota_v(t a)c_v\in\overline{F_v}.
$$

Here `atPlace` projects the full adele onto $F_v$, with the infinite and
finite places treated separately. Applying $\sigma$ to the left tensor
factor replaces $t$ by $t\sigma$. For $d\in\Gamma_v$ acting on the result,
the new argument is $\operatorname{decomp}_v(d)t$. These are
`evaluate_act` and `evaluate_decomp`.

`GeometricAdeles.ext` proves joint injectivity in the algebraic tensor
product. By induction on tensors, `exists_expansion` writes the difference
of two adeles as $\sum_i b_i\otimes c_i$ over any sufficiently large finite
Galois extension $E/F$. For a pure tensor one takes a Galois extension
containing its first factor and moves basis coordinates across the tensor
sign. For a sum one takes the compositum. `conjugateBasis` indexes a basis
by $\operatorname{Gal}(E/F)$ using the degree formula. At a fixed $v$,
`evaluate_expansion` gives exactly the matrix of `ShapiroInterpolation.expand`
applied to the local components of the $c_i$. Every automorphism of $E/F$
extends to $\bar F$. Thus vanishing of all evaluations forces all these
components to vanish by `expand_bijective`. The projections distinguish
adeles, so each $c_i$ is zero.
