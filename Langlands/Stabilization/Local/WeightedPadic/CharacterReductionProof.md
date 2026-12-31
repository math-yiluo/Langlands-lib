# From semisimple neighborhoods to a pointwise covariant character

`TraceCriterion.characterReduction` proves `CharacterReduction` in every
representation universe. Assume `SemisimpleSpecialization` and
`AdmissibleLocalDensity`. Fix a source satisfying `AdmissibleCharacter` and
write $T$ for the twisted trace of the given `TemperedOmega` representation.
Let $C_x(y)=x^{-1}y\theta(x)$ and $H_x(y)=xy\theta(x)^{-1}$. The trace law
`TemperedOmega.trace_pullback` reads $T(f\circ H_x)=\omega(x)T(f)$.

## The convolution condition

In `trace_level`, finite length gives a finite family $v_i$ whose translates
span the representation, by `Plancherel.exists_orbit_generators`. Van Dantzig's
theorem and smoothness give a common compact open stabilizer $K$ via
`exists_compactOpen_fixing_finite`. Suppose $f*1_{gK}=0$ for every $g$.
The integrated action respects convolution and left translation, and $K$ fixes
each $v_i$. Hence
$$
  0=\pi(f*1_{gK})v_i=\operatorname{vol}(K)\,\pi(f)\pi(g)v_i.
$$
Haar mass of $K$ is finite and positive. The kernel of $\pi(f)$ therefore
contains the indicated span, so $\pi(f)=0$. Its composite with the twisting
operator is zero and the finite-rank trace vanishes. This verifies the second
distribution hypothesis with one $K$ for all tests.

## Transport and gluing

`conj_preserving` uses unimodularity of the reductive group of rational points
to make both translations in $C_x$ measure preserving. This map is also a
measurable embedding. In `conj_integral`, substituting $z=C_x(y)$ and using
$H_x(C_x(y))=y$ gives
$$
  \int f(H_x(z))d(z)\,dz=\int f(y)d(C_x(y))\,dy.
$$
Fix $p$. Specialization gives a point of the orbit closure with semisimple
adjoint differential. Take the neighborhood $U$ and integrable density $d$
at that point from `AdmissibleLocalDensity`. Some $C_x(p)$ lies in $U$.
For a test supported in $C_x^{-1}(U)$, the pullback $f\circ H_x$ is supported
in $U$. `local_transport` combines the trace law with the integral identity
to give the integrable density $\omega(x)^{-1}d\circ C_x$ there.

`measurable_density_of_local` applies the distribution gluing theorem to the
singleton family consisting of $T$ and its Haar measure. The set on which
local constancy is requested is empty. The resulting locally integrable
function has a strongly measurable version, which gives the same integrals by
almost-everywhere equality. Thus `global_density` yields a measurable $d$ on
all rational points with $T(f)=\int f(y)d(y)\,dy$ for every test.

## Choosing one representative for all conjugations

For fixed $x$, the composition $d\circ C_x$ is locally integrable by pulling
back integrable neighborhoods. The change of variables and trace law identify
its test integrals with those of $\omega(x)d$. Applying
`Distribution.ae_eq_of_density_eq_on_open` on the whole group proves
$d(C_x(y))=\omega(x)d(y)$ for almost every $y$ (`density_covariant_ae`).

To obtain a simultaneous pointwise law, `equivariant_version` uses the relation
$$
  P(y,c)\quad\Longleftrightarrow\quad d(C_x(y))=\omega(x)c
  \quad\text{for almost every }x.
$$
Continuity of the group operations, the automorphism and $\omega$, together
with measurability of $d$, gives joint measurability of the equality with
$c=d(y)$. `Measure.ae_ae_comm` interchanges the two almost-everywhere
quantifiers, giving $P(y,d(y))$ for almost every $y$. Whenever a value $c$
exists it is unique, since any two witnesses agree after multiplying by the
same nonzero $\omega(x)$ on a common conull set. Define $\Theta(y)$ to be
that value when it exists and zero otherwise.

Left invariance under $x\mapsto gx$ and $C_{gx}=C_x\circ C_g$ carry $P(y,c)$
to $P(C_g(y),\omega(g)c)$. Applying this implication with $g^{-1}$ also
preserves the exceptional set where no witness exists. Consequently
$\Theta(C_g(y))=\omega(g)\Theta(y)$ everywhere, in particular at every
regular $y$. Finally $\Theta=d$ almost everywhere. Local integrability of $d$
and continuity and compact support of $f$ give integrability of $fd$. Passing
to the almost-everywhere equal product $\Theta f$ gives both assertions about
test functions in `Characters`.
