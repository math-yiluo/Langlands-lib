# Rational central targets in simultaneous orbital interpolation

## Which central tuples lift?

Let \(d\) be a nonsquare in a number field \(K\), let \(L=K(\sqrt d)\),
and select real places by an embedding \(r\) of an index set \(I\).
For a tuple \(v\) of local norm-one points with zero imaginary coordinates,
`centralLift_iff` proves
\[
  \exists x\in L^\times,\quad
  \operatorname{atReal}_r(x/\bar x)=v
  \quad\Longleftrightarrow\quad
  v=(1)_i\ \text{or}\ v=(-1)_i .
\]
Here the bar denotes the quadratic involution. `DiagonalCentral` denotes
the condition on the right. In fact `diagonalCentral_atReal` needs vanishing
at just one selected place for a tuple known to come from a global torus
point. The place embedding is injective, so the global imaginary coordinate
vanishes. By `norm_one` the square of the real coordinate is then one.
Base change respects both signs by multiplicativity and `atReal_minusOne`.
The converse uses the unit \(1\) and `hilbertMap_surjective` at \(-1\).
For an empty selection all tuples equal \(1\).

Given central tuples \(z_j\) and an assignment \(\pi:H\to J\),
`centralLifts_iff` applies this equivalence pointwise and chooses the lifts
together. Only indices in the image of \(\pi\) matter. For finite \(H\)
and injective \(z\), `card_used_le_two` bounds the size of that image by
two when the assigned tuples are diagonal. The proof maps the image
injectively into the pair of constant signs.

## Uniform interpolation

Take finite \(I,J,H\) with \(I\) nonempty. Assume \(K\) totally real,
\(r\) surjective and each real radicand nonsquare. Use distinct central
tuples \(z_j\) and Jordan quotient measures \(A\) for each tuple, real
place and orbit sign. Let \(W\) be open in the finite coordinate space
for a finite set \(S\) of finite places. Fix finitely supported target
masses \(c_k\) on `LocalRow d W`, the tuples of finite local torus
points with coordinates in \(W\). Use real units \(a_i,t_i,u_i\) with
\(u_i\) outside the local norm group, Borel Haar measures \(\mu_i\)
on \(\mathrm{SL}_2(\mathbb R)\), and torus measures \(dt_i\). Require
`CompatibleOrbits` for \(\mu_i,dt_i\) and the chosen regular orbit
measures \(\nu_i\) at every regular torus point.

`UniformFiniteOrbitInterpolation` requires one source coefficient family
to satisfy `FiniteOrbitInterpolation` for every continuous torus character
family taking \(-1\) to \(-1\), every finite normalization neighbourhood
and Hecke character satisfying `FiniteNormalization` there, every tuple
of real units \(s\), and all lifts of the samples and assigned targets.
The real Hilbert projections must be the samples and \(z_{\pi(k)}\),
respectively. The finite character factor scales each sample and each
target mass on its own lift before terms are combined.

For diagonal assigned targets,
`existsUnique_uniformFiniteOrbitInterpolation` supplies the reference
lifts by `centralLifts_iff` and applies
`existsUnique_finiteOrbitInterpolation`. The result gives a unique source
family without requiring lifts as input.
`existsUnique_uniformFiniteOrbitInterpolation_iff` also proves the
converse whenever `LocalRow d W` is inhabited. If any assigned tuple
fails the sign condition, there is no family of target lifts, so every
coefficient family satisfies the universal condition. At a local row,
the zero family and the constant family of unit point masses differ
at the offending index. If there are no local rows, the coefficient
space itself has only one element, giving the sole exception.
