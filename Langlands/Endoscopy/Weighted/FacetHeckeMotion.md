# Splitting a motion at the special point

The translation and spherical factors in `Transport.Indexes` can be obtained
from the permutation definition of `Transport.iwahoriWeyl`. The construction
uses a chart realizing the transport and a base position $v_0$.

`Transport.iwahoriWeyl_linearPart` describes differences of images of any two
positions by one Weyl element $w$ preserving rational directions. For a generator
this follows by subtraction. The corresponding descriptions compose because
all group elements preserve positions. For an inverse, apply the description to
the two inverse images and invert the resulting linear map.

`Chart.Realizes.exists_spherical_motion` uses the affine action about $v_0$
with linear part $w$ on positions and the identity on their complement. The
analogous construction for the inverse Weyl element gives its inverse, by
preservation of positions under both actions. The zero translation has the
zero integral witness, so this permutation is a generator and it fixes $v_0$.

`Chart.Realizes.translation_mul_spherical` applies this construction to the
linear part of $n$. Writing $p$ for the resulting permutation, evaluation at
$p^{-1}v$ and $v_0$ shows that $np^{-1}$ translates every position by
$n v_0-v_0$. This gives the desired product inside the group without needing
an independent description of the lattice of all its translations.
