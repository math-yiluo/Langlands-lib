# Coefficient automorphisms on the local Picard factors

Fix a curve $X$ over a field $k$, a finite set $s$ with disc coordinates, a parameter family $a$ and a test $f$ over a $k$-algebra $R$. Suppose that an automorphism $e$ of $R$ over $k$ fixes $f$ under precomposition on schemes. Let $J$ be an affine commutative group scheme over the space of parameter values.

At a point $x$ in $s$, `atPointShift` acts on $\kappa(x)\otimes_k R$ by $1\otimes e$. Applying the power series and punctured disc functors and then taking spectra gives `wholeShift` and `puncturedShift`. The puncture inclusion commutes with these automorphisms. By naturality of the disc map and invariance of $f$, the disc automorphism lies over the parameter values (`discTestShift`).

The Grassmannian label at $x$ describes a torsor on the disc with a frame on the puncture. `discLabelShift` takes the pullback of both along this square. More precisely it transports `FramedTorsor.restrictClassesEquiv` through `discLabelEquiv`, which accounts for the two ways of pulling back $J$. The resulting permutation respects the contracted product by `discEquiv_mul` and multiplicativity of pullback (`discLabelShift_mul`).

For the comparison with the whole tuple, assume $k$ perfect, $X$ separated and smooth of relative dimension one, all points of $s$ closed, and $J$ smooth. Use the Higgs reference pair, disc sections, stabilizer evaluation and open locus of `openFrameEquivalence`. For a tuple $z$, `loopShift_at` proves

$$
  (\mathrm{loopShift}(z))_x=\mathrm{discLabelShift}_x(z_x).
$$

Indeed the two maps from the puncture to the complement of $s$ agree after composition with its open immersion into the curve, by naturality of the disc and puncture maps. Cancelling that immersion gives `punctureOpen_shift`. The composition law `FramedTorsor.restrictClasses_square` now compares the two pullbacks of a torsor framed on the complement. Represent $z$ by such a class and use `openFrameEquivalence_disc` to read off the coordinate on each side. This derives the formula from the framed restriction description without choosing representatives of local cosets.
