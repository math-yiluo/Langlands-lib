# Central projection on compact orbital classes

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, pp. 957–958, use central averaging in the
two unnumbered integrals following (1). The remark there describes
height cutoffs giving compact support modulo the centre. See also
VIII.1.6(3)–(4), p. 948, for the height and translation laws. The
calculation below compares two kinds of height components for the
quotient decay problem in Arthur, *A stable trace formula III*, §4,
proof of Lemma 4.3, pp. 56–57.

Fix an orbital chart $O$ with height in an additive group $B$, a closed
central subgroup $Z$ whose height fibres are compact, Haar measure $dz$
on $Z$, and a smooth unitary character $\omega$. Assume an
`OrbitalTranslation` describing the effect of central translation on
orbital evaluations and heights. The compact central tests transform by
$\omega^{-1}$. Their orbital quotient uses any chosen subset $S$ of
indices.

`centralOrbitalProjection` takes an ordinary compact orbital class to
the compact central class of the average of a representative. For
$i\in S$, `eval_centralOrbitalProjection` gives
$$
  (P x)(i)=\int_Z\omega(z)x(z\cdot i)\,dz.
$$
This formula proves independence of the representative. Surjectivity
follows from that of compact averaging. Applying $P$ to the class of
$L_z f(g)=f(z^{-1}g)$ multiplies the result by $\omega(z)$. Consequently
`matching_centralOrbitalProjection` puts $T\circ P$ in `matchingForms`
whenever it belongs to the given family of forms.

For a central almost compact class $x$, write $x_b$ for the ordinary
slice at height $b$, and $x_{[b]}$ for `centralComponent` on the
saturation by central heights, evaluated on $S$. Then
`centralOrbitalProjection_component` gives
$$
  P x_b = \operatorname{vol}_{dz}(\ker(H|_Z))\,x_{[b]}.
$$
Indeed the character cancels against equivariance. At $i$ the integrand
is $x(i)$ on the set of $z$ with $H(i)+H(z)=b$ and zero elsewhere.
Each nonempty such set is a translate of the kernel. Local constancy
makes the kernel open and it contains the identity, so its compactness
gives finite positive volume (`shiftFibre_mass_pos`). No normalization
to volume one is imposed. `rapid_centralComponent_iff` cancels this
scalar to transfer rapid decay in either direction for heights selected
by any function from a seminormed additive commutative group into $B$.
