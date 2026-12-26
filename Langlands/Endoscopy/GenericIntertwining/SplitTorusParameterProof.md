# Constructing the parameter for a full split central lattice

The theorem `splitTorusParameter` proves `SplitTorusParameterStatement`.
Suppose every cocharacter in `Lattice n` lies in the split central lattice
of the Levi `L`. Fix a Weil element `w` whose reciprocity unit is $-1$. The
theorem builds a `PadicClassical.Parameter` on the returning weights of a
realized path. Its pair at a weight $β$ is the character line of the
reciprocity pullback of the inducing character $χ$ along the cocharacter
with coordinates of $β$. Its torus homomorphism sends $y$ to
$χ(y(-1))$. A representation on which $D.M$ acts through $χ$ then has
this split central action. The proof uses the following facts.

1. `CentralBlocks.eval_add` in `ClassicalCentralBlocksProof` reads the
   chosen cocharacters in the faithful matrix frame. At a fixed unit the
   exponents of the diagonal entries add, including the reflected
   coordinates and any middle coordinate. Multiplication of diagonal
   matrices and injectivity of the frame give $(y+z)(t)=y(t)z(t)$. Thus
   `SplitTorus.value` evaluates a character at $t$ as a homomorphism on the
   split central lattice. The private lemma `pullback_neg` derives from this
   that at every Weil element the value for $-y$ is the inverse of that for
   $y$.
2. `coordinates_restrict` applies the dot product to each coordinate axis,
   which belongs to the split centre by hypothesis, so `coordinates` is a
   left inverse of `restrict L`. This left inverse proves injectivity. By
   the path realization, each returning weight lies in the image of a
   returning positive coroot. Consequently `lines_eq_singleton` shows that
   its full positive fibre is the singleton of its recovered coroot.
3. Every weight gets the character pair of the pullback through reciprocity
   (`characterPair`). The character line is continuous. Inversion gives the
   opposite pair, by `dualZeroMonodromyEquiv` and `dualCharacterLineEquiv`
   (the private lemma `pair_dual`). The diagram fixes every vector because
   the split central lattice is full. The odd unitary alternative would
   negate the constant vector one in positive rank, which is impossible. On
   the pinned trivial line the singleton basis therefore has the required
   positive sign (the private lemma `pinned_basis`).
4. At the distinguished Weil element the action on the actual line is
   multiplication by $χ(α(-1))$, and the pinned action is the identity. The
   scalar matrix on a singleton basis is upper triangular with this only
   diagonal entry (the private lemma `levi_line`). This proves the Levi
   condition with the torus homomorphism obtained from `SplitTorus.value`
   at the unit $-1$, composed with the inclusion of `Lattice n` into the
   split central lattice.

The resulting parameter has the asserted splitting and pairs by
construction. Its torus value on the included split centre is the same
character evaluation, so the assumed scalar action of $π$ applies directly.
