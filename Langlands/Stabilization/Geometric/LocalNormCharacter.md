# Characters along a geometric norm chart

The almost compact support condition in Arthur, *A stable trace formula III*,
§3, pp. 28–30, calls for control on height fibres in the local construction
around (3.2′). The following algebraic lemma for comparing such heights is
derived from the pinned norm diagram.

Let the field be algebraically closed of characteristic zero and let `N` be
a `NormChart` with `WeylCompatibility`. Write $i,j$ for the two torus
inclusions and $\xi$ for the map of tori. For a source character $\chi$
fixed by the source twist, `matching_power` constructs a `MatchingPower`,
i.e. a positive integer $d$ and a character $\psi$ of the target group with

$$\chi(i(t))^d = \psi(j(\xi(t))).$$

* The value $\chi(i(t))$ is the same for any two parameters with conjugate
  target torus images. Indeed, adjoining the chart origins gives source
  points related to the same target point. By `normClass` these points are
  twisted conjugate, so their character values agree. Cancel the contribution
  of the source origin.
* In particular the source restriction is trivial on the point kernel of
  $\xi$. The lemma `torus_power` shows that a positive multiple of the
  restriction comes from a target torus character. A cocharacter testing
  membership in the rational span of the pullbacks takes its values in the
  kernel, since characters separate points on a split torus. Its pairing
  with the source restriction must vanish, by testing all units of the
  infinite field. This proves membership, and clearing denominators gives
  the multiple.
* The target torus character is Weyl invariant. The normalizer acts by
  conjugation on torus points and $\xi$ is onto on points, so the first
  step gives equal evaluations. Testing on cocharacters gives equality of
  characters. In `ambient_power` the rational character space is the sum
  of the relative root span and the restriction space. The latter is fixed
  by the Weyl group. The root component of a fixed character is therefore
  fixed and vanishes, since the Weyl group is finite and each root can be
  sent to its negative. Clearing denominators again gives the required
  ambient character after multiplying the two exponents.

For two related pairs $(\delta_i,g_i)$, `MatchingPower.ratio` proves
$\chi(g_1 g_2^{-1})^d=\psi(\delta_1\delta_2^{-1})$. The target origin acts
trivially by twisted adjoint action. This reduces the target calculation
to ordinary conjugation, and taking ratios cancels both origins. This
identity requires no descent of $\psi$ to a smaller field.
