# The determinant criterion for the oriented spectrum

For two sections of the same even orthogonal L-group over the real Weil
group, `IntertwinerSign φ ψ a` asks for an orthogonal isomorphism from the
standard representation of $φ$ to that of $ψ$ with determinant $a$.
By `assemble_bijective` this isomorphism has a special part and a component.
`det_assemble` identifies the component with its determinant, and
`orthogonalSection` translates intertwining into the equation on sections.
These facts give `IntertwinerSign.iff_component` for either integer unit.

Fix a chamber $C$ and an elliptic lift in degree $2(m+1)$. Write $ψ$ for
the composition attached to the ordered weights. The results of
`ProductRealOrientation` and `ProductRealOrientedSpectrum` identify
membership of the ordered weights with determinant $1$ in the preceding
test and membership of their reflection with determinant $-1$.
For a signed permutation $u$, `pairMove` carries $ψ$ to the composition
for $C.\mathrm{exponent}(u)$. Its determinant $d(u)$ is `flips u` by
`ProductRealPairMove`. Composing with this isometry or its inverse proves
`OrientedSpectrum.exponent_iff` since $d(u)^{-1}=d(u)$. Thus membership
of the moved weights is equivalent to `IntertwinerSign φ ψ (flips u)`.

For a section matching the discrete real sum, opposite parities both
occur exactly under outer stability by `OrientedSpectrum.and_reflected`.
Take any oriented exponent, which exists by `exists_exponent`, and express
it as a move $u$ by `Chamber.signedSpectrum_iff`. Then `parity_coset` gives
for every move $v$

$$
 C.\mathrm{exponent}(v)\in\mathrm{OrientedSpectrum}(φ)
 \quad\Longleftrightarrow\quad d(u)=d(v)\ \lor\ \exists i,\ C.\mathrm{ordered}(i)=0.
$$

Here the zero coordinate criterion is `MatchesOrthogonal.stable_iff_zero`.
The comparison concerns complex orthogonal transporters. Real Weyl
transport of genuine characters is a separate condition.
