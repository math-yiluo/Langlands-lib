# From full packet labels to connected coordinates

`Langlands.Endoscopy.Generic.tableCoordinates` proves
`TableCoordinatesStatement` for the full packet at the given Whittaker
normalization $w'$. It first proves that every connected member has a
full occurrence. The measure and branching hypotheses enter only in the
construction of `ClassicalPacket.Coordinates`.

## Surjectivity of the occurrence map

Write $q$ for the inclusion of the connected component quotient in the
full quotient and $\eta_a$ for the character attached to a connected
member $a$. In `extendCharacter`, injectivity of $q$ implies that twice
any element of its domain is zero, since this holds in the codomain.
Thus $q$ is linear over $\mathbf F_2$. Choose a linear left inverse $p$.
The character $\psi=\eta_a\circ p$ extends $\eta_a$ along $q$.

By surjectivity of the full pairing, some occurrence $d$ has character
$\psi$. The restriction law `ConnectedLabels.pairing` gives

$$\eta_{\rho(d)}(y)=\psi(q(y))=\eta_a(y).$$

Using `X.trace` and surjectivity of `X.equiv w'`, this gives equality
of characters on the whole finite group $X.T$ for the two irreducible
representations assigned by `X.d w'`. In `eqOfCharacter`, orthogonality
would give inner product zero for inequivalent representations, whereas
substituting the common character gives one. The representations are
therefore equivalent. The `distinct` field of the pairing gives
$\rho(d)=a$.

## The trace on averaged tests

Put $A_cf=(f+f\circ c^{-1})/2$. The pullback of $A_cf$ along
$\beta^{-1}$ is fixed by averaging with respect to $\beta c\beta^{-1}$.
Indeed, the conjugate involution interchanges its two summands, as
`averageFixed` verifies pointwise using $(c^{-1})^2=1$. This supplies
the invariant test in the even orthogonal clause of `TableBranching`.
All other branching data come directly from `FibreRestriction`.

The full packet `X.full w'` can depend on $w'$. Replace the packet at
key $x$ by this packet, leaving the group, parameter, measure and test
construction unchanged. Applying `tableRestriction` to the resulting
table and the surjection $\rho$ gives, for each $a$, the sum of the full
traces in its fibre on the extension by zero of $A_cf\circ\beta^{-1}$.
This sum equals the connected trace on $A_cf$ multiplied by the component
index, which is exactly the `reads` field.

Finally, evaluation of `tableConnectedTest` at $\beta(y)$ gives
$f(\beta^{-1}(\beta(y)))=f(y)$ by the formula for extension by zero on
an open subgroup. The coordinates use the specified $\beta$, lift and
$c$ directly, so the three requested equalities hold by reflexivity.
