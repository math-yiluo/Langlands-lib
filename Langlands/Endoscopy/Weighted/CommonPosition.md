# A common integral position across twists

In the descent of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.3, the maximally split torus of the connected
centralizer has to extend to the hyperspecial model. For a smaller Levi in
§5.4 one also needs containment in that Levi. `IntegralPosition` records a
single choice in the original neutral Levi centralizer. The generic torus
map factors through the pinning under the rational alignment, and extends
from a reductive torus model to the specified intersected model.

`IntegralPosition.extends_twist` composes this extension with the closed
inclusion in the original ambient model. The generic map already factors
through the source of the corrected transporter. The closed immersion
lifting lemma therefore gives a morphism to this source model. Composing
with the integral comparison gives the required map to the target.

`CommonTwists.exists_positioned` keeps the ambient centralizer, its model
and the Levi inclusion from `exists_attached`. It inserts the transported
torus in place of the initial torus. Maximal splitting passes through the
isomorphism and then the inclusion of a split-torus centralizer. The
fibrewise maximal torus theorem gives closedness, hence both intersection
identities, also after composing with the closed Levi inclusion.
`Attached.fits_of_torus` gives containment in the smaller Levi. This argument
assumes the initial position and uses it for every twist.
