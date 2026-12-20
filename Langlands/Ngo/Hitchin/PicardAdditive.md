# Additivity in the group homomorphism

For flat affine commutative group schemes $J,K$ locally of finite
presentation over a scheme $X$ over a field, `picardEvaluation X K x`
sends a homomorphism $f:J\to K$ to the component of the extension of
$x$ along $f$. It is additive in $f$.

To prove this, take a torsor representing $x$, extend it along two maps
$f,g$, and send each point to the class of its two images in the
contracted product. Equivariance in both factors gives equivariance of
this map along $f+g$. Thus `picardComponentsMap_add` follows from the
component formula for the contracted product. Evaluation at zero,
differences and finite sums follow by additivity.

`PowerCoordinates J K I` specifies projections and inclusions indexed by
a finite type $I$ satisfying the biproduct identities. In particular
`PowerCoordinates.split` uses the coordinate characters and cocharacters
for the split torus over an arbitrary scheme. `PowerCoordinates.components`
identifies Picard components for $K$ with $I$-tuples of Picard components
for $J$. The inverse sums the classes extended along the inclusions.
Its two inverse identities follow by applying additivity and functoriality
to the biproduct identities.

This is an internal consequence of the torsor construction used to pass
from induced tori to their finite powers and relations in the argument of
Ngô, *Fibration de Hitchin et endoscopie*, Lemmas 6.5–6.6, for the
component calculation of *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3.
