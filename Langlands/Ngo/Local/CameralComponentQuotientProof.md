# Proof of the component quotient on loop classes

`Langlands.Ngo.Local.cameralComponentQuotient` proves
`CameralComponentQuotientStatement` for the comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.1–6, pp. 49–52.

Let \(e\) be the isomorphism from Picard components for the relative
identity component to the loop class group \(Λ\), and \(m\) the map to
Picard components for the full model. Use \(q=m\circ e^{-1}\).
Surjectivity follows from that of \(m\). Exactness gives a surjection
from the finite special-fibre boundary source onto \(\ker q\) by
composing the boundary with \(e\). This proves finiteness.

For surjectivity of the loop class map, lift a class through \(e\),
the component projection and the map from loops to Picard points.
The loop formula for \(e\) gives the prescribed class on the image loop.
Conversely, any loop in the full model lifts along the map from the
relative identity component on generic loops. Extension of its Picard
point is represented by the image loop, giving the formula for \(q\).

For the ordinary sequence, exactness identifies the kernel with the
boundary image, which the given boundary formula identifies under \(e\)
with the classes of integral sections. For the dual sequence, use its
kernel equivalence directly after applying \(e^{-1}\).
