# Descent through an injective algebra map

An injective algebra map from the finite dimensional normed algebra in this module is a closed embedding by finite dimensionality over a complete field. A convergent image of a net thus has its limit in the image, and convergence to its preimage follows from the induced topology.

In `forward_chart` apply this to the finite partial sums of the exponential when the image of the exponent lies in the small ball. Pull back the scaled power limit of `SmallBall` as well. In `inverse_chart` the image of $y-1$ lies in the small ball. Solve for the exponent in the complete target algebra and descend it by the scaled power limit. The series identity and convergence of powers of the exponent to zero also descend through the embedding.
