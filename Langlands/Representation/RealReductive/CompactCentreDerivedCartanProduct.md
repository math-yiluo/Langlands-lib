# The compact Cartan in a central product

Let \(G\) be equipped with `CompactCentreDerivedProduct` data and let its
compact Cartan have `CartanData`. The multiplication map
`CartanData.cartanCentreMultiplication` sends a pair consisting of a derived
Cartan element and an element of the connected central torus to their product
in the full compact Cartan. This is the restriction of the central
multiplication used in the compact-centre reduction of Borel–Wallach (2000),
II.5.1 and the proof of II.5.4, printed pp. 40–41. The construction uses the
subgroup topologies on the two Cartans.

The proof uses the preimage of the full compact Cartan under ambient
multiplication. Central-torus elements are exponentials of central Lie
elements and fix the Lie Cartan. If a product belongs to the full Cartan,
its derived factor fixes the image of the derived Lie Cartan. Compatibility
with the adjoint action and injectivity of the Lie inclusion give the fixed
point condition on the derived Lie Cartan itself. For the reverse inclusion
the two factors already lie in the full Cartan. Restriction to this preimage
preserves openness and surjectivity, and the multiplication is continuous.
