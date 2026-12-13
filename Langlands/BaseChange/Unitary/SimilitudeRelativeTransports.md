# Centralizer measures over independent extensions

In the ambient product comparison of Clozel (1990), §6.1, pp. 282–285,
the measures at corresponding regular elements are related by centralizer
transport. Here the reference group is the centralizer of the ordinary
base point in the full product. `coordinates` identifies it with the
product of the ordinary centralizers. Pulling back the product of their
Haar measures gives the Haar measure `reference`.

For each ordinary element of the stable fibre, `transportF` applies the
chosen matrix conjugations coordinate by coordinate. For a point of the
norm fibre, `transportL` extends scalars before conjugating to the norm.
The matrix and multiplier formulas describe these maps on points. In
particular only the scalar extension changes the multiplier coordinates.

The two measure preservation results follow by composing the reference
coordinate change with these local transports. The centralizer measures
of the product families have the required product images in the ambient
groups by `ChartOrbitalFamily.product_map`. The defining local transport
identities therefore give the claim by `productTransport_preserving`.
