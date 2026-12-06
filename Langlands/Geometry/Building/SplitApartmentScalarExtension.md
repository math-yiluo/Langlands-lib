# Scalar extension of an apartment for a split maximal torus

`KPApartmentData.exists_splitMaximalTorus_scalarExtension` applies the field-restriction construction of `IntegerValuation.exists_mulDepth_apartment_comparison` when the acting torus is split maximal. In this case the torus represents its own centralizer, so the split-torus compatibility of the apartment supplies the required compatibility on the entire centralizer.

The chart is characterized by restriction of its root values to the original field. A real cocharacter translation restricts along the natural map of split cocharacters, and scaling the original root values scales that translation. Injectivity of restriction on the upper apartment proves the asserted formula for the chart direction.

`KPApartmentData.exists_splitMaximalTorus_scalarExtension_transport` gives the same extension in an isomorphic presentation of the upper torus and group. The comparison carries the chart, the group action, and the natural linear direction.
