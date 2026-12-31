# Measurements on visible product fibres

The transfer factors in Arthur, *A stable trace formula I*, §8, (8.1),
pp. 104–105, enter a sum over bounded classes. To compare this sum after
regrouping the enlarged coefficients, the same bijection must identify both
the transfer factors and the ordinary integrals. The lemmas here transport
that comparison from a stable label to the occurrence used by the sum.
They use the parameter and label equivalences of `UnipotentLeviParameters`
and `UnipotentLabelFibres`.

`orbitalAt` uses the orbital integral of the unit for the full group and
the given weighted integral for a proper Levi. `MeasuresPosition` requires
a class bijection, a measurement of the added coordinate for each product
presentation of the image, and equality of the corresponding ordinary
integrals. `MeasuresIndex` is the analogous assertion for a source index,
where the added coordinate has already been selected.

* `measures_parameter` applies the measurement to the original and added
  coordinates stored in the parameter. Its image and product equations give
  the required decomposition. One then writes the parameter as the image of
  a source index. In each of the two Levi cases, `parameter_factors`
  identifies the added coordinate and `orbitalAt` gives the orbital of the
  actual row.
* `measures_fibre` uses `fromLabel_image` to obtain the same assertion
  from the image of a label in the fibre. It requires no injectivity of
  the map taking labels to their transfer images.
* `ProductData.Measured` tests the image of a stable block label.
  `Blocks.measures_product` transports a visible reference label to the
  indicated Levi position, uses visibility to enter the fibre and applies
  `measures_fibre`. Thus the measurement refers to the precise occurrence
  in the product parametrization of `UnipotentBlockPositions`.

The input still includes the measurement and the comparison of ordinary
integrals at the transported label. Only visible indices enter the last
conclusion.
