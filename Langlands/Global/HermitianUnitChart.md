# Extension from the chart of invertible real middle entries

`IsUnitChartKernelLimit` is the normalized level kernel limit for continuous compactly supported tests whose closed supports lie in the open chart where the real middle entry is invertible.

`ae_unit_middle_frameHaar` applies scalar translation in the middle entry to see that this chart has full frame Haar measure. `ae_unit_middle_adelicFrameMeasure` proves the corresponding property for the sum of products of real chart measures and s-finite finite measures, using the parametrization of the real chart.

In the division algebra case with invertible level and second-kind involution, assume the single-lattice Fourier estimates and a target measure concentrated on the chart. `IsUnitChartKernelLimit.extend` proves `IsFrameKernelLimit` for the same measure and scalar. Multiply the original test by continuous cutoffs in the middle coordinate. They start at zero and eventually equal one at every unit. Their closed supports lie inside the chart.

Choose a product majorant with summable phase coefficients and a Fourier-positive real factor. Multiply it by one minus the cutoff to dominate the error. These functions are bounded by the norm of the original majorant and tend to zero almost everywhere for the frame Haar measure. Each phase coefficient is bounded in norm by the corresponding original coefficient, by the hyperbolic plane estimate in `HermitianProductCutoff`. This gives `HasFrameErrorMajorant`, so `isFrameKernelLimit_of_chart` extends the limit.
