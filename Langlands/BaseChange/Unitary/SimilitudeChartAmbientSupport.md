# The scalar obstruction and the ambient twisted sum

This module derives two facts needed to restrict a relative product identity to a multiplier chart in the setting of Clozel (1990), §6.1, pp. 282–285 and Kottwitz (1986), §4, pp. 249–250.

For fixed regular base data and local centralizer measures, `ChartFamilies` requires that the twisted representatives lie in the chart whenever the scalar norm condition holds. In that case choose a preimage of the multiplier and use the relative Hilbert 90 representative theorem in each factor to prescribe its component. Otherwise arbitrary stable families suffice.

The norm of a level multiplier lies in the ordinary level multiplier group. Indeed the ordered norm preserves each upper level and scalar extension reflects the ordinary level multipliers. Now suppose that an ambient spherical extension is nonzero at a point in the ambient norm fibre. The point belongs to a level double coset meeting the chart. Thus the base multiplier differs from a norm of a chart multiplier by a level multiplier. This difference is itself a chart multiplier of order zero, hence a norm by `mem_map_scalarNorm_of_multiplierOrd₀_eq_zero`. The scalar norm condition follows.

Consequently, when the condition fails, the ambient extension vanishes on the whole norm fibre. Twisted conjugacy preserves the fibre, so each integrand in the ambient twisted sum vanishes. This proof applies to arbitrary spherical extensions.
