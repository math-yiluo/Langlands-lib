# Integral unit tests for isolation

`similitudeDefaultComponent D v` takes both projected level indicators, with the Haar measures normalized to give each level mass one. Its components are Schwartz–Bruhat functions by compactness and openness of the local levels.

`nonempty_similitudeCofiniteUnits_of_integralSums` assumes equality of ordinary and twisted stable sums for the two integral coordinate indicators at almost all finite places. The hypothesis ranges over regular parameters, all systems of fibre representatives, and compatible normalized orbital data whose ambient measures give each of the integral sets mass one. The extension coordinates use a fixed basis over the ground field.

The proof uses `eventually_similitudeIntegralVariables` and `eventually_similitudeRestrictedIntegralVariables` to identify the two indicators with those of the projected levels. It chooses orbital data from `nonempty_similitudeFiniteOrbitalData`. The transport and representative clauses come from `match_prescribed`. The sum hypothesis supplies the comparison clause. This constructs `SimilitudeCofiniteUnits`, to which `similitudeIsolatingTestsExist_of_cofiniteUnits` applies in the presence of realization charts and a totally real extension.
