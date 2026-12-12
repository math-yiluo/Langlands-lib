# Endpoint and weight bounds for the real segment translation

`realLatticeUpperEndpointsBound` shows that an upper gap of \(0\) or \(1/2\) on the real discrete-series lattice is at most \(|t_0-t_1|\). At gap \(1/2\) the two half-integral parameters must differ. If they were equal, the lattice congruence would make the half-unit gap an integer. The endpoint bound puts the four spectral tops in the order used in the translation argument of Mœglin–Waldspurger I.7.

`realExteriorTranslationWeightBounds` verifies the weight budget for exterior tensor monomials. Each of the \(m\) positive factors and each of the \(m\) dual factors selects \(p\) coordinates. A weight coordinate is the positive occurrence count minus the dual occurrence count. It lies between \(-m\) and \(m\), all the coordinates sum to zero, and the sum of their negative parts is at most \(mp\). These are the bounds used in the numerical comparison of translated spectra.
