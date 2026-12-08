# Scaled coordinate operators on oscillatory tests

For a real continuous covector \(\xi\), `planeWave` is
\(x\mapsto e^{i\xi(x)}\). Its directional derivative in direction \(v\)
multiplies it by \(i\xi(v)\).

`scaledPlaneWaveJet` recursively applies the operators
\(\varepsilon\partial_v + i\xi(v)\) in the ordered directions of a
derivative word. The product rule identifies this expression, for
a nonzero scale \(\varepsilon\) and smooth amplitude, with the
ordinary derivative of the amplitude times the wave of covector
\(\xi/\varepsilon\), after removing that wave and scaling each
derivative by \(\varepsilon\).

`CoordinateScalarOperator.scaledPlaneWaveAction` weights each
order-\(k\) scaled jet by \(\varepsilon^{r-k}\) for an operator of
order at most \(r\). At nonzero scale, multiplication by the wave
recovers the original operator on the oscillatory function times
\(\varepsilon^r\). At zero scale the action is multiplication by
\(i^r\) times the principal symbol. The factor \(i^r\) comes from
the covector term in each highest-order direction.
