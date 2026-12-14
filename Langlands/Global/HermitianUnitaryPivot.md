# Transport to the middle-unit chart

For a Hermitian triple $(x,y,z)$ with $y$ invertible and value $c+\sigma(c)$,
put $q=\sigma(y)z-c$. The map `framePivot` takes $(t,r,s)$ to

$$
(t+xr,\; yr,\; \sigma(y)^{-1}(s+qr-\sigma(x)at)).
$$

Its inverse first solves for $r$, then $t$, then $s$. For symmetric $a$ the
change in the pairing of two vectors is
$\sigma(r)(\sigma(x)ax+q+\sigma(q))r'$, which vanishes by the value equation.
This direct calculation gives `frameChartIsometry`, sending $(0,1,c)$ to the
specified triple.

For a finite dimensional rational division algebra and a symmetric unit $a$,
`exists_extendedFrameUnitary_of_middle` first uses `exists_frameUnitary` to
carry the chosen rational representative of level $i$ to $(0,1,i/2)$. It extends
this isometry by `extendFrameUnitary`, composes with the displayed map and takes
the inverse for the right action convention. This works over any commutative
rational coefficient algebra on the indicated chart. In the real case,
`ae_frameMeasure` puts almost every point on precisely the required level with
invertible middle coordinate, proving `ae_realFrameOrbit` also for $i=0$.
The argument gives no full-measure assertion for the finite adelic chart.
