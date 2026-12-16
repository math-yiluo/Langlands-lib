# Smooth extensions of radial convolution powers

`SmoothRestriction` means that a function on $G=\mathrm{GL}_r(\mathbb C)$ is
the restriction of a smooth function on the real vector space of all complex
$r\times r$ matrices. This sufficient condition for smoothness is convenient
for the two tests `radialSource` and `radialTarget`. Their extensions are the
weighted cutoff and the degree-one cutoff of `KPArchRadialTest`.

`SmoothRestriction.powers` proves this condition for each positive convolution
power of a compactly supported continuous test $f$ satisfying it. Index zero
represents one factor. If $F$ extends the preceding power, the next extension is

$$X\longmapsto \int_{\operatorname{tsupp}(f)} f(y) F(y^{-1} X)\,d\mu(y).$$

Left multiplication by $y^{-1}$ is a real linear operator on matrices varying
continuously with $y$. The compact parameter integral theorem
`Langlands.Analysis.compactLinearParameterIntegral` gives smoothness, taking
both open sets to be the whole matrix space. On invertible matrices the
integral agrees with convolution since $f$ vanishes outside its closed support.
This argument needs only finiteness of the measure on compact sets.
