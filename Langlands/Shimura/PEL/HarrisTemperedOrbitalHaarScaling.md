# Haar normalization in norm-one tempered character density

Bouaziz states weak density of tempered characters with Haar measures obtained
from an invariant bilinear form. To apply this density input to the Harris
similitude group, one can work with a single ambient Haar measure on
\(G_1=\{g:|\nu(g)|=1\}\) and one compatible quotient measure for each regular
semisimple point. [Bouaziz, §1.2 and Corollary 3.3.2(c)](https://www.numdam.org/item/10.24033/asens.1701.pdf).

`HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement` expresses this
fixed-measure premise. It requires that the norm-one orbital integral for each
chosen quotient measure belongs to the pointwise closure of the span of
tempered trace functions. The trace functions have the prescribed inverse
positive split-centre character. The Haar measure on each centralizer is
right invariant and the quotient measure is compatible in the sense of
`Langlands.QuotientIntegration.IsCompatible`.

`NormOneOrbitalInTemperedTraceClosure.of_compatible_measures` transports that
closure membership. If the ambient measure is multiplied by \(a>0\), the same
representations are tempered in the direction needed because the defining
\(L^p\) integrability survives constant rescaling. The integrated operator and
its trace are multiplied by \(a\). Each original trace function is therefore
in the span of the new trace functions, by multiplication by \(a^{-1}\).

Haar uniqueness also gives a factor \(b>0\) for the centralizer measure.
`IsCompatible.smul_eq_smul` gives \(b\,d\dot x_{\mathrm{new}}
= a\,d\dot x_{\mathrm{old}}\), so the new orbital function of the test is
\((a/b)\) times the old one. The pointwise closure of the trace span is a
submodule and is closed under that scalar.

`harrisNormOneTemperedOrbitalDensity_of_fixedMeasures` applies the transport
to the measures in `OrbitalMeasures` and obtains
`HarrisNormOneTemperedOrbitalDensityStatement`. Combining this with
`harrisTemperedTraceRegularOrbitalReduction` proves
`HarrisTemperedTraceRegularOrbitalFixedMeasureReductionStatement`.
