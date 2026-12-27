# Separation at a fixed infinitesimal character and Hecke label

`LabelSeparationStatement` gives the height-zero separation of the
discrete distribution for the ordinary and twisted normalized data of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1206. The common source assertions express how
the inducing spaces can be chosen in the Library model.

For any `ProperFamily`, the statement provides `ProperInputs` and
finite enumerations of the proper Levi classes and their regular
classes, and asserts `SeparatesAtEveryLabel`. Thus a slice exists, and
on every slice, for each label $s=(\nu,c^V)$ and each restricted
tensor $f$ at adelic levels $L$, one has

$$
 I_s(0,f)=\operatorname{tr}\bigl(P_s X_f U\vert_{\operatorname{im}P_s}\bigr)
            + R_s(f).
$$

Here $U$ is the twist on the canonical automorphic Hilbert space and
$X_f$ integrates the canonical action against the normalized test on
the zero slice, including the split character. The projection $P_s$
uses `levelSelectedParts` at `canonicalLabel`, undoing the split
character twist on the spectral data. The label stays unchanged if
the split character is trivial. The compression includes the selected
residual discrete spectrum. The proper terms instead use the inducing
spaces and the transfer and standard intertwining operators. The
remainder $R_s$ is the independently defined `orbitSum` of the
proper fibre traces. It equals the integral of the MW sum for any
realizing transfers and standard returns. The conclusion includes
integrability of the traces and trace class of the fibre compressions.

For a smooth connected reductive group and a choice of Euclidean
coordinates on the real character dual, one ordinary family suffices.
Every normalized datum induced by a group scheme automorphism with
continuous $\omega$ trivial on rational points admits a twisted family
with the same Levis, source parabolics and untwisted right actions.
Both formulas hold on their respective slices. The last assertion
gives ordinary and pinned families simultaneously for $\mathrm{GL}_n$
over every number field, $n>0$, with the pinned involution
$g\mapsto J\,{}^tg^{-1}J^{-1}$ of `Pinned.datum`.

These assertions concern fixed spectral labels. Absolute summation over
all characters of a given radius is a separate analytic question.
