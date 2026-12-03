# Weighted restricted root filtrations at extended depths

For an upper apartment point \(y\) and a lower character \(\alpha\),
`KPApartmentData.torusRestrictedDepthFiltration` generates a subgroup from
all upper root filtrations \(U_{b,y,m d}\) where \(b\) restricts to
\(m\alpha\) and \(m\) is a positive integer. Its ordinary-depth value agrees
with `torusRestrictedRootDepthSubgroup`. At infinity the generators are all
trivial. At \(r+\), the strict-depth generator on such a root is the union
of its ordinary-depth terms at \(t>mr\). Writing \(s=t/m\) expresses the
generator as a member of the corresponding weighted span at \(s>r\).
Conversely each weighted ordinary span at \(s>r\) lies in the span at \(r+\)
by monotonicity of the root filtrations.

`MaximalUnramified.depthFiltration_eq_comap_torusRestricted` extends the
weighted root comparison in the proof of Kaletha–Prasad Proposition 12.8.5
from ordinary depths to all `DepthIndex` values. At a strict depth, the
ordinary subgroups form directed families because smaller depths give larger
subgroups. The preimage of their union is the union of their preimages, so
the ordinary comparison proves the equality at the strict depth. At infinity,
closedness of the lower embedding gives injectivity on rational points, and
the preimage of the trivial upper subgroup is trivial.

The weighted comparison comes from Kaletha and Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Proposition 12.8.5 and its proof, printed pp. 462–463
(PDF pp. 493–494), using the valuation translation of Lemma 6.1.6. Strict
and infinite depths use their *Corrections and additions* of 1 November 2024,
corrected §1.6 (PDF pp. 21–22).
