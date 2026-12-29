# Exclusion from transfer and detection at a simple site

`CriticalExclusionStatement` relates `HeckeSystem.SimpleFamily.Excluded`
to the three tests in `SiteDetection.Detected` on the same spectral
expansion at a fixed linear parameter. This is an internal reduction for
the complement of the selected sites in the critical comparisons of
Arthur, §6.4, pp. 330–332, and Mok, §7.4, pp. 201–204.

At an undetected site, `SiteDetection.Sources` holds for the indicated
assembly and parity data. This removes any need to supply lower terms for
such a site. At a site excluded from transfer of the parameter, detection
is equivalent to nonvanishing of the predicted linear form \(M_j\).
In particular, if the predictions are supported on a set containing
every site that is not excluded, all sites outside the set satisfy
`Sources`. The statement leaves the support of the predictions open.
