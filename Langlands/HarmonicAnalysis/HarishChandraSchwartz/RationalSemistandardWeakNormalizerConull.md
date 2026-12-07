# Normalizer regularity on semistandard discrete-series orbits

Waldspurger uses the regular unitary locus in §VI.4.1(ii) of *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, with
normalizer regularity as in §V.1.1.

`exists_openConullRegularTwists_dynamic` applies the finite central-character
tests of `exists_openConullRegularTwists` to a presentation that retains the
dynamic Levi. The comparison of the two parameter characters transfers the
regularity assertion to the actual inducing twist.

`ae_normalizerRegularRepresentative` uses the square-integrable base
representative to obtain the central character and split component. The
character restriction isomorphism transports the intrinsic Haar measure and
pulls the regular set back to an open conull subset of the unitary twisting
group. The orbit measure inherits the almost-everywhere assertion. At each
such parameter the inducing class is that of the literal twist, and an
isomorphism transfers regularity to every representative of the class.
