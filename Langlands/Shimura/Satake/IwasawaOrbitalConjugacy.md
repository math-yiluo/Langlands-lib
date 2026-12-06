# Conjugation of discrete orbital supports

`orbitalValue_mk` proves independence of the coset representative using the
left and right level invariance of the Hecke function. `orbitalValue_conj`
then compares simultaneous conjugation of the point and left translation of
the coset.

The proof of `iwasawaOrbitalConjugacy` sends a valuation-zero coset \(q\) to
\(wq\), then translates it on the left by the cocharacter representative
of the opposite of the valuation of \(wq\). This correction preserves the
orbital value because the conjugated point commutes with the cocharacter
representatives. The map defined by \(w^{-1}\) is inverse to this map
because the normalizer carries cocharacter translations to cocharacter
translations.
