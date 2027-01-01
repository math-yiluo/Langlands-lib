# Integral inverse translates of a Kostant point

`Langlands.Ngo.KostantIntegralOrbitStatement` concerns a pinned reductive
Lie orbit with a specified Kostant realization in good characteristic.
An integral parameter $a$ restricts to the characteristic of the marked
point over $F$. Let $L/F$ be a valued extension. Identify the spectrum of
the integer ring of $L$ with the power series disc over an algebraically
closed extension $Ω/k$. The composite $r$ to the original integer scheme
must respect the given $k$-structure.

Suppose the **full** twisted discriminant of the pullback of $a$ along $r$
has order at most one. The inequality is in the extended naturals, so the
zero series is excluded. Then `HasIntegralOrbit` holds over $L$. For every
coefficient group point $g$ whose inverse translate of the marked point is
integral, there is an integral group point $b$ with the same inverse
translate. Integrality on both sides uses the specified ambient model.

This is an internal step toward the small-discriminant torsor calculation
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.5.8.
It connects geometric disc conjugacy to the Lie integrality test used for
counting. The identification of the integer scheme and the order bound
are hypotheses. No choice of uniformizer for a general valued extension
is asserted.
