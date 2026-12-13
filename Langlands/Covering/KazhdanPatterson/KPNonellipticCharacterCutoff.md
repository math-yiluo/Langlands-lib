# Restriction of the window pairing to the elliptic locus

`kpNonellipticCharacterCutoff` restricts a character to elements projecting
to the regular semisimple nonelliptic locus and extends by zero. The locus is
stable under conjugation and under multiplication by the kernel. Uniqueness of
character values therefore gives conjugation invariance and genuineness for
this cutoff when the representation is genuine.

`integral_kpEllipticCharacterCutoff_eq_full` assumes that the full pairing
with the windowed anti-genuine function is integrable and that the function
has zero orbital integrals at good regular nonelliptic elements. The elliptic
character may be supplied separately. By uniqueness it agrees on the regular
elliptic locus with the full character. The locus is open, so restriction
preserves integrability. By `ae_regularSemisimple_projection` the difference
between the full and elliptic pairings agrees almost everywhere with the
nonelliptic pairing. The latter is thus integrable, and its integral is zero
by `integral_kpNonellipticWindow_eq_zero`. Subtracting the integrals proves
the claimed equality.
