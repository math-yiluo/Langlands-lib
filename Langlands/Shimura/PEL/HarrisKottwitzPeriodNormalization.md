# The period form and the prime-local multiplier

`CrystalPeriod.wittMultiplier` sends the unit part of the virtual multiplier from the prime-local integers through the completion into the Witt ring. In the Witt fraction field it agrees with the rational scalar and is fixed by Frobenius.

Suppose a period endomorphism pulls the polarization back to its multiple by \(p^r u\), where \(r>0\) and \(u\) is a prime-local unit. Given a Weil duality identification and a coefficient field equal to the fixed field of \(\sigma^r\), `normalizedPeriodForm` constructs a descended form and the corresponding one-step factor. It uses `periodUnit_spec` over the algebraically closed residue field to choose a Witt unit \(d\) with \(u\sigma^r(d)=d\). The Frobenius and similitude identities for the frame operator then give `nonempty_fixedForm`. The ratio \(d/\sigma(d)\) descends by `exists_step_factor`, and its product with \(p\) is nonzero as seen in the Witt fraction field.
