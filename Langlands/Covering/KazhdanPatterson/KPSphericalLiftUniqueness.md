# Spherical spectra of linear targets of a KP character lift

`IsKPCharacterLift.spherical_spectrum_eq` compares two linear targets of
the same covered representation for the same splitting data and faithful
coefficient character. The local field $E$ has characteristic zero. The
pairing is the Hilbert norm residue pairing or its inverse, the cocycle has
the specified untwisted torus restriction, and the degree $n$ is nonzero,
with the primitive root and exponent hypotheses of `kpSplit_finsum_star`.
The linear targets pull back along a bicontinuous field isomorphism
$F\simeq E$ to representations equivalent to spherical automorphic objects
over the $p$-adic field $F$. The result identifies their Satake parameters.
It requires neither genericity nor square integrability of the linear targets.

## Split power fibres

The internal definition `kpSplitDiscriminantSum` collects the weights on the
right of the character identity after applying `kpSplit_finsum_star`. For a
diagonal tuple $d$ it sums `kpWeylDiscriminantFactor` on
$\operatorname{diag}(z_i d_i)$ over independent $n$-th roots of unity $z_i$.
If the entries of $d^n$ are distinct, then every twisted tuple has distinct
entries, since its $n$-th power is still $d^n$. Thus the finite nonempty
sum is positive by `kpWeylDiscriminantFactor_pos`.

The lemma `IsKPCharacterLift.split_constant` specializes the defining
identity to this diagonal. It assumes every given linear character value on
a diagonal in the fibre equals a common $b_0$. The star ratios disappear
by `kpSplit_finsum_star`, so the sum factors as `kpSplitDiscriminantSum`
times $b_0$.

## Passage to strict weights

Choose $d$ to be the image of the uniformizer powers for a strictly
decreasing integer tuple $\nu$. Equality of $n$-th powers implies equality
of orders, since taking powers multiplies orders by $n$. Thus $d^n$ has
distinct entries. Every diagonal tuple in the fibre pulls back to one of
orders $\nu$. `HasCharacterValue.comp_equiv` and
`hasCharacterValue_iff_of_equivariant` transport its character value to
the spherical object. The theorem `kp_spherical_character` then supplies
the constant $b_0$ as `kpSphericalChamberTrace` at $\nu$.

The two covered character values coincide by uniqueness. Cancel the nonzero
lift constant and the positive discriminant sum in the two identities. This
gives equal chamber traces at every such $\nu$, and
`kp_spherical_spectrum_eq_of_chamberTrace` gives equal Satake parameters.
