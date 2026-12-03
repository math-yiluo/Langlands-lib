# Null fibres of the unramified spectrum on an interval centre space

For unramified interval blocks with fixed nonzero Satake parameters, an
imaginary determinant parameter `s i` multiplies each parameter of block
`i` by `exp(-log(q) * s i * I)`, where `q > 1` is the residue cardinality.
`intervalUnramifiedSpectrum` is the multiset of all these translated
parameters, with the fixed segment shifts already included in the input
parameters.

When there are at least two intervals, the rank-weighted centre space has
positive dimension. Choose a nonzero vector in it, then choose a coordinate
where that vector is nonzero. The phase of any Satake parameter from that
interval varies by a nonzero real linear form on the centre space. If the
full Satake multiset is a fixed multiset, this one parameter must lie in
its finite set of values. The exponential has countable fibres and
multiplication by a nonzero constant is injective, so the possible real
phase values form a countable set. Each corresponding fibre of the real
linear form is a proper affine hyperplane, of Haar measure zero.

The result applies to a field of vectors whose nonzero part is supported
on one joint Satake multiset. The field vanishes almost everywhere on any
centre space with at least two intervals. This gives a measure-theoretic
criterion for the discrete extraction used in Mœglin–Waldspurger §II.3,
where the parameter contribution to the discrete spectrum comes from a
one-point space. The statement takes the field and the condition on its
support as inputs. For actual induced representations the unramified
parameter multiset is the concatenation of the parameter multisets of
the determinant-twisted blocks.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section II.3, pp. 647–649 (PDF pp. 44–46), the unramified interval images,
the direct integral over `Z(p)` and the one-point discrete contribution.
