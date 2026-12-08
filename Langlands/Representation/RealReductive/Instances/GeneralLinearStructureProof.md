# Structure of the general linear and signature unitary groups

`Langlands.RealReductive.generalLinearStructure` proves
`Langlands.RealReductive.GeneralLinearStructureStatement` for every matrix size `n`
and every signature parameter `p`. The real and complex general linear groups
share a proof over Mathlib's `RCLike` fields, with the complex matrices regarded
as a real algebra.

## General linear groups

`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self` gives the fixed
subgroup condition. Substituting the transpose over `ℝ` and the conjugate
transpose over `ℂ` gives the two asserted matrix equalities. The Lie algebra is
all matrices because `expUnit` supplies a unit for each matrix exponential and
`toUnits` is the identity.

For the split component, a central matrix commutes with the off-diagonal matrix
units. `Matrix.mem_range_scalar_of_commute_single` makes it scalar, and
self-adjointness says that its scalar coefficient is fixed by conjugation.
Evaluating a diagonal entry identifies the coefficient as real when there is an
index. In size zero the matrix space is a subsingleton. The real algebra map
commutes with the exponential, so the exponential of `t • 1` is `Real.exp t • 1`.
Every positive scalar occurs by taking its real logarithm.

For the zero group, the norm of the determinant gives a continuous
homomorphism into `ℝˣ`. The defining character condition forces this norm to
be one. Conversely, in positive size, a matrix `g` of determinant norm one has
the determinant of a diagonal matrix `k` whose entries are `det g` at the
chosen index and `1` elsewhere. That matrix belongs to the Cartan fixed subgroup
because each diagonal entry has norm one. The determinant of `g * k⁻¹` is one,
so `Langlands.CentralSimple.Landherr.mem_commutator_of_det_eq_one` puts it in
the commutator subgroup. Every character into `ℝˣ` therefore takes the same
value on `g` as on `k`. For a continuous character `χ`, the function `|χ|`
attains its maximum at some `k₀` on the compact Cartan fixed subgroup. Comparing
`|χ(x * k₀)|` with `|χ(k₀)|` gives `|χ(x)| ≤ 1` on the subgroup. Applying that
inequality to the inverse gives equality. In size zero the group is trivial,
so its sole element belongs to the zero group.

## Signature unitary groups

For the involution `X ↦ J X* J`, the self-adjoint signature matrix `J` squares to
one and defines an element of the unitary group. The formula in
`signatureFormGroup_cartan_val` identifies the Cartan involution with conjugation
by this element. If `X ∈ 𝔭`, then `X† = X`. The involution commutes with the
exponential, which gives `θ(exp X) = (exp X)⁻¹`. Every character is invariant
under conjugation, so its value on `exp X` equals its own inverse. The Cartan
decomposition writes every group element as `k exp X`. The same compactness
argument gives `|χ(k)| = 1`, so the square of `χ` is trivial on the whole group.
The signature-form argument applies to both `unitaryGroup n p` and the Clozel
real-place carrier, including size zero and definite signatures.

## Sources

- N. R. Wallach, *Real Reductive Groups I* (1988),
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
  Examples 2.1.2 (1), (3), and (7), printed pp. 42–43, give the groups.
  Lemma 2.1.5, printed p. 44, gives the Cartan decomposition. Sections
  2.2.1–2.2.2 and Examples 2.2.3, printed pp. 48–49, give the split component
  and zero-group definitions and identifications.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000),
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
  Section 0.1.6, printed p. 2, describes the zero group as the common kernel
  of the absolute values of the continuous real characters and records that
  it contains the derived group and compact subgroups.
