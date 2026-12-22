# The adjoint representation on the adjoint quotient is finite

This module proves, over an arbitrary field `k` and in every characteristic,
that the adjoint representation `Ad : G → GL_d` of a connected reductive group
`G` factors through its adjoint quotient `q : G → A = G/Z` by a finite
morphism `A → GL_d`. In characteristic zero the kernel of `Ad` is the centre
`Z` and the factored map has trivial kernel; in positive characteristic the
kernel of `Ad` can be strictly larger than `Z`, and the module shows that the
excess is finite.

## Declarations

Throughout, `c : Lie.FiniteCoordinates G d` is a choice of finite coordinates
on the Lie algebra and `Lie.adjointRepresentation c` is `Ad` in these
coordinates.

- `Lie.adjointRepresentation_center_affinePoint`: an affine point of `G` in the
  full scheme-theoretic centre `center G` acts trivially under `Ad`. The proof
  compares matrices through `GeneralLinear.affinePointsEquiv`, writes the
  adjoint action on a Lie algebra vector `X` as conjugation
  `g X g⁻¹` (`Lie.adjointRepresentation_affineAction`, `Lie.adjoint_val`) and
  uses that a central point commutes with `X`.
- `Lie.center_le_range_kernelι_adjointRepresentation`: `center G` lies in the
  full scheme-theoretic kernel of `Ad`. A point over an arbitrary test scheme
  is checked on an affine open cover, where the previous lemma applies.
- `Lie.killsCenter_adjointRepresentation`: the same fact in the form
  `KillsCenter (Lie.adjointRepresentation c)` used by the universal property
  of adjoint quotients.

The first two declarations state the same facts as the private lemmas
`central_affine` and `central_kernel` of the module
`Langlands.Endoscopy.Weighted.HyperspecialExponential.Kernel` and prove them by
the same argument, so that they can be used outside that module. Their only
hypotheses are `[Field k]` and `[IsAffineHom G.X.hom]`.

For an adjoint quotient `hq : IsAdjointQuotient q` with `q : G ⟶ A`:

- `IsAdjointQuotient.adjointDesc hq c : A ⟶ GL_d` is the descent
  `hq.desc (Lie.adjointRepresentation c) _` of `Ad` along `q`, and
  `IsAdjointQuotient.comp_adjointDesc` records `q ≫ adjointDesc = Ad`.
- `IsAdjointQuotient.isUnipotent_kernel_adjointDesc`: the full kernel of
  `adjointDesc` is unipotent.
- `IsAdjointQuotient.isFinite_kernel_adjointDesc`: the full kernel of
  `adjointDesc` is finite over `k`.
- `IsAdjointQuotient.isFinite_adjointDesc`: the underlying scheme morphism of
  `adjointDesc` is finite.

## Proofs

**Unipotent kernel.** `Lie.smoothAdjointKernelCenterQuotient` (the Library's
proof of `Lie.SmoothAdjointKernelCenterQuotientStatement`) supplies a flat,
surjective, locally finitely presented group morphism `p : ker(Ad) → Q` whose
kernel is the pullback of `center G` to `ker(Ad)`, with `Q` unipotent. The
morphism `FactoredKernel.map` gives `r : ker(Ad) → ker(adjointDesc)`, the map
induced by `q` on kernels; it is a base change of `q` along
`ker(adjointDesc) → A` (`FactoredKernel.isPullback_scheme`), hence flat and
surjective because `q` is. The kernel of `p` is killed by `r`, since a point
of `ker(Ad)` lying in `center G` maps to `1` in `A`
(`IsAdjointQuotient.mem_center_iff_comp_eq_one`). Fppf descent of
homomorphisms (`FppfHomDescent.hom`, `FppfHomDescent.fac`) produces
`s : Q → ker(adjointDesc)` with `p ≫ s = r`. As `r` is flat and surjective,
its underlying morphism is an epimorphism, hence so is that of `s`, and
`IsUnipotent.of_epi` carries unipotence from `Q` to `ker(adjointDesc)`.

**Finite kernel.** The adjoint group `A` is connected reductive
(`hq.isAdjoint.isSemisimple.isConnectedReductive`), hence smooth and affine,
and `IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid` gives a closed
faithful matrix representation `σ` of `A`. The kernel of `adjointDesc` is a
closed (`kernelι_isClosedImmersion`) normal
(`HopfPrimitive.isNormal_range_kernelι`) subgroup of `A`; being unipotent,
every point of it acts in `σ` by a matrix `M` with `(M - 1)^N = 0` for one `N`
(`MatrixRepresentation.pointMatrix_sub_one_pow_eq_zero_of_isUnipotent`).
`IsConnectedReductive.isFinite_of_normal_of_unipotentPointMatrices` then shows
that this kernel is finite.

**Finite morphism.** `isFinite_hom_of_finite_kernel` applies to the
homomorphism `adjointDesc` from the smooth connected affine group `A` to the
smooth affine group `GL_d` (`GeneralLinear.isAffineHom_groupScheme`,
`GeneralLinear.smoothStatement`) with finite kernel.

## Mathematical origin

The unipotence of `ker(Ad)/Z` for a smooth connected affine group is Milne,
*Algebraic Groups* (2022 corrected reprint, source
`milne-2022-algebraic-groups`), Proposition 14.23, printed p. 285. For
reductive `G` the image of `ker(Ad)` in `G/Z` is a unipotent normal subgroup,
and a connected reductive group has no nontrivial smooth connected unipotent
normal subgroup, so this image is finite. A homomorphism of algebraic groups
with finite kernel is a finite morphism. These are the steps implemented
above.
