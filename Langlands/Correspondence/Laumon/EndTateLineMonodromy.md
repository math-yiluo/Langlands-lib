# The monodromy of the Tate line on the punctured end

The module `Langlands.Correspondence.Laumon.EndTateLineMonodromy` describes the
monodromy of the arithmetic Tate line \(\overline{\mathbf Q}_\ell(1)\) on the
punctured end trait, `localFourierEndTateLine` (module
[`LocalFourierInverse`](LocalFourierInverse.md)). Its stalk is a line. The
Galois group of the end field acts on that line through its action on the
constants. So the monodromy is multiplication by a character, and the character
is trivial on the image of the wild inertia of the completion \(k((t))\).

## Origin

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), twists by
\(\overline{\mathbf Q}_\ell(1)\) on a henselian trait over \(k\) in the
quasi-inverse \(a^*\mathcal F(-)(1)\) of Théorème (2.4.3)(i)c), p. 163, and in
the composition isomorphism (2.5.6), p. 169. The facts proved in this module
are derived from the construction of the Tate line. It is pulled back from
\(\operatorname{Spec}k\), so its monodromy has rank one and is a character
that factors through the action on the constants. In particular the character
is trivial on the image of the wild inertia of \(k((t))\). This triviality is
what allows the twist to be removed when the slope decomposition and Swan
conductor of (2.1.2.4)–(2.1.2.5), p. 152, are computed for a twisted sheaf.

## Declarations

In the namespace `Langlands.Henniart.Laumon`.

On the spectrum of a field \(K\) over a field \(k\) in which \(\ell\) is
invertible, with a separable closure \(\Omega\) of \(K\):

- `fieldTateLine ℓ f d`, for \(f\colon\operatorname{Spec}K\to\operatorname{Spec}k\),
  is the lisse sheaf of the Tate twist `ProEtale.tateTwist (Spec K) ℓ d`. It is
  lisse because the Tate twist is locally free (`ProEtale.isLocallyFree_tateTwist`).
- `fieldMonodromyRepresentation_rank_eq`: the rank of the monodromy
  representation `fieldMonodromyRepresentation ℓ K Ω G` of a lisse sheaf `G` is
  the dimension of its geometric stalk at `fieldGeometricPoint K Ω`.
- `finrank_geometricStalkFunctor_tateTwist`: the stalk of the Tate twist at a
  geometric point with values in an algebraically closed field is a line.
- `fieldTateLine_rank`: the monodromy of `fieldTateLine ℓ f d` has rank one.

On the punctured end trait over a field \(k\) of characteristic different
from \(\ell\), with end field \(K=\) `endField k` and separable closure
`endGenericClosure k`:

- `endFieldConstantHom k` is the inclusion of the constants
  \(k\to\) `endRing k` \(\to K\). `baseTateLine k ℓ` is the Tate line
  \(\overline{\mathbf Q}_\ell(1)\) on \(\operatorname{Spec}k\).
- `localFourierEndTateLineIso k ℓ e`: the Tate line of the punctured end is the
  inverse image of `baseTateLine k ℓ` along
  `Spec.map (CommRingCat.ofHom (endFieldConstantHom k))`.
- `fieldMonodromy_iso`: if an automorphism acts trivially on the stalk of a
  lisse sheaf `H`, it acts trivially on the stalk of every lisse sheaf
  isomorphic to `H`.
- `endConstants_algebraMap`: the two embeddings of \(k\) into
  `endGenericClosure k` agree, namely \(k\to\) `endConstants k` \(\to\)
  `endGenericClosure k` and \(k\to K\to\) `endGenericClosure k`, where the
  map \(k\to K\) is `endFieldConstantHom k`. This is a definitional equality.

Assume further that \(k\) is finite.

- `localFourierEndTateLine_monodromy_of_constantsGalois_eq_one`: an element
  \(\tau\) of \(\operatorname{Gal}(\text{endGenericClosure }k/K)\) whose
  restriction `constantsGalois k τ` to the constants is trivial acts trivially
  on the stalk of the Tate line.
- `localFourierEndTateLine_rank`: the monodromy of the Tate line has rank one.
  This statement does not need \(k\) finite.
- `exists_localFourierEndTateLine_character`: there is a character
  \(\chi\colon\operatorname{Gal}(\text{endGenericClosure }k/K)\to
  \overline{\mathbf Q}_\ell^\times\) such that every \(g\) acts on the stalk
  of the Tate line by multiplication by \(\chi(g)\). Also
  \(\chi(\text{completionRestriction }k\ h)=1\) for every \(h\) in the wild
  inertia group `localWildInertia` of \(k((t))\).

## Proofs

The rank of the monodromy representation is by definition the dimension of
the geometric stalk, so `fieldMonodromyRepresentation_rank_eq` holds by `rfl`.
For the stalk of the Tate twist, `upperStarTateTwistIsoUnitOfIsSepClosed`
(module [`CohomologySheafTensorFlat`](CohomologySheafTensorFlat.md)) identifies
its pullback to an algebraically closed point with the unit. Then
`ProEtale.finrank_geometricStalkFunctor_inverse_obj_comp_of_iso_regular`
(module [`FourierKernelLine`](FourierKernelLine.md)) gives dimension one.

The isomorphism `localFourierEndTateLineIso` is the composite of the inverse of
`ProEtale.upperStarTateTwistIso` (the Tate twist is compatible with inverse
image) and `ProEtale.upperStarCondensedModInverseIso` (inverse image commutes
with the passage from condensed modules to \(\ell\)-adic sheaves).

`fieldMonodromy_iso` applies the naturality of the universal monodromy
(`ProEtale.LisseMonodromy.rep_naturality`) to the isomorphism and uses that its
stalk map is injective.

For the triviality on automorphisms fixing the constants, the stalk of the
pulled-back Tate line is compared with the stalk of `baseTateLine k ℓ` by
`fieldMonodromyPullback` (module
[`FieldMonodromyPullback`](FieldMonodromyPullback.md)). The map of fields is
`endFieldConstantHom k`. The map of separable closures is the inclusion of
`endConstants k` into `endGenericClosure k`. Here `endConstants k` is the
algebraic closure of \(k\) inside `endGenericClosure k`; for finite \(k\) it
is a separable closure of \(k\) (`isSepClosure_endConstants`), and it is the
separable closure over which the stalk of `baseTateLine k ℓ` is taken. In
general it is larger than the image of \(k\). The two embeddings of \(k\)
into `endGenericClosure k` agree (`endConstants_algebraMap`), which is the
compatibility the comparison requires. By
`fieldMonodromyPullback_commutes`, applied to \(\sigma=\) `constantsGalois k τ`
and \(\tau\) (`constantsGalois_apply`), the action of \(\tau\) on the pulled-back
stalk is the action of \(\sigma=1\) on the stalk over \(k\), which is the
identity. This is then transported to the Tate line of the end by
`fieldMonodromy_iso`.

For the character, \(\chi\) is the determinant character
`FiniteRepresentation.determinantCharacter` of the monodromy representation
(module `Langlands.Weil.Representation.Determinant`). On a representation of
rank one each element acts by its determinant
(`FiniteRepresentation.representation_apply_eq_determinantCharacter_smul`,
module [`TensorLineMonodromy`](TensorLineMonodromy.md)). For \(h\) in the
wild inertia of \(k((t))\), \(h\) lies in the absolute inertia
(`localWildInertia_le_absoluteInertia`). The first part of
`henselianCompletionRamification` states that the image of absolute inertia
under `completionRestriction k` is the group fixing `endUnramifiedField k`.
So `constantsGalois_eq_one_iff` gives `constantsGalois k (completionRestriction k h) = 1`.
Hence `completionRestriction k h` fixes a nonzero vector of the stalk, and
\(\chi(\text{completionRestriction }k\ h)=1\).
