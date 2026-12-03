# The Plancherel formula on a realized Schwartz space for `GL_n`

`RationalSourceFourierData.PlancherelStatement` fixes a single set of
source-normalized data `s`. The synthesis `κ` is the weighted synthesis
`GlobalSynthesis.invariantSynthesis` from the invariant smooth finite-support
families to `s.SchwartzSpace`. The proposition collects the following assertions.

- `κ` is bijective and takes the spectral Hermitian form
  `GlobalForm.invariantGlobalForm` to the integral pairing against the
  ambient Haar measure of mass one on `s.compact`.
- The actual Fourier family of `κ ψ` equals `ψ` in the full product.
- `FourierInversionStatement` gives every Schwartz function `f` an
  invariant smooth finite-support Fourier lift and reconstructs `f` by
  applying `κ` to that lift.
- `CharacterInversionStatement` gives the pointwise formula VIII.1 (3)
  for every choice of representatives of the association classes and every
  selection of inducing objects, with integrable orbit integrands and
  finitely many contributing classes.
- `AllLeviOrbitFiniteness` gives VIII.1.2 for every closed model of every
  semistandard Levi. For each compact open subgroup `H` of the ambient
  group the set `rationalSemistandardThetaFixed` of semistandard indices
  with nonzero induced `H`-fixed vectors is finite.

`GeneralLinearSourcePlancherelRealizationStatement` quantifies over each
nonarchimedean local field `F`, every `n`, and each reference cocharacter
`ν` of the split torus with strictly decreasing coordinates. It asserts the
existence of data `s` on `GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)`.
The torus, its inclusion and the cocharacter are the given diagonal data.
The compact is the standard integral subgroup `GL_n(𝒪_F)` and satisfies
`WeakExpansion.IsSpecialVertexCompact`. In `s`, a closed matrix
representation of positive dimension defines the height, the compact lies
in its integral height subgroup, and the Levi quotient Haar measures give
mass one to the images of their compact traces. The compact pictures and
all the orbit packet data use this compact. The statement asserts
`s.PlancherelStatement` and
`RationalLocalDiscreteSeriesOrbitFinitenessStatement` for the ambient group
itself, with every split component, quotient Haar measure and compact open
level. The field and representation-carrier universes are independent.

`GeneralLinearSourcePlancherelRealizationReductionStatement` takes
`GeneralLinearSourcePlancherelStatement` and the general
`RationalDiscreteSeriesOrbitFinitenessStatement` as premises. The former
supplies the synthesis and inversion assertions at compatible data for
the integral compact. The realization also requires furnishing such data
and applying the assertions on that same Schwartz space. The latter
premise supplies compact-open orbit finiteness on the group and on the
semistandard Levi models, as used in Remark VIII.1.3.

## Origin and source

The realization combines Waldspurger's theorems at the special-point compact
and the measures of I.1, with the Schwartz membership in Proposition VI.3.1.
The two parts of Theorem VII.2.5 supply the pairing and inverse-on-image
identities. Theorem VIII.1.1 and VIII.1 (1)–(3) give surjectivity and the two
inversion formulas. Theorem VIII.1.2 and Remark VIII.1.3 give the orbit and
fixed-level finiteness assertions. For the diagonal torus of `GL_n`, the
compact in this realization is `GL_n(𝒪_F)`.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333.
Literature ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
I.1, printed p. 240, VI.3.1, printed p. 302, and VII.2.5 and VIII.1,
printed pp. 320–321. [DOI](https://doi.org/10.1017/S1474748003000082)
