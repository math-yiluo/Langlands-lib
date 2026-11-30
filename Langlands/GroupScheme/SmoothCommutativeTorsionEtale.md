# Étale torsion of a smooth commutative group scheme

`torsion_etale_of_smooth_commGroupScheme` applies the chart argument of
`Langlands.AbelianScheme.TorsionFiniteEtale` to an actual smooth commutative
group scheme. For a natural number `n` that is a unit of the base's global
functions, its actual scheme-theoretic `n`-torsion kernel is étale over the
base. This is the conclusion on kernels of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §7.3, immediately after Lemma 2, printed p. 179
(PDF p. 186), `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.

The identity section is locally of finite presentation, since its composite
with the smooth, hence locally finitely presented, structure morphism is the
identity of the base. The kernel square exhibits the inclusion of the
torsion kernel as a base change of the identity section along
multiplication by `n`, so this inclusion is locally of finite presentation,
and so is the kernel over the base. Global finite presentation is neither
claimed nor needed: an identity section need not be quasi-compact. The selected affine
charts contain the kernel point, its image in the group and the image under
the identity section. On these charts `TorsionChart.formallyEtale` supplies
unique lifting along square-zero thickenings, using smoothness of the group
and invertibility of `n`. Local finite presentation on the kernel chart
then gives étaleness.
