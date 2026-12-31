# Arithmetic flags from projected stable coordinates

This derived reduction of `ArithmeticFlagRows` uses the added coordinate in the
stable tensor decomposition of a label. It uses the ordinary and corrected
integrals in Arthur, *A stable trace formula I*, §8, (8.1)–(8.2), pp. 104–106. The finite
profile test is the criterion proved in `StableBranchProfiles`.

`PrincipalTest` records the principal arithmetic datum at a specified Levi.
Its subgroup is the full one and its semisimple element is the identity.
The model label corresponds to the trivial datum, and a single bijection of
bounded classes compares both the measured transfer on finite Hecke tests
and the ordinary integrals. `AtAdded` uses this test on a bounded extended
endoscopic index at the added place.
In the full group it requires an active target with no other branches. At a
proper Levi it uses a parametrization of the stable integrals by the
corrected recursion, the entry for the given coordinate and equality of its
profile with the target profile to depth one more than the target dimension.
The principal test there is needed only when the entry is active.

Given the singleton enlargement, `arithmetic_parameter` writes a parameter
as the image of a source index. In each Levi case `parameter_factors` recovers
the added coordinate. The principal test gives `OrdinaryAt` and the depth
inequality gives the relation of `byProfile` in the proper case.

For a distinguished block, `Distinguished.added` projects the stable label
using its tensor law. `arithmetic_residual` compares the product equation
for this projection with the equation for the parameter recovered from the
label. The source image at the distinguished datum is the label itself.
Injectivity of the product map identifies the two added coordinates. The
residual fibre equivalence then gives the same source index as the ordinary
parameter map. `arithmetic_flag` applies this argument in the auxiliary or
quasi-split ambient group, and `arithmetic_selected` evaluates it at the
index transported by the block change. These conclusions require the local
measurements, parameter and profile conditions of `ProjectedFlag` as inputs.
