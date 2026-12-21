# Ordinary Hecke tests in the adelic test space

`AdelicHeckeTestStatement` compares the left chart of
[`Global.HeckeData`](../Global/Hecke.md) with
[`AdelicTwist.Test`](AdelicCharacter.md). Assume the Hecke automorphism
is the identity and the compact subgroups at infinity coincide. The
second test space depends only on the group and this compact subgroup.
No assertion about the twisting operator of a representation is needed.

* Every genuinely compactly supported function in `H.space` defines a
  test. This implication allows arbitrary central data.
* For \(H.X=\{1\}\), membership in `H.space` is equivalent to being the
  underlying function of an adelic test.
* With the same trivial central subgroup, on functions satisfying
  [`IsUnitOff L V`](AdelicUnitTest.md) this equivalence also holds with
  `H.atLevel L V`. The omitted factors are the unscaled characteristic
  functions of the compact opens.

This is a comparison of the two Library definitions used for the
compact-finite tests of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. II, X.5.3–4, pp. 1207–1213. It concerns the
full adelic test function. Restriction to a height slice and additional
local symmetries are separate conditions.
