# Joint compact and basis assertions for integral GL

`generalLinearIntegralJointBasis` proves
`GeneralLinearIntegralJointBasisStatement`, the integral \(GL_N\)
specialization of Renard V.5.1 and V.5.2, printed pp. 122–123 /
PDF pp. 128–129 in the French edition of 9 July 2026. It holds for
every nonarchimedean local field `F` and every matrix size `N`.

## Proof

The integral special-vertex theorem `generalLinearIntegralSpecialVertex`
supplies a valid building assignment whose data for \(GL_N\) are based
at the actual diagonal torus (the equality of the torus with the split
torus on `ULift (Fin N)` and the `HEq` of its inclusion with
`GeneralLinear.diagonalTorus`), and a special vertex `x` whose special
compact subgroup equals the standard integral subgroup `K₀`. The
proof uses this one assignment and this one vertex for every generic
cocharacter `ν`.

At the fixed vertex, `availableSimultaneousStandardBasis` gives the
special compact properties, the inherited Levi compacts and the
simultaneous standard basis; the ambient Iwasawa product family comes
from `Iwasawa.availableIwasawa`; and
`validSpecialCompactRenardCartanComparison` gives the represented
Cartan comparison together with its standard Levi compatibility.
Rewriting the special compact subgroup at `x` to `K₀` in the special
compact properties, the Iwasawa product family and the basis puts them
in the form of the statement; the Cartan comparison and its Levi
compatibility are stated at the vertex `x` itself and are used as they
are.

The two uniformizer-section bijections onto the double cosets of `K₀`
and of the Levi preimages of `K₀` come from `generalLinearIntegralCartan`
and `generalLinearIntegralLeviCartan`. These are stated for the
diagonal torus itself; the private lemma
`integralCartan_of_diagonalTorus` transports them to the torus of the
assignment by substituting the torus equality and the equality of the
inclusions.

For a set `J` of simple relative roots, `availableSpecialLeviCompact`
gives an assignment for the standard Levi `M_J`, based at the same torus
with inclusion `Standard.leviTorusHom`, and a special vertex of its
apartment whose special compact subgroup is
`specialCompactLeviSubgroup ν J x`, the preimage in `M_J(F)` of the
ambient special compact subgroup. `Iwasawa.availableIwasawa` for the
Levi assignment gives its Iwasawa product family, which
`parabolicPointProductFamily_of_heq` transports to `Standard.leviTorusHom`.
Unfolding `specialCompactLeviSubgroup` and rewriting the ambient special
compact subgroup to `K₀` identifies the Levi compact with the preimage
of the same integral subgroup `K₀`, as the statement requires.

The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
