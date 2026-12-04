# Sections of the rational Harris Betti sheaf

The Library module `Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`
defines the rational Betti local system `cmHarrisLocalSystem D C ρ U` on
`Sh_U(ℂ) = cmHarrisComplexPoints D C U`, attached to an algebraic
representation `ρ` on a `K`-vector space `W`. It is the sheafification of the
presheaf `cmHarrisLocalSystemPresheaf D C ρ U`. Over an open `O`, that
presheaf consists of the locally constant functions `f` on the preimage of
`O` in `C.Domain × G(A^∞)` that satisfy
`f (γ x, γ g k) = ρ(γ) (f (x, g))` for rational similitudes `γ` and `k` in the
compact level. This is the local system attached to `ρ` in Kottwitz,
*On the λ-adic Representations Associated to Some Simple Shimura Varieties*,
Invent. Math. 108 (1992), p. 655.

`cmHarrisLocalSystemPresheaf_isSheaf` proves that this presheaf is already a
sheaf, using unique gluing. Given a compatible family on a cover `O i`, the
glued function takes at a point the value of the section on a chosen member
containing its image. Compatibility on pairwise intersections makes this
independent of the choice. The glued function is locally constant because
each preimage of `O i` is open in the preimage of the union. Two points
related by a similitude and a level element have the same image in
`Sh_U(ℂ)` (`LevelSpace.mk_eq_mk`). They therefore lie over the same covering
open, where the equivariance of that section applies.

`cmHarrisLocalSystemPresheafIso` is the isomorphism
`(cmHarrisLocalSystem D C ρ U).obj ≅ cmHarrisLocalSystemPresheaf D C ρ U`,
the inverse of the sheafification isomorphism `isoSheafify`. So the sections of
the Betti sheaf over `O` are exactly these equivariant locally constant
functions, with restriction of functions.
