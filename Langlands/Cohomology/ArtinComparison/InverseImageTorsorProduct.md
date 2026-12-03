# Classical inverse image of sections over a finite geometric torsor

For a scheme locally of finite type over `ℂ`, a commutative ring
`R : Type`, and a finite geometric torsor on its small étale site,
`isIso_inverseImageProductMap` proves
that the canonical product-sheaf comparison for classical inverse image
is an isomorphism for `ModuleCat.{0} R`-valued sheaves. The cover on the classical side is the image of the
actual étale torsor under `classicalSiteMap`.

Every ordinary point of the complex-point space lifts to that cover.
The translated graphs split sections on both sites. At the chosen lift,
the stalk of the product sheaf is the finite product of coefficient
stalks, and the canonical morphism on that product is the product of the
inverse-image stalk isomorphisms. The ordinary points jointly detect
isomorphisms of sheaves on local homeomorphisms, giving the result.
