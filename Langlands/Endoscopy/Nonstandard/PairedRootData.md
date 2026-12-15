# Rational isogenies of based root data

The source is C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, arXiv:2611.26750v1, §17.1, Definitions 17.1, 17.3 and 17.4 on p. 172, and §2.1, Definition 2.1 on p. 18 (`halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`). The namespace is `Langlands.Endoscopy.Nonstandard`.

## Lattices and lines

`BasedDatum` uses the same Mathlib `RootDatum` as `Langlands.GroupScheme.IsRootDatumOf`. It requires finite free abelian character and cocharacter lattices $X,Y$, a finite index type, reducedness and a `RootPairing.Base`. The datum includes the perfect integral pairing, the paired roots and coroots and the reflection laws. The support of the base selects both sets of simple vectors. `ratMap` sends $v$ to $1\otimes v$. `BasedDatum.pairing` extends the pairing to the rationalizations by casting its values to $\mathbb Q$ and extending linearly twice.

An `Isogeny A B` consists of rational linear equivalences $f:X_{B,\mathbb Q}\to X_{A,\mathbb Q}$ (`pull`) and $g:Y_{A,\mathbb Q}\to Y_{B,\mathbb Q}$ (`push`) satisfying $\langle f x,y\rangle_A=\langle x,g y\rangle_B$. The map $f$ identifies the sets of root lines and of simple root lines, and $g$ does the same for the coroots. `CarriesLines` compares sets of one-dimensional spans. Injectivity on lines follows from linear invertibility. There is no choice of sign, integral scaling or bijection of signed roots in this condition. `Isogeny.refl` uses identity maps.

## Simultaneous automorphisms

`Isogeny.out12` records the character test printed in Definition 17.3. A rational automorphism of the first character space must preserve its integral lattice, the roots and the simple roots as sets, and the three corresponding sets transported from the second space by $f$.

For reductive data with a central torus the subsequent assertion about transposes needs care. Take the same datum of $\mathrm{SL}_2\times\mathbb G_m$ twice and the identity isogeny. Use $X=Y=\mathbb Z^2$ with the dot pairing, simple root $(2,0)$ and simple coroot $(1,0)$. The integral involution $(x,z)\mapsto(x+z,-z)$ fixes both roots, hence passes the character test. Its transpose sends $(1,0)$ to $(1,1)$, outside the coroot set. This is a direct counterexample to automatic preservation for the literal character test, even for a finite action.

`Isogeny.ActsTogether` therefore works with two integral `RootPairing.Aut` elements. Each index permutation preserves the simple set. The rational character actions commute with $f$ and the cocharacter actions commute with $g$. Mathlib's `coweightEquiv` is contravariant, so its inverse gives the left action on cocharacters. `CommonAction` supplies homomorphisms from one finite group $\Gamma$ satisfying these conditions elementwise. This is the lattice action needed for simultaneously twisted pinned data. Realization by split groups, the common étale torsor and descent to quasisplit groups are outside this module.

`Isogeny.Out12Statement` is an internal statement for every such isogeny. Each compatible pair maps into `out12` by rationalizing the first character action, and this map on pairs is injective. The intended deduction uses preservation of the two bases and the intertwining of $f$ for membership. Invertibility of $f$ determines the second rational action from the first. Rationalization embeds free lattices, and `RootPairing.Equiv.weightHom_injective` gives uniqueness from the integral character action. The module states this comparison without proving it or asserting surjectivity.

## Residue characteristic

For a prime $p$, `Isogeny.LatticeCompatible` compares the $\mathbb Z_p$-spans of $1\otimes f(1\otimes X_B)$ and $1\otimes(1\otimes X_A)$ inside $\mathbb Q_p\otimes_{\mathbb Q} X_{A,\mathbb Q}$. These are the transported and original $\mathbb Z_p$-lattices by freeness. Equality expresses the isomorphism in Definition 17.4 at one residue characteristic.

For a supplied finite action, `GroupGoodAt` tests that $p$ does not divide the product of the Weyl group order and the order of the image on characters. `CommonAction.GoodAt` combines the lattice condition with this test for each datum. The image order implements the monodromy version (2′) on p. 18 for a smooth curve or local equicharacteristic trait when the actions represent the actual torus monodromies. The code does not identify an abstract action with geometric monodromy or supply splitting torsors over a general base. A base with several residue characteristics requires the corresponding pointwise checks.
