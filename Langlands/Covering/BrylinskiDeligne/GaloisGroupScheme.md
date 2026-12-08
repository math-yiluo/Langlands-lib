# The absolute Galois group of a p-adic field as an affine group scheme

The module `Langlands.Covering.BrylinskiDeligne.GaloisGroupScheme` defines, for a \(p\)-adic
field \(F\) and a field \(k\), the commutative Hopf \(k\)-algebra
\(\mathcal{O}(\Gamma_F)_k\) of locally constant functions on the absolute Galois group
\(\Gamma_F\) with values in \(k\), and the affine group scheme `galoisGroupScheme F k` over
\(k\) that it represents. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne`.

## Conventions

\(p\) is a prime (`[Fact p.Prime]`), `F : PadicField.{u} p` a \(p\)-adic field with underlying
field `F.Carrier`, and `k : Type u` a field. The absolute Galois group is Mathlib's
`Field.absoluteGaloisGroup F.Carrier`, the group of automorphisms of `AlgebraicClosure F.Carrier`
over `F.Carrier` with the Krull topology. The Hopf algebra structure on
`LocallyConstant Γ k` is the instance `LocallyConstantHopf.instHopfAlgebra` of
`Langlands.RingTheory.HopfAlgebra.LocallyConstant`: comultiplication
\([\Delta f](\gamma_1, \gamma_2) = f(\gamma_1 \gamma_2)\), counit \(f \mapsto f(1)\), antipode
\(f \mapsto f \circ \mathrm{inv}\).

## Declarations

- `absoluteGaloisGroup_totallyDisconnectedSpace K`: for every field `K`, the absolute Galois
  group `Field.absoluteGaloisGroup K` is totally disconnected (a global instance).
- `absoluteGaloisGroup_compactSpace F`: for a \(p\)-adic field \(F\), the absolute Galois group
  `Field.absoluteGaloisGroup F.Carrier` is compact (a global instance).
- `galoisCoordinateHopf F k : CommHopfAlgCat (CommRingCat.of k)` (an abbreviation):
  `LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k` with the Hopf algebra structure
  above, as an object of the category of commutative Hopf \(k\)-algebras.
- `galoisGroupScheme F k : GroupScheme (Spec (CommRingCat.of k))`: the image of
  `galoisCoordinateHopf F k` under Mathlib's functor `hopfSpec` from commutative Hopf algebras
  (opposite category) to group objects over `Spec k`.

## Proofs

- Total disconnectedness: `Field.absoluteGaloisGroup K` is by definition the Galois group
  `Gal(AlgebraicClosure K/K)`. Mathlib's Krull topology on the Galois group of an integral
  extension is totally separated (`Mathlib/FieldTheory/KrullTopology.lean`), hence totally
  disconnected; the instance is found by `inferInstanceAs`.
- Compactness: a \(p\)-adic field has characteristic zero (`Algebra.charZero_of_charZero` from
  `Padic p`), so it is perfect and its algebraic closure is a Galois extension. Mathlib's
  instance `CompactSpace Gal(K/k)` for a Galois extension (`Mathlib/FieldTheory/Galois/Profinite.lean`)
  then applies to `Gal(AlgebraicClosure F.Carrier/F.Carrier)` (`inferInstanceAs`).
- The two definitions only package the Hopf algebra of
  `Langlands.RingTheory.HopfAlgebra.LocallyConstant`, which needs the group to be compact and
  totally disconnected.

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
(2014), 89–141, §3.1.2, pp. 103–104, takes a separable algebraic closure \(\bar F\) of a local
field \(F\), \(\Gamma_F = \operatorname{Gal}(\bar F/F) = \varprojlim \operatorname{Gal}(L/F)\)
over the finite Galois extensions \(L/F\), and defines \(\mathcal{O}(\Gamma_F)\) as the direct
limit of the rings of functions \(\operatorname{Gal}(L/F) \to \mathbb{Z}\). This is a
commutative Hopf algebra over \(\mathbb{Z}\) whose comultiplication is
\([\Delta f](\gamma_1, \gamma_2) = f(\gamma_1 \gamma_2)\) under the identification of
\(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\Gamma_F)\) with
\(\mathcal{O}(\Gamma_F \times \Gamma_F)\), and \(\Gamma_F = \operatorname{Spec}(\mathcal{O}(\Gamma_F))\)
is the resulting affine group scheme over \(\mathbb{Z}\). This module restricts to \(p\)-adic
fields, which have characteristic zero, so the algebraic closure is separable. It works over a
field \(k\) instead of \(\mathbb{Z}\), with \(k\)-valued locally constant functions, as the
Library's group scheme `weissmanLGroupScheme` in
`Langlands.Covering.BrylinskiDeligne.WeissmanLGroupScheme` does for the finite-quotient model of
the L-group. Mathematically, since \(\Gamma_F\) is profinite, the \(k\)-valued locally constant
functions on \(\Gamma_F\) are \(\mathcal{O}(\Gamma_F) \otimes_{\mathbb{Z}} k\), so
`galoisGroupScheme F k` is the base change of Weissman's group scheme \(\Gamma_F\) to \(k\); the
module does not state or prove this identification.
