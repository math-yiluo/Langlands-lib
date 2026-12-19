# The torus of `R_sc` in `L_sc` and its map to `A_R`

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4 (source `waldspurger-2009-twisted-weighted-fl`).
In §4.3 (p. 142) the source writes \(G = G_\eta\) for the connected centralizer
of the prime-to-\(p\) point \(\eta\) (the Library's `P.D`, written \(D\) below) and
takes a Levi subgroup \(R\) of it with the space
\(\mathfrak a_R = X_*(Z_R^0)^{\Gamma_F}\otimes\mathbb R\) (p. 143). On p. 144,
for every Levi subgroup \(L \supseteq R\), \(L_{sc}\) is the preimage of \(L\)
in the simply connected cover \(G_{SC}\) of the derived group, and \(R_{sc}\)
is the preimage of \(R\). The proof of the lemma of §4.4 ends (p. 147) with the
equality \(v^{Q_L}_R(l) = v^L_R(l) = v^{L_{sc}}_{R_{sc}}(l)\) for
\(l \in L_{sc}(F)\). The weight \(v^{L_{sc}}_{R_{sc}}\) is built on the
maximal split central torus \(A_{R_{sc}}\) of \(R_{sc}\) and on its space
\(\mathfrak a_{R_{sc}}\), which `CoverArrangement` normalizes from
\(\mathfrak a_R\) through the map \(A_{R_{sc}} \to A_R\). The source does not
state the properties of \(A_{R_{sc}}\) and of this map that the equality
uses. This module states them as
one proposition, `CoverLeviTorusStatement`, in the form in which the Euclidean
realization `CoverArrangement` of the module
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi` uses them. The module
states the proposition and does not prove it.

## Setting

The proposition quantifies over the same data as `CoverArrangementStatement`
(module `Langlands.Endoscopy.Weighted.SimplyConnectedLevi`), with the same
universe parameters `u, v, w, w'` (of `F`, of the twisted space `X`, of the
group `H` of the centralizer point and of the Euclidean space `E`):

- a nonarchimedean local field `F`, a twisted Levi model `T`, a point
  `P : CentralizerPoint T i j` with connected centralizer `P.D` (that is,
  \(D\)), a model `C : CentralizerModel P` and a Levi subgroup
  `L : CentralizerLevi C` of \(D\), the group `L.R` (that is, \(R\)) with
  inclusion `L.l ≫ L.p`;
- a root realization `Rr : RootRealization i₀ R` in a Euclidean space `E` and
  a torus `V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)` of \(R\),
  with `V.fM : V.torus → L.R`; its fields make `V.torus` a split torus mapping
  onto \(A_R\) with finite kernel (see below), so `V.torus` plays \(A_R\) up to
  isogeny;
- a face Levi `FLv : FaceLevi Rr V Q` (the group `FLv.group` is \(L_Q\), with
  `FLv.rL : L.R → FLv.group`);
- the preimages `CL : CoverLevi FLv`: the simply connected cover `CL.cover` of
  the derived group `CL.derived` of \(D\), the group `CL.levi` (that is,
  \(L_{sc}\)), the group `CL.small` (that is, \(R_{sc}\)), the inclusion
  `CL.rIncl : CL.small → CL.levi`, and the cover map `CL.πR : CL.small → L.R`.

## Statement

`CoverLeviTorusStatement` asserts that for all such data there are a
commutative group scheme `S` over `F`, a homomorphism
`fM : S.toGrp ⟶ CL.small` and a homomorphism `τ : S ⟶ V.torus` such that:

1. `IsSplitTorus S.toGrp`: `S` is a split torus.
2. `(relativeRoots (fM ≫ CL.rIncl)).Finite`: the relative roots of `S` in
   \(L_{sc}\) through `fM ≫ CL.rIncl`, the nonzero characters of `S` with a
   nonzero weight space in the Lie algebra of \(L_{sc}\), form a finite set.
3. `(torusCentralizer (fM ≫ CL.rIncl)).IsRepresentedBy CL.rIncl`: the
   centralizer of `S` in \(L_{sc}\) is \(R_{sc}\).
4. Restriction along `fM` (`restrictCharacter fM`) is injective on the
   rational characters `fixedCharacters CL.small (MulEquiv.refl _)` of
   \(R_{sc}\) (with the identity automorphism, these are all of them).
5. Every character `ψ : characterLattice S` has a multiple `n • ψ`, `0 < n`,
   equal to `restrictCharacter fM χ.val` for some rational character `χ` of
   \(R_{sc}\).
6. `fM ≫ CL.πR = CommGroupScheme.groupHom τ ≫ V.fM`: the map
   \(S \to R_{sc} \to R\) is the map \(S \to\) `V.torus` \(\to R\).
7. `Function.Injective (cocharacterMapReal τ)`: `τ` is injective on real
   cocharacters \(\mathbb R \otimes X_*(S) \to \mathbb R \otimes X_*\)(`V.torus`).

With `S` as the torus, `𝟙 S` as the map to the torus of a root realization of
`fM ≫ CL.rIncl`, and `fM` as the map to \(R_{sc}\), conditions 1, 3, 4 and 5
are the fields `split`, `centralizer`, `injective` and `finiteIndex` of a
`LeviTorus` for `CL.rIncl` with the identity automorphism. Condition 2 lets
the relative roots of `fM ≫ CL.rIncl` be realized by a finite set of vectors,
as a `RootRealization` requires. Condition 6 is the field `compat` of
`CoverArrangement`, with `τ` as its field `τ`. Condition 7 makes the inner
product of `E`, pulled back through `τ`, `V.f` and `Rr.equiv`, an inner
product on \(\mathbb R \otimes X_*(S)\). The map `V.f` is injective on real
cocharacters by the fields of `LeviTorus`.

`S` is existential rather than \(A_{R_{sc}}\) with its inclusion. The field
`V.torus` need not be \(A_R\) itself, so \(A_{R_{sc}} \to A_R\) need not lift
to `V.torus`. Composing with an \(n\)-th power map makes it lift (see below).

## Mathematical origin

The proposition follows from standard facts on Levi subgroups of connected
reductive groups over a field. The field `CL.isCover` of `CoverLevi` gives
`IsConnectedReductive P.D`, exhibits `CL.derived` as the derived subgroup of
\(D\) and `CL.cover → CL.derived` as a simply connected cover, in particular
a central isogeny with finite kernel.

- \(R\) is a Levi subgroup of \(D\), the centralizer of the image of
  `V.torus` (field `V.centralizer`). The image of `V.torus` is therefore a
  split torus in the centre of \(R\), hence in \(A_R\). Restriction of
  characters \(X^*(R) \to X^*(A_R)\) is injective with finite cokernel. By the
  fields `V.injective` and `V.finiteIndex`, so is
  \(X^*(R) \to X^*\)(`V.torus`). Hence `V.fM` is the composite of an isogeny
  `V.torus` \(\to A_R\) with \(A_R \subseteq R\).
- \(L_Q\) is the centralizer of a cocharacter of \(D\) (field
  `FLv.represents`) and contains \(R\), which is the centralizer of a
  cocharacter of \(D\) as well. A positive multiple of a cocharacter of \(D\)
  is the product of a central cocharacter and the image of a cocharacter
  \(\mu\) of the simply connected cover. The preimage in the cover of its
  centralizer is the centralizer of \(\mu\), because the kernel of the cover
  map is central and finite of multiplicative type and so admits no
  nontrivial homomorphism from \(\mathbb G_m\). Hence \(L_{sc}\) and
  \(R_{sc}\) are Levi subgroups of the cover, and \(R_{sc} \subseteq L_{sc}\)
  is a Levi subgroup of \(L_{sc}\).
- A Levi subgroup \(M\) of a connected reductive group is the centralizer of
  its maximal split central torus \(A_M\), and restriction
  \(X^*(M) \to X^*(A_M)\) is injective with finite cokernel. For
  \(M = R_{sc}\) in \(L_{sc}\) this gives conditions 3, 4 and 5 for
  \(A_{R_{sc}}\) with its inclusion. Condition 1 holds since \(A_{R_{sc}}\) is
  split, and condition 2 since the Lie algebra of \(L_{sc}\) is
  finite-dimensional.
- \(R\) is generated by the connected centre of \(D\) and the image of
  \(R_{sc}\), so the cover map sends \(A_{R_{sc}}\) into the centre of \(R\),
  hence into \(A_R\), with finite kernel. This map is injective on real
  cocharacters.

Since `V.torus` \(\to A_R\) is an isogeny of split tori, there are \(n > 0\)
and a homomorphism \(\psi : A_R \to\) `V.torus` whose composite with
`V.torus` \(\to A_R\) is the \(n\)-th power map of \(A_R\). Take
\(S = A_{R_{sc}}\), `fM` the \(n\)-th power map of \(A_{R_{sc}}\) followed by
its inclusion in \(R_{sc}\), and `τ` the map \(A_{R_{sc}} \to A_R\) followed by
\(\psi\). The \(n\)-th power map is surjective with finite kernel, so `fM` has
the same image as the inclusion. Restriction along `fM` is \(n\) times
restriction along the inclusion. Therefore conditions 1–5 still hold. The
\(n\)-th power map commutes with homomorphisms of tori, which gives
condition 6. Both \(A_{R_{sc}} \to A_R\) and \(\psi\) are injective on real
cocharacters, which gives condition 7.
