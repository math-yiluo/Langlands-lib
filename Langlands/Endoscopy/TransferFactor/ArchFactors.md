# Transfer factors at a real or complex place

`Langlands.Endoscopy.TransferFactor.Arch` gives the local formulas of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§§3.1–3.7, at an infinite place. Take $F$ real or complex, $K$ a separable
closure, and $v$ the usual absolute value or modulus. These are the intended
inputs. The formulas themselves take general field and absolute value
arguments. The matrix datum, tori, pinned groups, Weil sections, reciprocity
maps and torus correspondence are supplied as in [Relative](Relative.md) and
[WeilRelativeStatements](WeilRelativeStatements.md). The endoscopic
extension here has the section used for its L-group presentation.

## The sign representative

For $\Gamma=\operatorname{Gal}(K/F)$, a torus $T$ and a fixed character
$\kappa$ of $X_*(T_K)$, `HasSignValue F K T κ y v` requires a finite
enumeration of $\Gamma$ and a cocharacter $x$ such that

$$\sum_{\sigma\in\Gamma}\sigma x=0,\qquad \kappa(x)=v.$$

The class $y\in H^1(F,T)$ must have a locally constant cocycle representative
whose value at the identity is one and whose value at every other element
is $x(-1)$. For a real place this is the cyclic Tate–Nakayama formula. The
fundamental cocycle has value $-1$ at the pair of complex conjugations and
one elsewhere. In the norm-zero cochain the only contributing summand at
conjugation is therefore $x(-1)$. At a complex place the norm equation is
$x=0$, giving the trivial class and value one. This is the formula of
`Global.HasInfiniteTorusValue` in [TorusLocalization](TorusLocalization.md)
with the closure supplied explicitly. See also the tensor computation in
[RealTorusPairing](../../Stabilization/Elliptic/RealTorusPairing.md).

## The products

* For LS (3.2), `IsDeltaIValue` pairs the splitting invariant for the
  preimage torus in the simply connected cover with the restriction of
  $s_T$. The lifted $a$-data agree on the pulled back roots.
* For LS (3.4) in the quasi-split case, `IsDeltaIIIOneValue` uses
  `IsInvariantClass` and requires the pairing to equal the **inverse** of
  the factor. In the relative case `IsDeltaIIIOneRelValue` uses the direct
  pairing of `IsRelativeInvariantClass` with a fixed element satisfying
  `IsSUElement` on the quotient torus of [InnerForm](InnerForm.md).
* The terms of (3.3) and (3.5) use the same `deltaIIOf` and `deltaIIITwo`
  as at a finite place. The latter evaluates the supplied correspondence
  on the comparison of the two χ-embeddings.
* In (3.6) the normalized absolute value is $v$ over the reals and $v^2$
  over the complex numbers. `placePower` is two for algebraically closed
  fields and one otherwise. Raising `deltaIVOf` to this power gives the
  normalized ratio of the square roots of the absolute discriminants.

`IsQuasiSplitChoice` requires the embedding, point, root and character
conditions of [Relative](Relative.md), the identification of the dual
torus and its element, and existence of the values of I, III₁ and III₂.
`deltaZero` is the product I · II · III₁ · III₂ · IV. `IsRelativeFactorValue`
takes its ratio for the two pairs, and `IsTransferFactorAt` prescribes the
corresponding normalization relative to a reference pair.

For an inner form `IsInnerFormChoice` specifies an inner twist cochain,
the invariant quotient, two choices at the images in the quasi-split group
and existence of the relative pairing. `IsInnerFormRelativeFactorValue`
takes the ratio of the two `deltaQuasiSplitPart` products I · II · III₂ · IV
and multiplies by the relative III₁. This is LS (3.7). The functions defined
by selecting a pairing value return one on an empty predicate. Admissibility
requires a witness, so this convention gives no extra admissible choices.
The definitions do not assert existence of matching choices or independence.
