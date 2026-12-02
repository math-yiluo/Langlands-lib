# Highest derivatives of binary products over local fields

The module `Langlands.AllFieldBZ.Representation.Derivative.HighestProduct`
works over a nonarchimedean local field package `F` with topological data
`T`, in the namespace `Langlands.AllFieldBZ.Derivative.HighestProduct`. It
fixes a continuous, nontrivial unitary additive character \(\psi\) of \(F\)
(the Lean type `Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter`, whose
fields require continuity and nontriviality), two ranks \(a,b\), and smooth
representations \(A\) of \(\mathrm{GL}_a(F)\) and \(B\) of
\(\mathrm{GL}_b(F)\). The ranks may be zero, the carriers of \(A\) and \(B\)
lie in one arbitrary universe `uV`, independent of the universe `uF` of
the field, and no finiteness or irreducibility is assumed.

Write \(D^j\) for the derivative `generalLinearDerivative T ψ n j hj` of
order \(j\le n\) of a smooth representation of \(\mathrm{GL}_n(F)\); its
value is a smooth representation of \(\mathrm{GL}_{n-j}(F)\). Write
\(A\times B\) for the binary normalized product
`T.binaryNormalizedProductFunctor a b`, a smooth representation of
\(\mathrm{GL}_{a+b}(F)\). A representation "vanishes" when its carrier is a
`Subsingleton`.

## Results

Let \(r,s\) be natural numbers and assume

- `hA`: \(D^j A\) vanishes for every \(j\le a\) with \(r<j\);
- `hB`: \(D^j B\) vanishes for every \(j\le b\) with \(s<j\).

Nothing is assumed about \(D^rA\) and \(D^sB\); they may vanish too.

- `subsingleton_above`: for every \(d\le a+b\) with \(r+s<d\), the
  derivative \(D^d(A\times B)\) vanishes.
- `highestIso`: if \(r\le a\) and \(s\le b\), there is an isomorphism of
  smooth representations of \(\mathrm{GL}_{(a+b)-(r+s)}(F)\)
  \[
    D^{r+s}(A\times B)\;\cong\; D^rA\times D^sB ,
  \]
  where the right-hand side, a representation of
  \(\mathrm{GL}_{(a-r)+(b-s)}(F)\), is transported along the equality
  \((a-r)+(b-s)=(a+b)-(r+s)\) by `generalLinearRankCast`. The statement is
  `Nonempty` of an isomorphism in the category `SmoothRep`.
- `highestProductIso`: one such isomorphism, chosen by `Classical.choice`
  from `highestIso`. It is a definition so that later constructions can
  compose with it.

## Dependencies

- `generalLinearDerivativeLeibnizFiltration F T`, in the module
  `Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeLeibnizFiltrationProof`,
  proves `GeneralLinearDerivativeLeibnizFiltrationStatement F T`. For every
  \(\psi\), \(a\), \(b\) and \(d\le a+b\), the functor `leibnizSource`,
  \((A,B)\mapsto D^d(A\times B)\) with values in `Rep`, is glued from the
  functors `leibnizPiece` indexed by `LeibnizIndex a b d`, the pairs
  \((i,j)\) with \(i\le a\), \(j\le b\) and \(i+j=d\). The piece of
  \((i,j)\) is \((A,B)\mapsto D^iA\times D^jB\), transported along
  \((a-i)+(b-j)=(a+b)-d\) by `generalLinearRankCast`. Every index occurs
  exactly once.
- `GeneralLinearDerivativeLeibnizFiltrationStatement.filtration` turns this
  into an enumeration \(e\) of `LeibnizIndex a b d` by
  `Fin (leibnizIndices a b d).card`, a `RepFunctorFiltration` \(t\) of
  `leibnizSource` of that length, and for each \(i\) a natural isomorphism
  of the \(i\)-th graded functor `t.graded i` with the piece of
  \(e^{-1}(i)\).
- `ProductVanishing.subsingleton_binary`: a binary normalized product
  vanishes if one of its two factors vanishes.
- From `Langlands.Representation.Filtration.SingleSurvivingGrade`:
  `RepFunctorFiltration.subsingleton_atObject` (if all graded pieces vanish
  at an object, the filtered functor vanishes there) and
  `RepFunctorFiltration.singleSurvivingGradeIsoAt` (if all graded pieces
  but one vanish at an object, the value of the filtered functor there is
  isomorphic to the remaining graded piece, which may be zero as well).

## The implemented argument

**Vanishing of a piece.** The private lemma `subsingleton_piece` shows that
for an index \(x=(i,j)\) with \(r<i\) or \(s<j\), the piece of \(x\)
vanishes at \((A,B)\). One of \(D^iA\), \(D^jB\) vanishes by `hA` or `hB`,
so \(D^iA\times D^jB\) vanishes by `subsingleton_binary`. The rank
transport is an equality transport; after substituting the equality it is
the identity functor, so it preserves vanishing (private lemma
`subsingleton_rankCast`).

**Above the sum.** Let \(r+s<d\le a+b\). Every index \((i,j)\) of order
\(d\) has \(i+j=d>r+s\), so \(r<i\) or \(s<j\). Each graded piece
`(t.graded i).obj (A, B)` is isomorphic to a piece that vanishes, hence
vanishes. `subsingleton_atObject` gives the vanishing of
\(D^d(A\times B)\).

**At the sum.** Let \(d=r+s\), and let \(x_0=(r,s)\), an index because
\(r\le a\) and \(s\le b\). If \((i,j)\) is an index of order \(r+s\) other
than \(x_0\), then \(r<i\) or \(s<j\): otherwise \(i\le r\), \(j\le s\)
and \(i+j=r+s\) force \((i,j)=(r,s)\). So the graded piece at every
position other than \(e(x_0)\) vanishes at \((A,B)\).
`singleSurvivingGradeIsoAt` gives an isomorphism in `Rep` from
`(leibnizSource T ψ a b (r + s) hrs).obj (A, B)` to the graded piece at
\(e(x_0)\). Composing with the piece isomorphism at \(e(x_0)\) and with
the equality \(e^{-1}(e(x_0))=x_0\) gives an isomorphism to
`(leibnizPiece T ψ a b (r + s) x₀).obj (A, B)`. Both ends are the images
under `SmoothRep.toRep` of the two smooth representations in the statement
of `highestIso`. The isomorphism in `Rep` is an equivalence of the
underlying representations (`Representation.equivOfIso`), and
`SmoothRep.mkIso` makes it an isomorphism of smooth representations.

The filtration is not replaced by a direct sum, and the surviving piece is
not assumed to be nonzero.

## Source

The Leibniz filtration is Bernstein–Zelevinsky (1977), Lemma 4.5, printed
p. 455: the \(k\)-th derivative of \(\rho\times\omega\) is glued from the
products \(\rho^{(i)}\times\omega^{(k-i)}\), \(0\le i\le k\). Corollary 4.6
on the same page is the resulting multiplicativity of the total derivative
in the representation ring. The two results of this module are the
consequence for highest derivatives that Zelevinsky (1980) uses in §4.3,
printed p. 184, and §6.6, printed p. 189, with reference to "[I], 4.6". The
module states them for representations, as vanishing and as an
isomorphism, and not in the Grothendieck group.

- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`
- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
