# Absolutely special points on a quasi-split apartment

The proof of `QuasiSplitAbsolutelySpecialStatement` follows the argument for
Proposition 7.11.4 of Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), printed pp. 279–280 (PDF pp. 310–311),
`kaletha-prasad-2023-bruhat-tits-new-approach`. The proof uses the Chevalley
point translation criterion of Proposition 6.1.22, the specialness of
Chevalley points in Proposition 6.4.11, and the affine-root levels for type
R1 in Fact 6.5.1(1). The companion statement describes the hypotheses and
the embeddings of §7.9.2 used for absolute specialness.

The theorem `quasiSplitAbsolutelySpecial` proves the statement. The
argument below is carried out under two hypotheses: the Chevalley point
translation criterion `QuasiSplitChevalleyTranslationStatement` and the
Chevalley affine-root theorem `QuasiSplitChevalleyAffineRootsStatement`.
The final theorem discharges them with the Library theorems
`quasiSplitChevalleyTranslation` and `quasiSplitChevalleyAffineRoots`.

## Chevalley points are absolutely special

The lemma `on_quasiSplitScalarExtension` unfolds the choices in
`quasiSplitScalarExtensions` at a finite separable extension `ℓ/k`. It
reduces assertions about that embedding to assertions for a pinning over a
splitting tower and a maximal split torus over `ℓ`.

Fix a source Chevalley point `o` from this pinning. For any Chevalley point
`x`, the translation criterion writes the difference from `o` as the class
of a real cocharacter `w` satisfying `IsAdjointTorusTranslation`. The
apartment map sends `o` to the Chevalley point of the base-changed pinning
and sends the displacement to the cocharacter obtained by inclusion of
split tori and scaling by the ramification index `e(ℓ/k)`. The same
equivariant family of simple-root coordinates witnesses
`IsAdjointTorusTranslation` over `ℓ`. The Galois action restricts to the
subgroup fixing `ℓ`, and both the character evaluations and the normalized
valuations scale by `e(ℓ/k)`. The translation criterion over `ℓ` thus makes
the image a Chevalley point. Specialness there follows from the Chevalley
affine-root theorem. This applies to every extension in the family.

## Absolute specialness implies the lattice condition

Let `a` be a nondivisible relative root and `β` an absolute root restricting to
it. Take `ℓ = rootOrbitField k K P.inclusion β`. The stabilizer of `β` fixes
its character, so `galoisInvariantLattices` descends it to a character over
`ℓ`. The proof transports this character to the centralizer torus used by
the chosen embedding at `ℓ`. The isomorphism of the two representatives
of the centralizer identifies their root supports after base change to a
common algebraic closure, and root support for a split torus is preserved
and reflected by further base change.

The descended root restricts to a relative root `c` on the target maximal
split torus. Pullback of `c` to the original split torus over `ℓ` is the
base change of `a`. A relative root with double `c` would pull back to a
relative root with double `a`, since its pullback is nonzero and relative
roots descend along the base change of a split torus. If `2c` were a
relative root, `MultipliableRootNoncommutation.exists_partner` would give
two distinct absolute roots over `c`. The restriction fiber is the Galois
orbit of the descended root, which consists of just that root. Thus `c`
is of type R1. Its root-orbit field over `ℓ` has degree one and value step
`1` for the normalized valuation.

At the special image of `x`, the affine-root criterion supplies a vanishing
extended affine root with derivative `c`. It is an ordinary affine root
because `2c` is absent. Its value at the target Chevalley origin is an
integer by the R1 affine-root formula. If `w'` represents the displacement
from the source Chevalley origin used for this embedding, then affine
evaluation gives `e(ℓ/k) a(w') ∈ ℤ`. The original displacement `w` differs
from `w'` by the difference of two Chevalley origins. The translation
criterion and the adjoint-torus lattice theorem put this difference in
the root-field lattice. Using `e(ℓ/k) * henselianValueStep hv hH ℓ = 1`
therefore gives `a(w) ∈ henselianValueStep hv hH ℓ · ℤ`.

## Equivalences and existence

The adjoint-torus lattice theorem turns the root-field lattice condition
into an adjoint-torus translation. The Chevalley point translation
criterion then gives `IsChevalleyPoint`, completing both equivalences.
For existence, `torusFiniteGaloisSplitting` provides a finite Galois
splitting field of the centralizer torus. Its Galois-compatible pinning
gives a Chevalley point, whose apartment image is absolutely special.
