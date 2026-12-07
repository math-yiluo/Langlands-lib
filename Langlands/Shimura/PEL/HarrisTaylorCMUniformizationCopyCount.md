# The number of copies in the complex uniformization of the Harris CM tower

The module `Langlands.Shimura.PEL.HarrisTaylorCMUniformizationCopyCount` defines one
proposition, `CMHarrisUniformizationCopyCountStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states the proposition and does not prove
it.

## Variables

The data are those of the structure `CMHarrisComplexUniformization` of the module
`Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs`, in the same order: a central simple
unitary datum `D` over the CM field `F` with totally real subfield `E` and algebra `A`
(`dim_F A = n²`, finite-dimensional over `ℚ`), an imaginary quadratic field `L` with an embedding
`τ₀ : L → ℂ`, Harris's signature charts `C` for the section `harrisCMSection E (algebraMap L F) τ₀`,
the named statements `preservation`, …, `htor` on which the Library's construction of the Harris
CM tower depends, and a proof `q` of `CMRepresentabilityStatement` for these data. The
statement depends on these data only through the structure `CMHarrisComplexUniformization` and
the group scheme `D.rationalGroupScheme`.

## The objects

- A complex uniformization `u : CMHarrisComplexUniformization D C … q` consists of an
  embedding `F̄ → ℂ` extending the embedding of `F` at the distinguished real place, a finite
  nonempty index type `u.index` (with the discrete topology), and homeomorphisms `X_V(ℂ) ≅ u.index × Sh_V(ℂ)` for every
  small level `V`, where `X_V` is the level-`V` scheme of the Harris CM tower and
  `Sh_V(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / V`. The homeomorphisms are compatible with the level maps:
  the level map of an arrow `V ⟶ V'` corresponds to the identity on `u.index` times the map of
  the tower `C.tower`.
- `D.rationalGroupScheme` is the rational similitude group scheme `G` of the algebra `A` with
  its involution of the second kind.
- `Langlands.GroupScheme.NumberFieldHasseKernel ℚ G` is
  `ker¹(ℚ, G) = ker(H¹(ℚ, G) → ∏_v H¹(ℚ_v, G))`: the classes of cocycles on the
  algebraic-closure cover that become trivial at every completion of `ℚ`.
- `D.IsDivision` (module `Langlands.Shimura.Unitary.DivisionCondition`) says that every nonzero
  element of `A` is a unit.

## The statement

`CMHarrisUniformizationCopyCountStatement D C preservation … htor q` says: if `D.IsDivision`,
then for every complex uniformization `u`,

  `Nat.card u.index = Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme)`,

that is, the complex points of each level of the Harris CM tower consist of `|ker¹(ℚ, G)|`
copies of `Sh_V(ℂ)`. The number `Nat.card (NumberFieldHasseKernel ℚ D.rationalGroupScheme)` is
the factor written `hasseKernelCard` in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides`.

## Source and derivation

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (Annals of
Mathematics Studies 151, 2001), §III.1, printed p. 92, give `# ker¹(ℚ, G_τ)` copies of
`G_τ(ℚ)⁺ \ (G(𝔸^∞)/U × 𝔍_τ)`. In the notation of their §I.7, printed pp. 51–55, `B` is a
division algebra of dimension `n²` over `F = E·F⁺`, where `E` is imaginary quadratic and
`p` splits in `E`. They assume `Bᵒᵖ ≅ B ⊗_{E,c} E`, that `B` splits at the chosen `w` and at
places of `F` over nonsplit places of `F⁺`, and that at each place over a split place of `F⁺`
the algebra is split or division. In even degree the number of places of `F⁺` above which
`B` ramifies is congruent to `1 + [F⁺ : ℚ]n/2` modulo two. Their `G` is defined over the
finite adeles by the prescribed pairing, and `G_τ` is a rational form inducing it there and
having the prescribed real signatures at and away from `τ`.

The broader division-algebra scope here comes from the rational-form argument of Kottwitz,
*Points on some Shimura varieties over finite fields* (J. Amer. Math. Soc. 5, 1992), §§7–8,
printed pp. 393–394 and 398–400. The comparison uses the rational similitude group
`G = D.rationalGroupScheme` of the reference PEL form. For a complex PEL point, rational
homology carries the skew-Hermitian form induced by the polarization. It is a rank-one
module over the division algebra, by comparison with the reference module at a finite place.
The determinant condition and the real comparison of Kottwitz's Lemma 4.2 give a real
isometry of forms. The full finite-adelic level gives a finite-adelic similitude and hence a
local similitude at every finite place. This supplies the comparison at all finite places in
one step. In Kottwitz's prime-to-`p` moduli problem, the comparison at `p` uses Lemma 7.2 and
the self-dual lattice condition. The full-level argument uses the given finite-adelic
pairing and works at split places with any local index.

The scheme of similitudes from the reference form to a rational form is a `G`-torsor.
Kottwitz's classification by `H¹(ℚ, G)` assigns the everywhere locally standard forms the
classes `ker¹(ℚ, G)`. In the Library, `HarrisRegularFormClasses` describes the forms by
symmetric twists on the rank-one module, with a real isometry and a finite-adelic
similitude, modulo positive rational similitudes. The index of `cmHarrisPointedPeriodComparison`
is this form class type. In even degree it is a singleton by `harrisFormArithmetic`, and
`ker¹(ℚ, G)` is a singleton by the Case A Hasse principle in Kottwitz §7. In odd degree,
`harrisFormArithmetic` gives central representatives, with equality of classes given by
positive rational scalars times norms from `F` to its totally real subfield `E`.
The map `ker¹(ℚ, Z(G)) → ker¹(ℚ, G)` is then a bijection by Kottwitz §7. A class of the
central kernel is represented by a scalar in `Eˣ` which is locally a rational scalar times
a norm from `F`. At the real place all its signs agree, so a rational sign makes the
representative totally positive. The finite local factorizations give the finite-adelic
factorization in `HarrisLocallyStandardCenter`: outside a finite set the scalar is a unit
and is a norm of a unit for the unramified or split quadratic algebra. The quotient on these
representatives is exactly the positive rational scalar and global norm relation. This
identifies the odd-degree form classes with the central kernel.

In the period construction each form class gives a copy of the double quotient with the
given real signature and finite level. The odd-degree central twist rescales the
polarization by its totally positive representative and transports the level structure by
a central finite-adelic element. It preserves the archimedean data and commutes with the
finite-adelic action, as in Kottwitz §8, printed p. 400. Thus this uniformization has
`|ker¹(ℚ, G)|` copies. For any supplied uniformization `u`, at a small level `V` the two
uniformizations describe the same complex base change. Comparing their numbers of connected
components gives `|u.index| · |π₀(Sh_V(ℂ))| = |ker¹(ℚ, G)| · |π₀(Sh_V(ℂ))|`. The quotient is
nonempty and is a clopen factor of the smooth compact complex level, so its number of
components is finite and positive. Cancellation gives the asserted count.
