# Reduction of the tame local Fourier theorem to lines

Laumon (1987), (2.5.1)–(2.5.3), pp. 165–167, deduces the three tame
local Fourier assertions from the character calculations, using constant
extension and exactness. `tameLocalFourierDevissage` proves
`TameLocalFourierDevissageStatement`, which is the implication from
the following inputs to `LocalFourierTameVanishingStatement`.

- `TameLocalFourierStalkExactness` gives short exactness of the
  transformed stalks on short exact sequences of tame lisse inputs.
- `TameLocalFourierContinuousStalkStatement` supplies a continuous
  \(\ell\)-adic model defined over a finite extension of \(\mathbf Q_\ell\)
  for each transformed stalk.
- `TameLisseLineAfterConstantExtensionStatement` supplies, for each
  positive-rank tame input, a finite constant extension over which the
  input has a rank-one tame subobject with tame lisse quotient. This
  reduction uses that input over a finite extension. Laumon instead passes
  to an algebraically closed residue field in (2.5.2), p. 165, and uses
  the description of simple tame inertia modules as rank-one modules in
  (2.1.4), p. 154.
- `TameLocalFourierConstantExtensionStatement` compares the actual
  transforms before and after constant extension. It uses the character
  pulled back by trace and identifies the geometric stalks compatibly
  with restriction of the arithmetic Galois action. Surjectivity on
  wild inertia gives descent of trivial wild action.
- `TameLocalFourierLineStatement` gives the three conclusions for tame
  lisse lines, including lines with infinite-order unramified factor.
  Laumon's (2.5.3.1) character formulas and tensoring by lines from the
  constants give this case.

The proof applies strong induction to the geometric generic rank, uniformly
over finite base fields. Rank zero follows from exactness. In positive
rank pass to a constant extension and a short exact sequence with a line
on the left. Field monodromy identifies the extended input with the
restriction of the original action, preserving rank and tameness. The
input rank formula makes the quotient rank strictly smaller. Apply the
line case and the induction hypothesis to the ends, then exactness and
the finite-order wild action argument to the middle. The equivariant
comparison descends the result. In the infinity-to-infinity phase, the
finite stalk has rank zero and is therefore the zero module.

Three general lemmas carry the comparisons. `equiv_restrict_apply_eq_self`
shows that an isomorphism from a restricted representation carries vectors
fixed by the image of an element to vectors fixed by the element itself.
With `fieldMonodromyRepresentation_apply`, this shows in
`isTameEndLisse_constantExtension` that constant extension preserves
tameness: restriction maps the new wild inertia into the old one. The
lemma `IsEquivariantlyIsomorphic.descend` shows that an equivariant
isomorphism of modules descends finiteness, rank and trivial action of
an element. `hasTameLocalFourierStalk_of_constantExtension` combines it
with the surjectivity of restriction on wild inertia to descend the
three conclusions from the extended constants.
