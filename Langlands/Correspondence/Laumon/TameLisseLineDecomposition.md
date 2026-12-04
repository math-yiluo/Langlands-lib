# A tame lisse line is a Kummer line times a line from the constants

## Statement

`TameLisseLineDecompositionStatement` concerns a finite field `k`,
a prime `ℓ`, an end `e` of the Fourier chart, and a lisse sheaf `V`
on the punctured end trait that is tame (wild inertia acts trivially
through field monodromy) and of geometric rank one: its monodromy
representation of `Gal(endGenericClosure k/endField k)` has
`Module.finrank` one over `PadicAlgCl ℓ`. It asserts that
there is a lisse sheaf `U` on `Spec k`, of rank one for the monodromy
of the constants Galois group, such that, writing `Ue` for its pullback
along `puncturedEndToBase k e`, either

- `V` is isomorphic to `fieldLisseTensor ℓ (LisseSheaf.unit ℓ) Ue`, or
- there are `n ≠ 0`, a primitive `n`-th root of unity `ζ₀ ∈ k` and a
  nontrivial additive character `χ` of `ZMod n` with values in
  `PadicAlgCl ℓ` such that `V` is isomorphic to
  `fieldLisseTensor ℓ (endKummerSheaf k ℓ n hζ₀ e χ) Ue`.

`tameLisseLineDecomposition` proves it. This is the description of the
rank-one tame inputs used by Laumon (1987). By (2.1.4), p. 154, every
simple tame inertia module has rank one and is given by a character of
the tame inertia quotient. Laumon's base change to algebraically closed
constants in (2.5.2), p. 165, identifies the local Galois group there
with inertia, so the simple modules of (2.5.3), p. 165, are lines, and
the rank-one inputs are the trivial module and the pullbacks `V_χ` of
nontrivial Kummer sheaves along the uniformizer. The Lean statement
keeps finite constants: it assumes arithmetic rank one and records the
arithmetic factor as the line `U` from the base. Over finite constants
Frobenius fixes the restriction of the character to tame inertia, so
that restriction has finite order and factors through a single level of
the Kummer covers (`TameCharacterLevel`); the Kummer lines of
`endKummerSheaf` at that level therefore suffice, while the Kummer
sheaves of Remarque (1.1.3.7), printed p. 140, used by Laumon also
allow characters of infinite order.

## Proof

General lemmas, valid for an arbitrary field `K` with separable
closure `Ω`, carry the linear algebra:

- `exists_continuous_scalarCharacter`: a continuous `ℓ`-adic
  representation of rank one acts through a continuous character into
  `(PadicAlgCl ℓ)ˣ`; `eq_one_of_representation_eq_smul_of_eq_self`
  shows the character is one wherever the action is trivial.
- `exists_lisseIso_of_rank_scalar`: two lisse sheaves on `Spec K` of
  equal rank on which each Galois element acts by the same scalar are
  isomorphic. The proof builds the intertwining linear equivalence of
  monodromy representations and applies full faithfulness of
  `fieldMonodromyFunctor` (surjectivity of `fieldGaloisToAut`).
- `nonempty_iso_fieldLisseTensor`: tensoring with a line of scalar
  character `ν` multiplies scalar characters
  (`fieldMonodromyTensorLineEquiv`), so a line of character `μ ν` is
  the tensor product of lines of characters `μ` and `ν`.
- `fieldMonodromy_upperStar_characterLine`: pulling back along a map of
  fields a line realizing a character `ξ` gives a line on which the
  Galois group acts by `ξ` composed with the restriction
  (`fieldMonodromyEquivRestrict`).
- `fieldMonodromy_unit`: the unit sheaf is a line with trivial action.

On the end trait the proof runs as follows.

1. `exists_tame_scalarCharacter`: the scalar character `λ` of `V` is
   continuous and trivial on `endWildInertia k`.
2. `tameEndCharacterDecomposition` writes `λ σ` as
   `χ₀ (endRootMultiplier k ϖ hϖ σ) · ξ (constantsGalois k σ)`, where
   `ϖ` is a root of order `|k| - 1` of the uniformizer, `χ₀` is a
   character of `kˣ` and `ξ` is a continuous character of the Galois
   group of the constants.
3. `exists_constants_line` realizes `ξ` by a lisse line `U` on `Spec k`
   (`exists_fieldMonodromyRepresentation_equiv`), and
   `constants_line_pullback` computes the action on its pullback to the
   end trait as `ξ ∘ constantsGalois k`.
4. `exists_kummerParameter` chooses a generator `z` of `kˣ`, which is a
   primitive root of order `n = |k| - 1`, and an additive character `χ`
   of `ZMod n` with `χ (-a) = χ₀ (z ^ a)`. The negated exponent
   compensates for the convention `χ (-a)` in
   `fieldMonodromy_endKummerSheaf_of_root`; with it,
   `endKummerSheaf_scalar` shows that the Kummer line of `χ` acts by
   `χ₀ ∘ endRootMultiplier`.
5. If `χ = 1`, then `χ₀ = 1` (`eq_one_of_kummerParameter`), so the unit
   line has the same scalar character as the Kummer factor
   (`unit_scalar_of_kummer_trivial`), and `nonempty_iso_fieldLisseTensor`
   gives the first alternative. Otherwise it gives the second
   alternative with the Kummer line of `χ`.

The final theorem is written as a term with `Exists.elim` and
`Or.elim` on the excluded middle. Destructuring the hypotheses with
`obtain` against the full existential goal exceeded the elaborator's
heartbeat limit, while the same steps with explicit eliminators are
immediate.
