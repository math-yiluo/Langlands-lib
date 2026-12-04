# Semisimplicity of Harris automorphic forms with a positive real central character

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicCharacterSemisimpleStatement` defines one
proposition, `CMHarrisAutomorphicCharacterSemisimpleStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states it and does not prove it.

## Variables

As in `Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicInvariantComplements`: a totally real
field `E`, a CM field `F` quadratic over `E`, an algebra `A` finite-dimensional over `ℚ`, a
central simple unitary datum `D : CentralSimpleUnitaryData E F A n`, an imaginary quadratic
field `L` with `τ₀ : L →+* ℂ`, and Harris's signature charts `C` for the section
`harrisCMSection E (algebraMap L F) τ₀`. Write `GG` for the similitude group of
`D.rationalInvolution` and `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints`.

## The statement

`CMHarrisAutomorphicCharacterSemisimpleStatement D C` says: if `D` is a division algebra
(`D.IsDivision`: every nonzero element of `A` is a unit), then for every homomorphism
`χ : positiveRealScalars →* ℂˣ` from the positive real scalars `ℝ_{>0}`, embedded in the
archimedean stabilizer `K∞` by `D.positiveRealScalarStabilizer C`, the representation
`D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ` of `GG(𝔸_f)` by
right translation on the automorphic forms `𝒜_χ` of `GG` on which `ℝ_{>0}` acts through `χ`
(`automorphicCharacterForms`; automorphic forms are smooth, left `GG(ℚ)`-invariant, right
invariant under a compact open subgroup of `GG(𝔸_f)`, `K∞`-finite and `Z(𝔤_ℂ)`-finite, see
`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`) is semisimple in the sense of
`Representation.IsSemisimpleRepresentation`.

The positive real central character is needed: on the full space of automorphic forms the
action is not semisimple in general. The function `log |ν|` of the similitude factor is an
automorphic form, and right translation by `h` adds the constant `log |ν(h)|_f` to it, so the
line of constants has no invariant complement in their span.

## Source

The positive real scalars are the identity component `A_G(ℝ)⁰` of the real points of the
split centre. When `A` is a division algebra the group `GG` is anisotropic modulo its centre
and `GG(ℚ) A_G(ℝ)⁰ \ GG(𝔸)` is compact. Borel and Jacquet, *Automorphic forms and automorphic
representations* (Corvallis 1979, part 1), §4.6, printed pp. 196–197, recall the theorem of
Gelfand and Piatetski-Shapiro: the space of cuspidal functions in `L²(G(F)\G(𝔸))_χ` with a
unitary central character `χ` is a discrete sum, with finite multiplicities, of closed
irreducible invariant subspaces, and the admissible vectors in these subspaces are the cusp
forms with that central character. In the anisotropic case every function is cuspidal, so
the forms of a unitary positive real central character form an algebraic direct sum of
irreducible admissible representations, each of which is, as a representation of
`GG(𝔸_f)`, a direct sum of copies of an irreducible smooth representation. A non-unitary
character of `ℝ_{>0}` (every character for which `𝒜_χ` is nonzero is continuous, of the form
`t ↦ t^s`) is reduced to the trivial one by multiplying the forms with a power of the adelic
absolute value of the similitude factor, which is trivial on `GG(ℚ)` and on compact
subgroups; Borel and Jacquet use the same twist in §5.10, printed p. 201. The statement here
is this consequence for the Harris similitude groups.
