# Virtual compact relations of Harris families from multiplicities

Module `Langlands.Representation.RealReductive.Bridge.HarrisCompactVirtualZeroMultiplicity`.

`HarrisCompactVirtualZero D C Z c` (module
`Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`) says that, for a finite family `Z`
of Harris representations and integers `c`, the product of the finite parts of the `Z i`
repeated `c i` times (for `c i > 0`) and the product repeated `-c i` times (for `c i < 0`) are
equivalent under `K∞ = D.archimedeanCentralizer C`. This module derives it from a vanishing
virtual multiplicity of every irreducible `K`-type, given `KTypeMultiplicityStatement` for
`harrisSimilitude D C`. The content is internal to the Library.

## Results

- `RealRepresentation.isAdmissibleLC_of_hasCentralCharacter`: the Hilbert representation of a
  Harris representation with a central character is admissible for the maximal compact
  subgroup `K` of `harrisSimilitude D C`. This is clause (i) of the representation clause of
  `harrisSimilitudeRepresentationBridge`, applied to the restriction of the central character
  to the split component.
- `harrisCompactVirtualZero_of_finrank hS Z c hZ hmult`: let all `Z i` have the central
  character `χ`, and suppose `∑ i, c i * m_τ(Z i) = 0` for every irreducible continuous
  finite-dimensional representation `τ` of `K`, where `m_τ(Z i)` is the multiplicity of `τ` in
  the action of `K` on the Harish-Chandra space of the Hilbert representation of `Z i`. Then
  `HarrisCompactVirtualZero D C Z c`.

Proof of the last item. The Harish-Chandra spaces of the `Z i` are admissible
`(𝔤_ℂ, K)`-modules (`finiteDimensional_gkIntertwiners` and the first item). Repeat `Z i`
`(c i).toNat` times on one side and `(-c i).toNat` times on the other; the vanishing of the
virtual multiplicities says that the two families have the same total multiplicities, because
`(c i).toNat - (-c i).toNat = c i`. `exists_compactEquiv_pi_of_finrank` gives a
`K`-equivalence of the products of Harish-Chandra spaces, which `harrisFinitePartEquiv` turns
into an equivalence of the products of finite parts commuting with the elements of `K∞` in `K`.
The group clause of the similitude bridge and the common central character extend it to `K∞`
(`harrisCompactVirtualZero_of_maximalCompact`, module
`Langlands.Shimura.PEL.HarrisCompactFamilyCentralTransfer`).
