# The parabolic subgroups with a given Levi component and their chamber distance

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80:
for a Levi subgroup \(M\) of \(G\), \(\mathcal P(M)\) is the set of parabolic
subgroups of \(G\) over \(F\) with Levi component \(M\), and Proposition 2.3.1
(p. 83) concerns the operators \(R_{P'|P}\) for \(P,P'\in\mathcal P(M)\).

The chamber description used here is the standard one for a connected
reductive group (see the Markdown page of
`Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`, section 'Origin of
the definitions'). Let \(A_M\) be the split component of \(M\) and
\(\mathfrak a_M\) its real Lie algebra. The groups \(P\in\mathcal P(M)\)
correspond bijectively to the chambers of the arrangement of root
hyperplanes \(\ker\alpha\) of the roots \(\alpha\) of \((G,A_M)\). The Levi
subgroups \(L\supseteq M\) correspond bijectively, by \(L\mapsto\mathfrak a_L\),
to the intersections of such hyperplanes. Under this correspondence the
minimal Levi subgroups \(L\supsetneq M\) are the groups
\(M_\alpha=\mathrm{Cent}_G(\ker\alpha)\) of the hyperplanes. The group
\(M_\alpha\) has exactly two parabolic subgroups with Levi component \(M\),
and \(P\cap M_\alpha\) is the one on the side of \(\ker\alpha\) containing the
chamber of \(P\). Hence \(P\) and \(P'\) lie on opposite sides of \(\ker\alpha\)
exactly when \(P\cap M_\alpha\ne P'\cap M_\alpha\). The number of root
hyperplanes separating the chambers of \(P\) and \(P'\) is the gallery
distance used in the reduction of (2.3.9) to rank one.

## Contents

All definitions are for a topological group `G` and a family
`std : ι → Parabolic G` of parabolic decompositions (module
`Langlands.Endoscopy.GenericIntertwining.Models`), regarded as the standard
parabolic subgroups, so that the parabolic subgroups of `G` are their
conjugates. `conjugateSubgroup g H` is \(gHg^{-1}\) (module
`Langlands.Representation.Aubert.General.ConjugateParabolic`).

- `parabolicsWithLevi std M : Set (LeviParabolic M)` is \(\mathcal P(M)\). It
  is the set of `Q` for which there are `i` and `g` with
  `conjugateSubgroup g (std i).M = M`, `conjugateSubgroup g (std i).P = Q.P` and
  `conjugateSubgroup g (std i).N = Q.N`. A `LeviParabolic M` (module
  `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`) is a closed
  semidirect decomposition `Q.P = M ⋉ Q.N`, so this selects exactly the
  decompositions of parabolic subgroups of `G` with Levi component `M`.
- `levisContaining std M : Set (Subgroup G)` is the set of Levi subgroups
  containing `M`: the subgroups `L` with `M ≤ L` and
  `L = conjugateSubgroup g (std i).M` for some `i`, `g`.
- `IsRootLevi std M L` says that `L ∈ levisContaining std M`, `L ≠ M`, and every
  `L' ∈ levisContaining std M` with `L' ≤ L` equals `M` or `L`. These are the
  groups \(M_\alpha\) above.
- `chamberDistance std M Q Q' : ℕ` is the cardinality (`Set.ncard`) of the set
  of `L` with `IsRootLevi std M L` and `Q.P ⊓ L ≠ Q'.P ⊓ L`: the number of root
  hyperplanes separating the chambers of `Q` and `Q'`. For an infinite set
  `Set.ncard` is `0`; for a reductive group the set is finite.
- `ChamberGeometry std` says that for every `i` and `g`, with
  `M = conjugateSubgroup g (std i).M`,
  `ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M)` holds
  (`ChamberDistance` is defined in
  `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`).
- `SameLeviFamily.extendByZero S R`, for `S : Set (LeviParabolic M)` and a
  same-Levi family `R` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`), is the family equal
  to `R Q Q'` when `Q ∈ S` and `Q' ∈ S` and to the zero intertwining map
  otherwise.

## Use

`ChamberGeometry` for the standard parabolic subgroups of a group supplies
the hypothesis `ChamberDistance S d` of
`Langlands.Endoscopy.GenericIntertwining.SameLeviGalleryStatement` with
`S = parabolicsWithLevi std M` and `d = chamberDistance std M`. For the p-adic
classical matrix models it is stated in
`Langlands.Endoscopy.GenericIntertwining.ClassicalChamberStatement`. The zero
extension is the form in which a family defined on \(\mathcal P(M)\) is
compared with `SameLeviFamily.Conjugates`, which quantifies over all
parabolic decompositions with Levi factor `M`.

## Remarks

- The definitions use only the family `std`. That `parabolicsWithLevi`,
  `IsRootLevi` and `chamberDistance` have the meaning described in the Source
  section is a fact about the group and its standard parabolic subgroups;
  `ChamberGeometry` records the part of it that the reduction of (2.3.9)
  uses, and is a proposition to be proved for each group.
- If `std` contains repetitions or several decompositions with the same
  parabolic subgroup, the sets above do not change.
- The correspondence between minimal Levi subgroups \(L\supsetneq M\) and root
  hyperplanes in the Source section is for connected reductive groups. In a
  disconnected group such as \(\mathrm O_{2m+2}\) there can be further minimal
  Levi subgroups \(L\) with \(L\cap G^\circ=M\); every \(Q\in\mathcal P(M)\) then
  satisfies \(Q.P\cap L=M\), so such \(L\) do not contribute to
  `chamberDistance`.
