# Central characters, admissibility and universe lifts of Hilbert representations

Module `Langlands.Representation.RealReductive.Bridge.IsometricTransport`.

General facts about Hilbert representations used to compare a representation with an isometric
copy of it. The transport of traces, irreducibility, admissibility and temperedness along
intertwining isometric equivalences is in
`Langlands.Representation.RealReductive.HilbertRepresentationIsometry`; this module adds the
three facts below, all elementary and internal to the Library.

## Results

- `Langlands.RealReductive.hasCentralCharacter_of_linearIsometryEquiv R e he ω h`: if
  `e : V ≃ₗᵢ[ℂ] W` intertwines continuous actions `π` and `π'` of `G`, and the centre of `G`
  acts on `V` by the character `ω` (`HasCentralCharacter R (linearRepresentation π) ω`), then
  it acts on `W` by `ω`. Proof: write `y = e (e⁻¹ y)` and move `π' z` through `e`.
- `Langlands.RealReductive.HilbertRepresentation.isAdmissibleLC_iff π K`: for a Hilbert
  representation, admissibility in the locally convex sense (`IsAdmissibleLC π.action K`) is
  admissibility of its action (`Langlands.Archimedean.IsAdmissible π.action K`). The two
  conditions are definitionally equal, and the proof is `Iff.rfl`.
- `Langlands.RealReductive.exists_linearIsometryEquiv_lp`: a separable complex Hilbert space
  `V` is isometrically isomorphic to `ℓ²(s)` for a set `s ⊆ ℕ`, indexed through `ULift` so
  that the model lies in any prescribed universe. Proof: a Hilbert basis of `V` is countable
  (`countable_of_hilbertBasis`), so it injects into `ℕ`; the reindexed basis is a Hilbert basis
  of `ℓ²` and its `repr` is the isometry.
- `Langlands.RealReductive.HilbertRepresentation.exists_lift π`: a Hilbert representation on a
  separable space is isometrically equivalent, through an intertwining equivalence, to a Hilbert
  representation in any universe. Proof: transport the action along the previous isometry
  (`Langlands.Archimedean.transportRepresentation`).

The universe lift is used to bring an irreducible Hilbert representation of the Harris
similitude group into the universe in which the general character expansion is stated.
