# Rational diagrams for regular matching pairs: proof

The module `Langlands.Endoscopy.Weighted.DiagramExistenceProof` proves
`DiagramExistenceStatement` (module
`Langlands.Endoscopy.Weighted.DiagramExistence`) as the theorem
`Langlands.Endoscopy.Weighted.diagramExistence`.

## Statement

Let `F` be a characteristic-zero nonarchimedean local field and `D` a diagram
reference with a pinning and a fixed regular direction of `D.α` on the
reference torus. Let `gamma` be a rational point of the endoscopic group (in the
chart of `DiagramCentralCocycle`) whose geometric centralizer is commutative.

1. For every rational `δ` of the twisted space with commutative geometric
   centralizer, `O.GeometricPair gamma δ ↔ δ ∈ O.diagramLocus gamma`.
2. Let `gamma = u₀ * ε` be compact, with `u₀` and `ε` commuting, `u₀` Galois
   fixed and topologically unipotent, and `ε` a torsion factor
   (`DiagramTorsion`). If `O.diagramLocus ε = ∅`, then no rational `δ` with
   commutative centralizer satisfies `O.GeometricPair gamma δ`.

This is the passage between regular classes and diagrams with rational tori in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.6, p. 125. Part
2 is the exclusion step of §5.4, p. 152 (see the page of
`DiagramExistenceStatement`).

## Proof

`diagramExistence_of` derives the statement from
`DiagramMatchingTransportStatement` and `DiagramRemovalStatement`. Then
`diagramExistence` applies it to the theorems `diagramMatchingTransport`
(module `Langlands.Endoscopy.Weighted.DiagramMatchingTransportProof`) and
`diagramRemoval` (module `Langlands.Endoscopy.Weighted.DiagramRemovalProof`).

- **Part 1, forward.** `DiagramExistence.forward` (module
  `Langlands.Endoscopy.Weighted.DiagramExistenceForward`) constructs a
  `DiagramFrame` that joins `gamma` and `δ` from a geometric pair. It uses
  `DiagramMatchingTransportStatement`.
- **Part 1, reverse.** The first part of `DiagramRemovalStatement` turns a frame
  joining `gamma` and `δ` into a geometric pair.
- **Part 2.** The second part of `DiagramRemovalStatement`, under the same
  hypotheses on `u₀` and `ε`, makes `O.diagramLocus gamma` empty whenever
  `O.diagramLocus ε` is empty. A rational regular `δ` with
  `O.GeometricPair gamma δ` would lie in `O.diagramLocus gamma` by part 1,
  which is impossible.

## Supporting modules

- `Langlands.Endoscopy.Weighted.DiagramExistenceDescent`: Galois descent of
  homomorphisms of affine smooth group schemes from their action on points.
- `Langlands.Endoscopy.Weighted.DiagramExistenceTorus`: the conjugate of a
  rational maximal torus by a point `m` over `F^sep` descends to a rational
  maximal torus when every Galois twist `m (σ • m)⁻¹` normalizes the points of
  the given torus.
- `Langlands.Endoscopy.Weighted.DiagramExistenceFixed`: the neutral fixed torus
  of a torus automorphism with a fixed regular direction.
- `Langlands.Endoscopy.Weighted.DiagramExistencePoints`: group identities and
  point-level lemmas for homomorphisms.
- `Langlands.Endoscopy.Weighted.DiagramExistenceForward`: the forward
  construction.
