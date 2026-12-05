# The torus defects of the full Steinberg group are central

The module `Langlands.Covering.BrylinskiDeligne.FullSteinbergCentralKernel`
proves that the full Steinberg group of integral Chevalley data is a central
extension of its full torus-defect quotient. The full Steinberg group is
defined by relations (A), (B) and (B′); the quotient adds torus
multiplicativity (C). The root system may be reducible and may have
components of rank one.

## Setting

`P` is a reduced root datum with finitely many roots, a base `b`, and a
character lattice that is finite free over \(\mathbb Z\). `D` is integral
Chevalley data on `P`, and `M` is a Chevalley model of `D` over a field
\(k\). The model only enters the proofs, through
`FullSteinbergGroup.torusWord_conj_rootGenerator`. Write `SD` for
`chevalleySteinbergData D .atLeastTwo`.

## Results

All in the namespace `Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup`:

- `torusWord_inv_conj_rootGenerator D M α β a u`: conjugation by
  \(h_\alpha(a)^{-1}\) scales \(x_\beta(u)\) by
  \(a^{-\langle\beta,\alpha^\vee\rangle}\). This is the inverse form of
  `FullSteinbergGroup.torusWord_conj_rootGenerator`, which gives
  \(h_\alpha(a)x_\beta(u)h_\alpha(a)^{-1}=x_\beta(a^{\langle\beta,\alpha^\vee\rangle}u)\)
  in the full Steinberg group (Steinberg, Lemma 37(d)).
- `torusDefect_commute_rootGenerator D M α a c β u`: the torus defect
  \(h_\alpha(a)h_\alpha(c)h_\alpha(ac)^{-1}\) commutes with \(x_\beta(u)\).
  Conjugation by it scales \(x_\beta(u)\) by
  \(a^nc^n(ac)^{-n}=1\), with \(n=\langle\beta,\alpha^\vee\rangle\).
- `torusDefect_mem_center D M α a c`: torus defects are central. The
  centralizer of a torus defect contains the root generators, which generate
  the group.
- `ker_toTorusDefectQuotient_le_center D M`: the kernel of
  `toTorusDefectQuotient SD` is central. It is the normal closure of the
  torus defects (`ker_toTorusDefectQuotient`), and the center is normal.
- `isCentralExtension_toTorusDefectQuotient D M`: `toTorusDefectQuotient SD`
  is a central extension (`IsCentralExtension`). It is surjective by
  `toTorusDefectQuotient_surjective`.

## Relation to the source

Steinberg's Theorem 10 concerns the group \(G'\) defined by (A), (B) and
(B′), and uses that its projection to the Chevalley group is a central
extension (Chapter 7, Example (a) after the definition of central
extensions, printed p. 47, which refers to Chapter 6). The Lean module
proves the corresponding statement for the projection onto the torus-defect
quotient directly from Lemma 37(d) in the full Steinberg group, without
relation (C).

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 6, Lemma 37, printed p. 44 (PDF p. 57); Chapter 7, definition of
  central extensions and Example (a), printed p. 47 (PDF p. 60), and
  Theorem 10, printed pp. 49–51 (PDF pp. 62–64).
