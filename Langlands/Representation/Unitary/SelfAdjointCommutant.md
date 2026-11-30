# Schur's lemma for a self-adjoint set of bounded operators

Module `Langlands.Representation.Unitary.SelfAdjointCommutant`, namespace `Langlands.Analysis`.

Let `E` be a nonzero complex Hilbert space and `S` a set of bounded operators on `E` that is closed
under adjoints and irreducible: the only closed subspaces `W` of `E` with `a w ∈ W` for all
`a ∈ S` and `w ∈ W` are `0` and `E`. Then every bounded operator commuting with every element of
`S` is a scalar multiple of the identity. For the set of operators `π(x)` of a unitary
representation `π` this is Schur's lemma (Folland, Theorem 3.5(a)). The proof below uses only
that `S` is closed under adjoints, so the lemma applies to sets that are not the image of a
group, such as a set of Hecke operators together with their adjoints
(`Langlands.Hecke.exists_cornerCharacter_of_isIrreducibleSubrepresentation` in
`Langlands.Representation.Hecke.UnitaryCornerCharacter`).

| Declaration | Kind | Source |
| --- | --- | --- |
| `exists_eq_real_smul_of_isSelfAdjoint_of_commute` | theorem (proved) | Folland, proof of Theorem 3.5(a), self-adjoint case |
| `exists_eq_scalar_of_commute_of_star_mem` | theorem (proved) | Folland, Theorem 3.5(a), for a self-adjoint set |

## Statements

Throughout, `E` is a complex inner product space, complete, with `Nontrivial E`. An operator set
`S : Set (E →L[ℂ] E)` is *irreducible* in the sense of the hypothesis `hirr`: every closed
submodule `W` with `a w ∈ W` for all `a ∈ S`, `w ∈ W` is `⊥` or `⊤`.

- `exists_eq_real_smul_of_isSelfAdjoint_of_commute S hirr hA hcomm`: if `S` is irreducible and
  the self-adjoint operator `A` commutes with every element of `S`, then `A = r • id` for a real
  number `r`. This form does not need `S` to be closed under adjoints.
- `exists_eq_scalar_of_commute_of_star_mem S hS hirr B hB`: if `S` is closed under `star`
  (the adjoint, `hS`), is irreducible, and `B` commutes with every element of `S`, then
  `B = c • id` for a complex number `c`.

## Proofs

*Self-adjoint case.* The real spectrum of the self-adjoint operator `A` is nonempty
(`ContinuousFunctionalCalculus.spectrum_nonempty`). Suppose it contains two points `x < y`, and
let `t = (x + y) / 2`, `f(s) = max(t − s, 0)` and `g(s) = max(s − t, 0)`. By the continuous
functional calculus of Mathlib:

1. `f(A) ≠ 0` and `g(A) ≠ 0`, since `f(x) = t − x ≠ 0` and `g(y) = y − t ≠ 0` and two continuous
   functions with equal calculus agree on the spectrum (`eqOn_of_cfc_eq_cfc`);
2. `f(A) g(A) = (fg)(A) = 0`, since `fg = 0` on all of `ℝ`;
3. every `a ∈ S` commutes with `f(A)` (`IsSelfAdjoint.commute_cfc`), so the kernel of `f(A)` is a
   closed subspace invariant under `S`.

By irreducibility the kernel of `f(A)` is `0` or `E`. If it is `0`, step 2 gives `g(A) v = 0` for
every `v`, against step 1; if it is `E`, then `f(A) = 0`, against step 1. Hence the spectrum is a
single point `r`, and `A = r • id` (`CFC.eq_algebraMap_of_spectrum_subset_singleton`).

Folland's proof takes instead a spectral projection `χ_E(A)` of the spectral theorem; the
functions `f` and `g` above replace it by continuous functions, so only the continuous
functional calculus is used.

*General case.* Since `S` is closed under adjoints and `B` commutes with every `a ∈ S`, the
adjoint `B*` also commutes with every `a ∈ S` (take adjoints in `B a* = a* B`). Hence the real
part `(B + B*)/2` and the imaginary part `(B − B*)/(2i)` (Mathlib's `realPart` and
`imaginaryPart`) are self-adjoint and commute with `S`. By the self-adjoint case they are `r • id`
and `s • id`, and `B = realPart B + i • imaginaryPart B = (r + i s) • id`. This is the
decomposition `A = ½(T + T*)`, `B = (1/2i)(T − T*)` of Folland's proof.

## Sources

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`. Theorem 3.5 (Schur's
  lemma), p. 77 (PDF p. 90): a unitary representation `π` is irreducible if and only if its
  commutant `C(π)` contains only scalar multiples of the identity. The proof of (a) splits
  `T ∈ C(π)` into `½(T + T*)` and `(1/2i)(T − T*)` and uses the spectral projections of a
  self-adjoint element of `C(π)` that is not scalar, together with Proposition 3.4, pp. 76–77
  (PDF pp. 89–90): a closed subspace is invariant if and only if its orthogonal projection lies
  in `C(π)`. The module proves the direction "irreducible implies scalar commutant", for an
  arbitrary set of operators closed under adjoints in place of the operators of a unitary
  representation.
