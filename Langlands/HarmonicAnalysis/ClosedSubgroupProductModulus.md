# Haar moduli of closed subgroups along a product decomposition

Let `G` be a locally compact nonarchimedean topological group.

* `isMulRightInvariant_haar_of_isUnimodularModulus`: if `U` is a closed subgroup with
  `Aubert.General.IsUnimodularModulus U hU` (conjugation by every `u ∈ U` has Haar modulus
  one on `U`), then Haar measure on `U` (for the Borel σ-algebra) is right invariant.
  Proof: `x ↦ x g` is `x ↦ g (g⁻¹ x g)`, the conjugation by `g⁻¹` followed by a left
  translation; the conjugation preserves Haar measure since its modulus is one, and the
  left translation preserves it.

* `closedRestrictCharacter_eq_mul_of_decomposition`: assume moreover that `G` is Hausdorff
  and second countable, that `A, V ≤ U` are closed subgroups such that `e : A × V ≃ₜ U` with
  `e (a, v) = a v⁻¹` is a homeomorphism, and that a subgroup `M` normalizes `U`, `A` and `V`.
  Then for `m ∈ M`
  `δ_U(m) = δ_A(m) · δ_V(m)`, where `δ_H = HaarModulus.closedRestrictCharacter H hH M _` is
  the Haar modulus of conjugation by `m` on `H`.
  Proof: view `A` and `V` as subgroups of `U` (`Subgroup.subgroupOf`), apply
  `mulEquivHaarChar_eq_mul_of_decomposition` (module `ProductDecompositionModulus`) to
  conjugation by `m` on `U` and its restrictions, using the right invariance from the first
  item; the moduli of the restrictions agree with those of conjugation on `A` and `V`
  themselves by `Aubert.General.mulEquivHaarChar_trans_symm`.

These are standard properties of modular functions (Bourbaki, *Intégration*, Ch. VII, §1
and §2); they are used to compute the modulus of the intersection of two unipotent radicals
in the Jacquet module of a principal series.
