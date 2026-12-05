# Retractions and clopen subsets over a henselian pair

Module `Langlands.RingTheory.HenselianTensorLift`, namespace
`Langlands.RingTheory`. It proves commutative algebra about henselian pairs that
is used to show that, over a henselian trait `Spec A` with residue field `k`,
the base change `Spec (A ⊗[k] C)` of a w-contractible ind-étale `k`-algebra `C`
behaves like a weakly contractible object whose clopen pieces all meet the
closed fibre.

## Lifting along a henselian pair

Let `(R, J)` be a henselian pair (`HenselianRing R J`) with `⨅ i, J ^ i = ⊥`.

- `existsUnique_lift_of_etale`: for an étale `R`-algebra `D`, every `R`-algebra
  map `σ : D ⟶ R ⧸ J` has a unique lift `τ : D ⟶ R` with
  `(Ideal.Quotient.mkₐ R J).comp τ = σ`. Existence is
  `Algebra.Smooth.exists_lift_of_henselianRing` of the weil-conjectures package
  (Stacks Project, Lemma 15.13.3, Tag 0H74: maps from a smooth algebra to `A/I`
  lift along a henselian pair). Uniqueness: two lifts agree modulo `J`, hence
  modulo every `J ^ i` because `D` is formally unramified
  (`Algebra.FormallyUnramified.ext_of_iInf`), hence agree since
  `⨅ i, J ^ i = ⊥`.
- `exists_lift_of_indEtale`: the same existence for an ind-étale `R`-algebra
  `T`. Write `T` as a filtered colimit of étale `R`-algebras
  (`Algebra.IndEtale.exists_colimitPresentation`), lift on each stage, and note
  that by uniqueness the lifts form a cocone; its descent is the lift.
- `exists_retraction_of_henselianRing`: let `R ⟶ C` be surjective with kernel
  `J`, and suppose every faithfully flat ind-étale `C`-algebra has a ring
  retraction. Then every faithfully flat ind-étale `R`-algebra `T` has one: a
  retraction `r` of `C ⊗[R] T` gives the `R`-algebra map `T ⟶ C ≅ R ⧸ J`,
  `t ↦ r(1 ⊗ t)`, and its lift `T ⟶ R` from `exists_lift_of_indEtale` is an
  `R`-algebra map, hence a retraction.

## Clopen subsets over a henselian pair

- `exists_le_of_isClopen`: let `(A, I)` be a henselian pair and `B` an integral
  `A`-algebra. Every nonempty open and closed subset of `Spec B` contains a
  prime containing `I B`. Such a subset is `D(e)` for an idempotent `e`
  (`PrimeSpectrum.isClopen_iff_mul_add`). If the image of `e` in `B ⧸ I B` were
  nilpotent, it would be zero, and `e` and `0` would be two idempotent lifts of
  `0`; by uniqueness of idempotent lifts
  (`Algebra.existsUnique_isIdempotentElem_of_henselianRing`; Stacks Project,
  Lemma 15.11.6, Tag 09XI) `e = 0` and `D(e)` would be empty. So some prime of
  `B ⧸ I B` misses the image of `e`, and its preimage in `B` lies in `D(e)` and
  contains `I B`.

## Tensor products with a residue map

Let `k` be a field, `A` a commutative `k`-algebra with a `k`-algebra map
`ε : A ⟶ k`, and `C` a commutative `k`-algebra.

- `tensorResidue ε C : A ⊗[k] C →ₐ[k] C` is the residue map
  `a ⊗ c ↦ ε(a) c` (`tensorResidue_tmul`). It is surjective
  (`tensorResidue_surjective`).
- `ker_tensorResidue`: its kernel is the extension `(ker ε)(A ⊗[k] C)` of
  `ker ε`. One inclusion is `tensorResidue_tmul`; for the other,
  `sub_tmul_tensorResidue_mem` shows `x - 1 ⊗ tensorResidue ε C x ∈ (ker ε)(A ⊗[k] C)`
  for every `x`, checking on pure tensors
  `a ⊗ c - 1 ⊗ ε(a) c = (a - ε(a)) · (1 ⊗ c)`.
- `iInf_map_pow_eq_bot`: if `⨅ i, (ker ε) ^ i = ⊥`, then
  `⨅ i, ((ker ε)(A ⊗[k] C)) ^ i = ⊥`. `A ⊗[k] C` is a free `A`-module with the
  basis `Algebra.TensorProduct.basis A b` coming from a `k`-basis `b` of `C`, and
  the coordinates of an element of `I (A ⊗[k] C) = I • ⊤` lie in `I`
  (`Ideal.smul_top_eq_map`, `Submodule.smul_induction_on`); apply this to
  `I = (ker ε) ^ i` (`Ideal.map_pow`).

Assume now that `A` is henselian along `ker ε` and `C` is integral over `k`. Then
`A ⊗[k] C` is integral over `A`, so it is henselian along `(ker ε)(A ⊗[k] C)` by
`henselianRing_of_isIntegral` of the weil-conjectures package (Stacks Project,
Lemma 15.11.8, Tag 09XK).

- `exists_retraction_tensor`: if moreover `⨅ i, (ker ε) ^ i = ⊥` and every
  faithfully flat ind-étale `C`-algebra has a ring retraction, then so does
  every faithfully flat ind-étale `A ⊗[k] C`-algebra. This is
  `exists_retraction_of_henselianRing` for the pair
  `(A ⊗[k] C, (ker ε)(A ⊗[k] C))` and the surjection `tensorResidue ε C`, with
  `ker_tensorResidue` and `iInf_map_pow_eq_bot`.
- `exists_comap_eq_of_isClopen`: every nonempty open and closed subset of
  `Spec (A ⊗[k] C)` contains a prime whose preimage in `A` is `ker ε`. By
  `exists_le_of_isClopen` it contains a prime containing `(ker ε)(A ⊗[k] C)`; its
  preimage in `A` is a proper ideal containing the maximal ideal `ker ε`
  (`ε` is surjective since it is a `k`-algebra map onto `k`).

## Ind-étale algebras over a field

- `isIntegral_of_indEtale`: an ind-étale algebra `C` over a field `k` is
  integral over `k`. Every element of `C` comes from an étale stage of a
  colimit presentation (`Types.jointly_surjective_of_isColimit` after
  forgetting to types), an étale algebra over a field is finite
  (`Algebra.FormallyUnramified.finite_of_free`), and images of integral
  elements are integral.
