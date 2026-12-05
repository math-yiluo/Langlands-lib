# A localized quotient that agrees with a smooth complete intersection

The module `Langlands.RingTheory.Smooth.QuotientAwaySmooth` proves one theorem, in the namespace
`Langlands.RingTheory`. It turns a smooth complete intersection `A_g ⧸ (h₁, …, h_r)` that
already kills an ideal `I` (after inverting one more element) into a smooth basic open of
`Spec (A ⧸ I)`.

## Main result

```lean
theorem isStandardSmoothOfRelativeDimension_away_quotient {n r : ℕ} (I : Ideal A) (g a : A)
    (h : Fin r → A) (hhI : ∀ j, h j ∈ I)
    (hR : Algebra.IsStandardSmoothOfRelativeDimension n k
      (Localization.Away g ⧸
        Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j))))
    (ha : ∀ G ∈ I, Ideal.Quotient.mk
        (Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j)))
        (algebraMap A (Localization.Away g) (a * G)) = 0) :
    Algebra.IsStandardSmoothOfRelativeDimension n k
      (Localization.Away (Ideal.Quotient.mk I (g * a)))
```

Here `k` is a commutative ring and `A` a commutative `k`-algebra. In words: let
`R = A_g ⧸ (h₁, …, h_r)` with all `h_j ∈ I`, and suppose `R` is standard smooth of relative
dimension `n` over `k`. If `a ∈ A` kills the image of `I` in `R`, then the localization of
`A ⧸ I` at the class of `g a` is standard smooth of relative dimension `n` over `k`.

This is standard commutative algebra, with no specific literature source. It is the last step of a
Jacobian-criterion argument. The Jacobian criterion gives the smooth complete intersection `R`
cut out by some elements of `I`. A separate argument shows that the remaining elements of `I`
are killed by some `a` that does not vanish at the point considered. Then `A ⧸ I` is smooth near
that point.

## Proof

Write `S` for `A ⧸ I` localized at the class of `g a`, and `R'` for `R` localized at the image of
`a`. The proof builds mutually inverse ring maps between `S` and `R'`.

- `S → R'`. The map `A → R → R'` kills `I`: for `G ∈ I` the image of `a G` in `R` is zero, and
  `a` becomes a unit in `R'`. So it factors through `A ⧸ I`. It sends `g a` to a unit, since `g`
  is a unit in `A_g` and `a` is a unit in `R'`. Hence it extends to `S`
  (`IsLocalization.Away.lift`).
- `R' → S`. The image of `g a` is a unit in `S`, so the images of `g` and of `a` are units too.
  The map `A → A ⧸ I → S` therefore extends to `A_g`. It kills every `h_j`, because `h_j ∈ I`,
  so it factors through `R`. It sends `a` to a unit, so it extends to `R'`.

Both composites are the identity. This follows from the uniqueness of maps out of a localization
(`IsLocalization.ringHom_ext`) and out of a quotient (`Ideal.Quotient.ringHom_ext`), since all
the maps agree on the images of elements of `A`. The map `S → R'` commutes with the structure
maps from `k`, so the two maps give a `k`-algebra isomorphism `S ≃ₐ[k] R'`.

Finally, `R'` is a localization of `R` away from one element. It is therefore standard smooth of
relative dimension `0` over `R` (`IsStandardSmoothOfRelativeDimension.localization_away`), and
hence of relative dimension `0 + n = n` over `k` (`IsStandardSmoothOfRelativeDimension.trans`).
The isomorphism transfers this to `S` (`IsStandardSmoothOfRelativeDimension.of_algEquiv`).
