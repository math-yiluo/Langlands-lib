# Coxeter systems from a length function with the exchange property

Module `Langlands.Group.CoxeterOfExchange`. It constructs a Coxeter system from
exchange and proves that braid relations suffice to evaluate reduced words
in a monoid.

## Exchange hypotheses

`Langlands.Group.exists_coxeterSystem_of_exchange`. Let `W` be a group, `B` a type,
`s : B → W` and `N : W → ℕ`. For a word `x : List B` write `π x = (x.map s).prod`. Assume:

- `mul_self`: `s b * s b = 1` for every `b`;
- `injective`: `s` is injective;
- `one`: `N 1 = 0`;
- `mul_simple`: for all `w` and `b`, either `N (w * s b) = N w + 1` or
  `N (w * s b) + 1 = N w`;
- `exchange` (right exchange property): if `N (π x * s b) < N (π x)`, then some index
  `k < x.length` satisfies `π x * s b = π (x.eraseIdx k)`;
- `generates`: every `w : W` is `π x` for some word `x`.

Then there are a Coxeter matrix `Mx : CoxeterMatrix B` and a Coxeter system
`cs : CoxeterSystem Mx W` such that

- `Mx a b = orderOf (s a * s b)` for all `a` and `b`;
- `cs.simple b = s b` for every `b`;
- `cs.length w = N w` for every `w`.

The exchange hypothesis applies to all words. The root-pairing proof
establishes it in this form.

## Evaluation in a monoid

Let \(M\) be a monoid and \(t:B\to M\) a family of elements. The predicate
`Langlands.Group.SatisfiesBraidRelations s t` equates the two alternating
products in \(t(a),t(b)\) of length \(\operatorname{ord}(s(a)s(b))\) for
each \(a,b\). The individual squares \(t(a)^2\) can be arbitrary.

Assume the exchange hypotheses above and `SatisfiesBraidRelations s t`.
`Langlands.Group.wordProd_eq_of_exchange_of_braid` shows that any two
words of length \(N(w)\) with product \(w\) in \(W\) have equal products
in \(M\) under \(t\).

## Provenance

The exchange characterization uses a given length function \(N\), as in the
root-pairing application. The monoid formulation is the reduced-word assertion
in Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Lemma 6.2(d), printed p. 34 (PDF p. 35), expressed using the
orders of products of simple involutions. Banks, Levy and Sepanski
use it for the Weyl lifts in §2, Lemma 2, printed p. 141 (PDF p. 11), of
*Block-compatible metaplectic cocycles*.
[Matsumoto](https://doi.org/10.24033/asens.1174),
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131)

## Proof as implemented

The hypotheses are bundled in the private structure `Hyp s N`, and `wp s x` denotes `π x`.

1. **Length estimates.** By induction on words, `N (w * π y) ≤ N w + y.length`, so
   `N (π x) ≤ x.length` (`mul_wp_le`, `wp_le`). Every `w` is `π y` for a word `y` with
   `y.length = N w` (`exists_word`). This uses induction from the right on a generating word:
   if `N` drops, the exchange property deletes a letter. Hence `N (u * v) ≤ N u + N v`. A word
   `x` is *reduced* (`Red`) when `N (π x) = x.length`. Prefixes and suffixes of reduced words
   are reduced (`red_append`).
2. **The Coxeter matrix.** `cmat` is the matrix `orderOf (s a * s b)`. It is symmetric because
   `(s a * s b)⁻¹ = s b * s a`. Its diagonal is `1` by `mul_self`, and off the diagonal it is
   `≠ 1` because `s` is injective.
3. **Matsumoto's lemma** (`good`). Let `πM` be the word product in the target monoid.
   Two reduced words of the same length `q` with the same product in `W` have
   the same product `πM`. The proof is by strong induction on `q`. A counterexample of length
   `q` is a pair `Bad q u v`. By the induction hypothesis, its two words cannot share their
   first or their last letter (`not_bad_cons`, `not_bad_append`).
   - `bad_tail` is the key step. From `Bad q u (v ++ [t])` it produces
     `Bad q (u.tail ++ [t]) u`. Since `π u * s t = π v` is shorter, exchange deletes a letter
     `k` of `u`. The word `u.eraseIdx k ++ [t]` is reduced, has product `π u`, and has a
     different `πM`-product from `u`. If `k ≠ 0` it would share its first letter with `u`, so
     `k = 0`.
   - `bad_iter` iterates `bad_tail`, starting from a counterexample `(x0 ++ [b], y0 ++ [a])`.
     After `q` steps both words are alternating words `altFrom a b q` and `altFrom b a q`.
   - `not_bad_alt` rules this out. Equal products give `(s a * s b) ^ q = 1`, so the order `m`
     of `s a * s b` divides `q`. If `q ≥ 2m`, the alternating word of length `q` would have the
     same product as a shorter one, contradicting reducedness. So `q = m = cmat a b`, and the
     two alternating words are the two sides of the supplied braid relation, using
     `altFrom_eq_alternatingWord`.
4. **Every element of the Coxeter group has a reduced representative** (`exists_red`). The
   proof is by induction on a word. Here the target monoid is the Coxeter group
   `(cmat h).Group` and `CoxeterSystem.wordProd_braidWord_eq` supplies its braid
   relations. When `N` drops, exchange together with Matsumoto's lemma shows that
   the shorter word has the same product in this group.
5. **Assembly.** The lift `φ : (cmat h).Group →* W` with `φ (simple b) = s b` exists because
   `(s a * s b) ^ orderOf (s a * s b) = 1`. It is injective: if `φ g = 1`, write
   `g = πG z` with `z` reduced, so `z.length = N 1 = 0`. It is surjective by `generates`.
   The Coxeter system is `cs := ⟨(MulEquiv.ofBijective φ _).symm⟩`, so `cs.simple b = s b`.
   Finally `cs.length w = N w`. One inequality comes from a word of length `N w` given by
   `exists_word` together with `CoxeterSystem.length_wordProd_le`. The other comes from a
   `cs`-reduced word `ω` (`CoxeterSystem.exists_isReduced`) together with
   `N (π ω) ≤ ω.length`.
