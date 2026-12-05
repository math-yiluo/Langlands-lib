# Matsumoto's existence theorem in rank at least two

The module `Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoExtensionProof`
proves

```
theorem pinnedHigherRankMatsumotoExtension :
    PinnedHigherRankMatsumotoExtensionStatement.{u, v}
```

for all universe levels `u` (the field) and `v` (the coefficient group). This is the
surjective half of Matsumoto's Theorem 5.10 (*Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, Ann. Sci. ÉNS 1969, printed p. 30, PDF p. 31). Let `G` be a split
simply connected group over an infinite field `k`, with an indecomposable root system of
rank at least two. Every Steinberg cocycle in symplectic type, and every Steinberg symbol in
the other types, with values in a commutative group `A`, is then the cocycle at the long
simple roots of a central extension of `G(k)` by `A`. The proposition is
`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoExtensionStatement`; its page
explains the realization condition `IsRealized`.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Where the construction lives

The extension follows Matsumoto's construction of §§6–7 (printed pp. 33–47). It is carried out
in the modules `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.*`, each with its own
page:

- Weyl group and matrix group: `WeylPerm` (the Weyl group as permutations of the roots,
  reduced words, braid relations), `MatrixWeyl`, `MatrixBraid` (Steinberg's Lemma 56(a) for
  the simple Weyl matrices), `WeylPart` (Tits's section `n : W → N`), `Bruhat`
  (`G = ⊔ U n U` with unique middle factor) and `MatrixTits` (the root-group part of
  Matsumoto's Lemma 7.2(b), `w(σ) x_β(v) w(σ)⁻¹ = x_α(v)` when `σ β = α`).
- The abstract construction: `CommutingActions` (a central extension from two commuting
  groups of permutations), `TorusCover` (a central extension `H` of the torus by `A` with
  Weyl operators: the input of §7), `RankOneLift`, `CoverSpace` (a version of Matsumoto's
  set `S` over `G` in coordinates `(t, σ)`, with left operators `λ` and right operators `ρ`
  covering translations by `n_α = w_α(1)`), `CoverMoves` and `Commutation`
  (`λ_α ρ_β = ρ_β λ_α` for all simple roots, the analogue of Matsumoto's calculation on
  printed p. 46, whose inputs are collected in his Lemma 7.2 on printed p. 45), and
  `Extension`. In `Extension` the left group `leftGroup D T hspan` is a central extension of
  the Chevalley group by `A`.
- The cocycle: `TorusOperators` and `Defect` (the torus defect in the left group), and
  `SteinbergLift`. For every lift `f` of the Steinberg group,
  `f(h_α(a) h_α(b) h_α(ab)⁻¹)` is the included value of `c_α(b, a)⁻¹`, where `c_α` is the
  Steinberg cocycle of the torus cover at `α`.
- The two torus covers (Matsumoto §6): `TorusExt` and `CorootModel` (the common frame), then
  `BilinearModel` and `SymplecticModel`. `BilinearModel` gives `bilinCover`, built from a
  Steinberg symbol `s` and an integer bisector; its cocycle at `α` is `s^{Q_α}`.
  `SymplecticModel` gives `epsCover`, built from a Steinberg cocycle in type `C_n`; its
  cocycle at the long simple root is the given cocycle.
- `CartanFacts` (the symmetrizer and odd entries of the non-symplectic Cartan matrices, from
  the classification) and `Realization`. `realization_of_cover` transports the extension to
  `rationalPoints G` and obtains the homomorphism from the Steinberg group.

## The proof

Fix `k`, `G`, the pinning `p`, the Chevalley model `M` and the commutative group `A`.

1. **Coroot span.** `splitSimplyConnectedCorootSpan` shows that the simple coroots of `p`
   span the cocharacter lattice (`hspan`), because `G` is simply connected.
2. **Universality.** The Library theorem `pinnedHigherRankSteinbergUniversal`, at levels
   `.{max u v, u}`, applies because `k` is infinite. It says that the pinned Steinberg
   projection `pinnedSteinbergProjection p M .atLeastTwo` is a universal central extension
   for groups in `Type (max u v)`.
3. **A unit with `s² ≠ 1`.** `exists_sq_ne_one` gives one, since `k` is infinite.
   `realization_of_cover` uses it to compute the torus defect.
4. **Reduction to torus covers.** Let `T` be a torus cover of `p.base` over `k` with
   coefficients `A`, and `c : kˣ → kˣ → A`. Assume that `(c_α(b, a))⁻¹ = c(a, b)` for every
   long simple root `α`, where `c_α` is the cocycle of `T` at `α`. Then `IsRealized c` holds.
   Indeed, `realization_of_cover p M hspan hU T hs` gives a group `E` of type
   `Type (max u v)` with `incl : A →* E`, `q : E →* rationalPoints G` and `f`. The map
   `incl` is injective, `q` is surjective, `q.ker = incl.range` lies in the center, and
   `q ∘ f` is the Steinberg projection. Moreover
   `f(torusDefect α a b) = incl((c_α(b, a))⁻¹)` for every simple root `α`. At a long simple
   root the hypothesis turns this into `incl(c(a, b))`.
5. **Cartan matrix.** The entries of `p.base.cartanMatrix` are the pairings
   `p.rootDatum.pairing i j` of simple roots (`algebraMap_pairingIn`).

**Symplectic type.** Suppose the Cartan matrix is `CartanMatrix.C n` after a reindexing
`e : p.base.support ≃ Fin n`, and let `c` be a Steinberg cocycle. Take
`T = epsCover hspan e hC c.transposeInv`, where `c.transposeInv (a, b) = c(b, a)⁻¹`. Let `α`
be a long simple root. If `e α + 1 < n`, then `α` is short in the sense of `ShortIdx`, by
`shortIdx_C` transported along `e` (`ShortIdx.of_hasCartanMatrix`). `not_long_of_shortIdx`
then contradicts longness. Hence `e α + 1 = n`, and `epsCover_cocycle_long` gives
`c_α = c.transposeInv`. So `(c_α(b, a))⁻¹ = c(a, b)`, and step 4 applies.

**Other types.** Let `s` be a Steinberg symbol. The Cartan matrix is of finite type
(`pairing_isFiniteCartan`), indecomposable, of size at least two and not of type `C_n`. So
`cartanData_of_not_symplectic`, which rests on the classification of finite Cartan matrices,
gives `Q : p.base.support → ℤ` with three properties:

- `Q_i M_{ij} = Q_j M_{ji}`;
- `Q_i = 1` unless `i` is short in the sense of `ShortIdx`;
- every row of `M` has an odd entry.

Order the simple roots by `Fintype.equivFin`, and let `D = orderBisector r Q M` be the
bisector of the symmetric form `Q_a M_{ad}`. It is `Q_d` on the diagonal, `Q_e M_{ed}` below
the diagonal and `0` above it. `orderBisector_add` gives `D_{da} + D_{ad} = Q_a M_{ad}`, and
`orderBisector_eq_zero` gives `D_{ac} = 0` whenever `M_{ac} = 0`. These are the hypotheses of
`bilinCover hspan s Q D`. Take `T = bilinCover hspan s Q D hD hD0 hodd`.
`bilinCover_cocycle` gives `c_α(b, a) = s(b, a)^{Q_α}`. At a long simple root `Q_α = 1`:
otherwise `α` would be short and `not_long_of_shortIdx` would contradict longness. The
symbol is antisymmetric (`SteinbergSymbol.swap`), so `(c_α(b, a))⁻¹ = s(b, a)⁻¹ = s(a, b)`,
and step 4 applies.

## Relation to Matsumoto's proof

In §6 Matsumoto studies a central extension of the extended Weyl group `N_Z` (Lemma 6.1,
Theorem 6.3, printed pp. 33–36). From the cocycle he builds a central extension of the torus
with automorphisms `θ_α` (Lemma 6.5, printed p. 38) and an extension of the torus normalizer
(Lemma 6.6, printed p. 39). He then defines the group `E` of operators on the set `S` of
pairs over `G(k)` (printed p. 40) and concludes the proof of Theorem 5.10 at the end of §6
(printed p. 43) with Lemma 6.11(d): the kernel of `E → G(k)` is `λ(A)` and the Steinberg
cocycle at each simple root is `λ ∘ c_α`. This uses Lemma 6.8 (printed p. 41): in rank one,
`E` is a central extension with the given cocycle (6.8(a)), and in rank two the operators
`λ_α` satisfy the relations (W1) and (W2) (6.8(b)). §7 proves Lemma 6.8: `E` commutes with
the conjugate group `E*` (printed pp. 43–46; the calculation for the types `A₁`, `A₂` and
`C₂` is on printed p. 46, with the inputs of Lemma 7.2 on printed p. 45), which gives 6.8(b)
on printed p. 46, and 6.8(a) follows on printed p. 47. The
construction here follows the route of §§6–7. It proves the commutation and computes the
cocycle for a group of any rank directly, without Lemmas 6.8–6.11 (printed pp. 41–43), by
which Matsumoto passes from ranks one and two to general rank through the subgroups
attached to subsets of the simple roots, the Bruhat cells and the Weyl relations. The other
differences are these:

- The torus cover with Weyl operators (`TorusCover`) replaces Matsumoto's extensions of
  `N_Z` and of the torus normalizer. The braid relations of its Weyl operators are checked
  on explicit lifts. Accordingly the points of the set `S` carry coordinates
  `(t, σ) ∈ H × W` in place of Matsumoto's `ñ ∈ Ñ`, and the representatives used in the
  commutation keep a general torus coordinate.
- The operators use other conventions. With `n_α = D.wn α = w_α(1)`, the left Weyl operator
  covers left multiplication by `w_α(1)`, whereas Matsumoto's `λ_α` covers left
  multiplication by `w_α(-1)` (printed p. 40). The right operators are defined directly by
  the Bruhat dichotomy, covering right multiplication by `w_β(1)` and by `u ∈ U⁺`, whereas
  Matsumoto defines them as `ρ = ι λ ι` through the inversion `ι[g, ñ] = [g⁻¹, ñ⁻¹]`
  (printed p. 44) and compares `λ_α` with `ρ_β⁻¹` (printed p. 46). The torus operators
  `θ_α = refl α` play the role of the inverses of Matsumoto's `θ_α` of Lemma 6.5(a)
  (printed p. 38), with the correction factor on the left of the lift instead of the right;
  the two differ by a central factor (see the page of `TorusCover`).
- Outside symplectic type the cover is the bilinear cover of a Steinberg symbol, given by an
  integer bisector of the Weyl-invariant form. This treats the types `B_n`, `F_4` and `G_2`
  directly, where Matsumoto restricts from a simply laced group (Lemma 6.4, printed p. 37).
- In symplectic type the cover uses coordinates `ε_i` adapted to `C_n`. The Weyl group acts
  there by signed permutations.
- The homomorphism from the Steinberg group into the extension is not built by hand. It
  comes from Steinberg's universality theorem (*Lectures on Chevalley Groups*, Chapter 7,
  Theorem 10), in the form `pinnedHigherRankSteinbergUniversal`. The uniqueness in the
  universal property makes it a lift in the sense of `Sset.IsLift`, whose values on the
  torus defects `SteinbergLift` computes.

## Sources

- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62 (PDF page = printed page + 1):
  Theorem 5.10, printed p. 30 (the statement); §6, printed pp. 33–43 (Lemma 6.4 and the
  torus cover, printed pp. 37–38; Lemma 6.5, printed p. 38; the set `S` and the group `E`,
  printed p. 40; Lemmas 6.7–6.11 and the conclusion, printed pp. 40–43; the length function
  and Lemma 6.2(d), printed pp. 33–34); §7, printed pp. 43–47 (the inversion `ι` and the
  right operators, printed pp. 43–44; Lemma 7.1 and Tits's representatives, printed p. 44;
  Lemma 7.2, printed p. 45; the commutation calculation, printed p. 46; the cocycle in rank
  one, printed p. 47).
- R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS 2016
  (PDF page = printed page + 13): Chapter 7, Theorem 10 and its proof, printed pp. 49–51
  (universality, through `pinnedHigherRankSteinbergUniversal`); Lemma 56(a), printed p. 87,
  Theorem 4, printed p. 25, and Theorem 4′, printed p. 26 (used in the modules
  `MatrixBraid`, `MatrixWeyl` and `Bruhat`).
