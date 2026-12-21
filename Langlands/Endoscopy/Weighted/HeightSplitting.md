# Splitting a family at zero by an exponential factor

Module `Langlands.Endoscopy.Weighted.HeightSplitting`. It states the Euclidean form of
Waldspurger's formula 4.7(4) and derives formula 4.7(5) from it. The setting and notation are
those of [`(G, M)`-families](../../LinearAlgebra/GMFamilies.md) and of the weights in
[the twisted unit integral](TwistedUnitIntegral.md). `R` is a root set in a Euclidean space `E`,
`a = 𝔞_M` is a Levi space, chambers and faces are recorded by their sets of positive roots, and
a point `λ = iΛ` of `i𝔞_M^*` is written by `Λ : StrongDual ℝ a`.

## Source

J.-L. Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales
pondérées*, Ann. Inst. Fourier 59 (2009), registered as
`waldspurger-2009-changement-integrales-ponderees`, §4.7, printed pp. 1783–1784. Waldspurger
restates there results of Arthur on `(G, M)`-families. Arthur's function `c'_Q` is defined in
Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), §6. The Library's formula
for it is `GMFamily.dPrime`, which is (17.7) of Arthur's *An introduction to the trace formula*
(2005).

Waldspurger only uses families `c_P(λ) = e^{−⟨λ, H_P⟩}` of points `H_P ∈ 𝔞_M`. For such a
family `c₂` and a face `Q'`, the projection `H_{2,Q'}` of `H_{2,P}` to `𝔞_{Q'}` does not depend on
the chamber `P ⊇ Q'`. Arthur's number `c'_{2,Q'}` depends only on `H_{2,Q'}`, and Waldspurger
writes it `u_{Q'}(H_{2,Q'})`. For a parabolic `Q` he defines `(Q, M)`-families, indexed by the
chambers `P ⊆ Q`, and obtains for every `Q' ∈ 𝓕^Q(M)` a function `u^Q_{Q'}` on `𝔞_{L'}` with
`u^Q_Q = 1`, such that for `(Q, M)`-families `c₁` and `c₂`, with `c₂` attached to points
`H_{2,P}`:

  (4) `c_M = ∑_{Q' ∈ 𝓕^Q(M)} c^{Q'}_{1,M} u^Q_{Q'}(H_{2,Q'})`, where `c = c₁c₂`.

Applied to the weight families of `g₁` and `g₁g₂` this gives

  (5) `v^Q_M(g₁g₂) = ∑_{Q' ∈ 𝓕^Q(M)} v^{Q'}_M(g₁) u^Q_{Q'}(H_{Q'}(g₁g₂) − H_{Q'}(g₁))`.

A `(Q, M)`-family is the same as an `(L_Q, M)`-family, where `L_Q` is the Levi component of `Q`.
The chambers `P ⊆ Q` correspond to the chambers `P ∩ L_Q`, and the faces `Q' ⊆ Q` correspond to
the faces `Q' ∩ L_Q`. The module therefore states (4) for `(G, M)`-families and an arbitrary root
set. Waldspurger's relative form is the instance in which `R` is replaced by the root set
`leviRoots R Q` of `L_Q`.

## Definitions

- `IsOrthogonalHeights R a H`: `H : Finset E → a` is a `(G, M)`-orthogonal set (Arthur 2005,
  p. 94). For chambers `S`, `S'` adjacent along the restricted root vector `v`, `H S − H S'` is a
  real multiple of `v`. No sign is imposed; the positive orthogonal sets of
  `GMFamily.IsPositiveOrthogonalSet` are the special case with a nonnegative multiple.
- `familyZeroValue R a c` is the number `c_M = c_M(0)` of a family `c`. It is the limit at `0` of
  `cM R a c` along `weightRegular R a`, the parameters at which no `θ_P` vanishes.
  `twistedWeight_eq_familyZeroValue` records that `twistedWeight R a H` is this number for the
  family `heightFamily a H`, which is `P ↦ exp(−iΛ(H_P))`. The number `c^Q_M` of Arthur's
  formula, `GMFamily.cQM R a c Q`, is the family sum of the root set `leviRoots R Q` at
  `S ↦ c (Q ∪ S)`. Its number is therefore written `familyZeroValue (leviRoots R Q) a
  (fun S => c (Q ∪ S))`.
- `primeRegular R a Q`: the parameters at which none of the denominators `θ̂_Q^{Q'}` and
  `θ_{Q'}` of `GMFamily.dPrime R a d Q` vanishes, for the faces `Q' ⊆ Q` (as sets of positive
  roots, so `Q'` is the larger group).
- `splittingFunction R a Q X` is Waldspurger's `u_Q(X)`. For `X ∈ 𝔞_M` take the family
  `heightFamily a (fun _ => X)`, with every chamber at the point `X`. The value is the limit at
  `0` of its `dPrime` at `Q` along `primeRegular R a Q`. In `dPrime` the family appears only
  through `famRestrict`, at the parameters `paramProj a (faceSpace R a Q') Λ`. For this family
  those terms are `exp(−iΛ(X_{Q'}))`, where `X_{Q'}` is the projection of `X` to
  `𝔞_{Q'} ⊆ 𝔞_Q`. So the value depends on `X` only through its projection to `𝔞_Q`.
- `faceHeight R a H Q` is `H_P` for a chamber `P ⊇ Q` chosen by `Classical.choose`, and `0` if
  there is none. In the statement it is used only as the argument of `splittingFunction R a Q`.
  There only its projection to `𝔞_Q` enters, which is Waldspurger's `H_Q` when `H` is an
  orthogonal set.
- `relativeSplittingFunction R a Q Q' X` is Waldspurger's `u^Q_{Q'}(X)`, defined as
  `splittingFunction (leviRoots R Q) a (Q' ∩ leviRoots R Q) X`, the function `u` of `L_Q` at the
  face of `L_Q` cut out by `Q'`.

## Statement

`SplittingAtZeroStatement` is formula (4) for `(G, M)`-families. Let `R` be a root set, `a` a
Levi space, `c` a `(G, M)`-family and `H` a `(G, M)`-orthogonal set. Then

`familyZeroValue R a (familyMul a c (heightFamily a H))
   = ∑_{Q ∈ faces R a} familyZeroValue (leviRoots R Q) a (fun S => c (Q ∪ S))
       · splittingFunction R a Q (faceHeight R a H Q)`.

The face `Q = ∅` is `G` itself. Its term is `c_M · u_G`, and `splittingFunction_empty` shows
`u_G = 1`. For a chamber `Q ∈ 𝓟(M)` the Levi component is `M`, and the term corresponds to
Arthur's `c_Q(0) u_Q(H_Q)`.

Arthur's splitting formula (Lemma 17.4 of Arthur 2005) is `GMFamily.SplittingFormulaStatement`,
proved in the Library as `GMFamily.splittingFormula`. It is the identity of the two sides as
functions, off finitely many hyperplanes. Formula (4) is its value at `λ = 0`. The proof of that
passage needs, besides `GMFamily.smoothExtension`, that each `d'_Q` of an exponential family has a
limit at `0`. This file does not prove that.

## Proved results

- `heightFamily_add`: `heightFamily a (H + K)` is the product family of `heightFamily a H` and
  `heightFamily a K`.
- `isFamily_heightFamily_of_orthogonalHeights`: the exponential family of an orthogonal set
  is a `(G, M)`-family (`GMFamily.IsFamily`).
- `empty_mem_faces`, `thetaHat_empty`, `theta_empty`: `∅ ∈ 𝓕(M)`, and `θ̂` and `θ` of the empty set
  of roots are `1`.
- `splittingFunction_empty`: `u_G = 1`, that is `splittingFunction R a ∅ X = 1` for every `X`.
  At `Q = ∅` the only face in the sum `dPrime` is `∅`, both denominators are `1`, and the term is
  `exp(−iΛ(X_G))`, a continuous function of `Λ` with value `1` at `0`.
- `twistedWeight_add_of_splitting`: formula (5) follows from `SplittingAtZeroStatement`. For
  orthogonal sets `H` and `K`,
  `twistedWeight R a (H + K) = ∑_{Q} twistedWeight (leviRoots R Q) a (fun S => H (Q ∪ S)) ·
  splittingFunction R a Q (faceHeight R a K Q)`.
  Waldspurger's (5) is the instance with heights `H_P(g₁)` and `K_P = H_P(g₁g₂) − H_P(g₁)`, and
  with the root set of `L_Q` in place of `R`.
