# Products of the same-Levi integrals along unramified twists

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, §IV.1:

- p. 279 (proof of Théorème IV.1.1): for `P, P', P''` in `P(M)` with
  `d(P', P) = d(P', P'') + d(P'', P)`, where `d(P₁, P₂) = ♯(Σ_red(P₁) ∩ Σ_red(P̄₂))`, one has
  `U' ∩ Ū = (U'' ∩ Ū) · (U' ∩ Ū'')`, and the integral over `U ∩ U' \ U' ≃ U' ∩ Ū` is the
  iterated integral over `U' ∩ Ū''` and `U'' ∩ Ū`;
- p. 283, IV.1 (12): if `d(P', P) = d(P', P'') + d(P'', P)`, then
  `J_{P'|P}(π) = J_{P'|P''}(π) J_{P''|P}(π)`, as rational families in the compact picture.

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82, fixes the Haar measures on the
groups `N_{P'} ∩ N_P \ N_{P'}` through a Chevalley basis and the `ψ_F`-self-dual measure on
`F`. The multiplicativity (2.3.9) of the normalized operators of (2.3.8) (Proposition 2.3.1,
p. 83) rests on the product formula for the unnormalized operators `J_{P'|P}(π_λ)` with these
measures.

## Contents

`LeviParabolic.MeasuresCompatibleOn S d μ : Prop`, for a set `S` of parabolic
decompositions with Levi factor `M`, a function `d` on pairs and measures `μ Q Q'` on the
quotients `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}`. It asserts:

1. `μ Q Q` has total mass `1` for `Q` in `S`. The quotient `(N_Q ∩ N_Q) \ N_Q` is a point.
2. For `Q, Q', Q''` in `S` with `d Q Q'' = d Q Q' + d Q' Q''`, and every continuous
   `φ : G → [0, ∞]` invariant under left translation by `N_Q`:
   `∫ F d(μ Q Q'') = ∫ F' d(μ Q' Q'')`. Here `F` is a function on `(N_Q ∩ N_{Q''}) \ N_{Q''}`
   with `F [y] = φ(y)`, `F₁ y` is a function on `(N_Q ∩ N_{Q'}) \ N_{Q'}` with
   `F₁ y [x] = φ(x y)`, and `F'` is a function on `(N_{Q'} ∩ N_{Q''}) \ N_{Q''}` with
   `F' [y] = ∫ F₁ y d(μ Q Q')`. All integrals are lower Lebesgue integrals in `[0, ∞]`.

`HasUnramifiedProducts std i π H q : Prop`, for a family `std : ι → Parabolic G` of standard
parabolic decompositions of a locally compact non-archimedean group `G`, an index `i` with
`M = (std i).M`, a representation `π` of `M`, a homomorphism
`H : M →* Multiplicative (κ → ℤ)` (`κ` finite) and a real number `q`. The twists are
`unramifiedTwist π H q s = π ⊗ q^{-⟨s, H(·)⟩}` for `s : κ → ℂ` (module
`Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist`). Write
`S = parabolicsWithLevi std M` and `d = chamberDistance std M` (module
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`). The predicate asserts the
following. Let

- `K` be a compact open subgroup with `G = Q.P K` for every `Q` in `S`;
- `μ Q Q'` be Borel measures on the quotients that, for `Q, Q'` in `S`, are nonzero, finite
  on compact sets and invariant under right translation by `N_{Q'}`, and satisfy
  `LeviParabolic.MeasuresCompatibleOn S d μ`;
- `J s` be same-Levi families for the twists with
  `SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J` and
  `SameLeviFamily.RealizesOn S (unramifiedTwist π H q) μ J` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`).

Then there is a dense open set `O` of parameters such that for `s` in `O`:

1. `(J s).AdditiveOn S d`: `J_{Q''|Q'} ∘ J_{Q'|Q} = J_{Q''|Q}` for `Q, Q', Q''` in `S` with
   `d Q Q'' = d Q Q' + d Q' Q''` (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);
2. `J s Q Q` is the identity on the sections of `I_Q(π_s)` for `Q` in `S`.

These are the hypotheses on `J` in `NormalizedValueGalleryStatement`.

## Notes

- Compatibility is the Fubini identity behind Waldspurger's proof of IV.1 (12). The
  chamber distance counts the separating root Levi subgroups, so it is Waldspurger's
  `d`. When `d` is additive along `Q'`, the root groups give a product decomposition of
  `(N_Q ∩ N_{Q''}) \ N_{Q''}` into `(N_{Q'} ∩ N_{Q''}) \ N_{Q''}` and
  `(N_Q ∩ N_{Q'}) \ N_{Q'}`. For any invariant measures, the identity of item 2 then holds
  up to a positive constant depending on the triple. Compatibility requires every such
  constant to be `1`. Measures normalized through integral structures on the root groups
  satisfy it, Arthur's measures (Chevalley basis, `ψ_F` of conductor `𝒪_F`) among them.
- The test functions are nonnegative and continuous. In a non-archimedean group the
  indicator functions of compact open sets are continuous, so these tests determine the
  constants. The proof of the product formula uses the identity for the locally constant
  functions `|⟨f(x g), v̌⟩|`, and for the positive and negative parts of the real and
  imaginary parts of `⟨f(x g), v̌⟩`.
- The product formula holds first where all three integrals converge. The convergence
  cone of `J_{Q''|Q}` lies in those of `J_{Q'|Q}` and `J_{Q''|Q'}`, because the roots
  separating `Q` from `Q''` are those separating `Q` from `Q'` together with those
  separating `Q'` from `Q''` (Waldspurger, p. 279). Meromorphy in the compact picture
  then extends the formula to the set where the denominators of `SameLeviFamily.MeromorphicOn`
  do not vanish. That set is open and dense, and it is connected because it is the
  complement of the zero set of a nonzero entire function on `κ → ℂ`.
- On the quotient `(N_Q ∩ N_Q) \ N_Q`, a point, the same-Levi integral is multiplication
  by the mass of `μ Q Q`, so item 1 of the compatibility gives `J_{Q|Q} = 1`.
