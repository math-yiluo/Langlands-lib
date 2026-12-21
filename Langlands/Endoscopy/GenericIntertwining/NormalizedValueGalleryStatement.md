# Multiplicativity of the value of a normalized meromorphic same-Levi family

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83: the normalized operators (2.3.8)
\(R_{P'|P}(\pi_\lambda,\psi_\lambda) = r_{P'|P}(\psi_\lambda)^{-1}
J_{P'|P}(\pi_\lambda)\) and Proposition 2.3.1, which asserts the multiplicative
property (2.3.9)
\(R_{P''|P} = R_{P''|P'} R_{P'|P}\) for \(P, P', P''\) in \(\mathcal P(M)\), and
that \(R_{P'|P}(\pi_\lambda,\psi_\lambda)\) is analytic for purely imaginary
\(\lambda\), so that \(R_{P'|P}(\pi,\psi) = R_{P'|P}(\pi_0,\psi_0)\) is defined.

The statement passes from (2.3.9) as an identity of meromorphic functions of
\(\lambda\) to the operators at a parameter where the normalized family is
holomorphic, such as \(\lambda = 0\). As an identity of meromorphic functions,
(2.3.9) is reduced to the rank-one comparison by the published statement
`Langlands.Endoscopy.GenericIntertwining.SameLeviGalleryStatement`.

## Statement

`NormalizedValueGalleryStatement.{u, v, w} : Prop` quantifies over a locally
compact non-archimedean group `G`, a complex vector space `V`, a complex normed
space `Λ` of parameters, a subgroup `M` of `G`, a subgroup `K` of `G`, a set
`S : Set (LeviParabolic M)`, a function `d` on pairs of elements of
`LeviParabolic M`, a family `π : Λ → Representation ℂ M V`, families
`J : ∀ s, SameLeviFamily M (π s)`, scalars
`r : Λ → LeviParabolic M → LeviParabolic M → ℂ` (with `r s Q Q'` standing for
\(r_{Q'|Q}\) at `s`), a parameter `s₀ : Λ` and a family
`R : SameLeviFamily M (π s₀)`. It asserts that the hypotheses

1. `S.Finite`;
2. `ChamberDistance S d` (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);
3. `G = Q.P K` for every `Q` in `S`: every `g : G` is `p * k` with `p ∈ Q.P` and
   `k ∈ K`;
4. `Q.HasFlatExtensions K π` for every `Q` in `S` (module
   `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`): every section
   of `I_Q(π_s)` lies in a family of sections whose restriction to `K` does not
   depend on the parameter;
5. there is a dense open set `O` of parameters such that for `s ∈ O`:
   `(J s).AdditiveOn S d` (multiplicativity of `J_s` on the triples of `S` where
   `d` is additive), `ScalarAdditiveOn S d (r s)` (the same for the scalars),
   `r s Q Q' ≠ 0` for `Q, Q'` in `S`, and `(J_s)_{Q|Q}` is the identity on the
   sections of `I_Q(π_s)` for `Q` in `S`;
6. `SameLeviFamily.PlancherelOn S π J r`: for `Q, Q'` in `S`, on a dense open set
   of parameters, `(J_s)_{Q|Q'} ∘ (J_s)_{Q'|Q} = r_{Q|Q'}(s) r_{Q'|Q}(s) · id`;
7. `SameLeviFamily.IsNormalizedValue K S π J r s₀ R`: `R` is the value at `s₀` of
   the normalized family `r_s⁻¹ J_s` on `S`;

imply `R.MultiplicativeOn S`, that is
`(R Q' Q'').comp (R Q Q') = R Q Q''` for all `Q, Q', Q''` in `S`, and
`R Q Q f = f` for every `Q` in `S` and every section `f` of `I_Q(π_{s₀})`.

## Notes

- In Arthur's setting `Λ` is \(\mathfrak a^*_{M,\mathbb C}\), `π_s` is the twist
  \(\pi_\lambda\), `S` is \(\mathcal P(M)\) with its chamber distance, `K` is a
  good maximal compact subgroup, `J_s` is the meromorphic family continuing the
  integrals (2.3.7), and `s₀` is a purely imaginary parameter, for instance `0`.
  Hypothesis 5 then consists of the multiplicativity of the unnormalized operators
  and of the normalizing factors along minimal galleries, and hypothesis 6 of the
  rank-one comparison of \(J_{P|P'}J_{P'|P}\) with
  \(r_{P|P'} r_{P'|P}\), the part of the proof of Proposition 2.3.1 that uses
  global arguments (pp. 83–86).
- Why the statement holds: on the dense open set where hypotheses 5 and 6 hold
  and the normalized family agrees with the holomorphic family `R'_s` of
  hypothesis 7, the gallery reduction makes `r_s⁻¹ J_s` multiplicative on `S`, and
  `r s Q Q = 1` (from `ScalarAdditiveOn` on the triple `(Q, Q, Q)`). On a flat
  family of sections both sides of each identity, restricted to `K`, are finite
  combinations of fixed vectors with coefficients continuous at `s₀`, so the
  identities pass to the limit at `s₀`. Hypothesis 3 extends equality on `K` to
  the group, and hypothesis 4 makes every section at `s₀` the value of a flat
  family.
- The hypotheses are inputs: nothing here establishes them for a classical group.
