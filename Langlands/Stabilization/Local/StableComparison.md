# Stability of stable compact theta and of the stable compact weighted integrals (MW VIII.4.2)

Module `Langlands.Stabilization.Local.StableComparison` states the argument of
Mœglin–Waldspurger that proves Propositions VIII.2.2 and VIII.2.5. It contains one
statement, `StableSystem.StableComparisonStatement`, and does not prove it.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, chapter VIII,
§4.2 "Preuves des propositions 2.2 et 2.5", printed pp. 972–973 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`). There $(G,\tilde G,\mathbf a)$ is
quasi-split and of inner type and $\tilde M$ is a Levi space of $\tilde G$. Let
$f\in I(\tilde G(F))\otimes\mathrm{Mes}(G(F))$ have zero image in
$SI(\tilde G(F))\otimes\mathrm{Mes}(G(F))$. One must show ${}^cS\theta^{\tilde G}_{\tilde M}(f)=0$
(Proposition VIII.2.2: the map ${}^cS\theta^{\tilde G}_{\tilde M}$ of VIII.2.2(1) factors
through $SI(\tilde G(F))$) and ${}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)=0$ for every
$\boldsymbol\delta\in D^{st}_{g\acute eom}(\tilde M(F))\otimes\mathrm{Mes}(M(F))^*$
(Proposition VIII.2.5: the distribution of VIII.2.5 is stable). The argument runs as
follows.

1. By Lemma VIII.2.3 and induction, $({}^cS\theta^{\tilde G}_{\tilde M}(f))_{\tilde R}=0$ for
   every proper Levi space $\tilde R$ of $\tilde M$: the element
   $\varphi={}^cS\theta^{\tilde G}_{\tilde M}(f)$ is cuspidal.
2. By induction ${}^cS\theta^{\tilde G}_{\tilde L}(f)=0$ for $\tilde L\in\mathcal L(\tilde M)$,
   $\tilde L\neq\tilde M$, so the formula of Proposition VIII.4.1(ii) reduces to
   (1) ${}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)=S^{\tilde M}(\boldsymbol\delta,\varphi)$.
3. The left hand side of (1) has the compactness property VIII.1.9(2): it vanishes when the
   support of $\boldsymbol\delta$ misses $\Omega^M$ for a compact $\Omega$. Hence $\varphi$,
   a priori in $SI_{ac}(\tilde M(F))\otimes\mathrm{Mes}(M(F))$, is compactly supported, i.e.
   lies in $SI(\tilde M(F))\otimes\mathrm{Mes}(M(F))$.
4. For $\tilde\pi\in D^{st}_{ell}(\tilde M(F))\otimes\mathrm{Mes}(M(F))^*$ the function
   $\tilde\lambda\mapsto S^{\tilde M}(\tilde\pi,\tilde\lambda,\varphi)$ therefore has no pole, its
   Fourier coefficients do not depend on the contour, and in Proposition VIII.2.4 every
   $\nu_{\tilde S}$ may be replaced by $0$. Since $\sum_{\tilde S}\omega_{\tilde S}(X)=1$, this
   gives $S^{\tilde M}(\tilde\pi,0,X,\varphi)=0$ for all $X$, and by Fourier inversion
   $S^{\tilde M}(\tilde\pi,\varphi)=0$.
5. A cuspidal element of $SI(\tilde M(F))\otimes\mathrm{Mes}(M(F))$ annihilated by all
   $S^{\tilde M}(\tilde\pi,\cdot)$, $\tilde\pi$ stable elliptic, is zero by the
   separation assumption used in VIII.4.2, p. 973. So $\varphi=0$, which is Proposition VIII.2.2, and then the right
   hand side of (1) vanishes, which is Proposition VIII.2.5.

## Lean formulation

The recursion is the one of `Langlands.Stabilization.Local.StableTheta`: a
`StableSystem A B W` has a node `G : ι` for each ambient space of the recursion, with a
fixed bottom Levi, ordinary classes `(A G).Q`, stable classes `(B G).Q` and the
projection `proj G`. `S.Descends base G` says that `S.subtract base G` vanishes on the
kernel of `proj G`, i.e. factors through the stable classes. The statement is a chain of
implications.

**Results used.** `CompactSystem.LinkStatement` (VIII.1.9(3)) and
`StableSystem.StableLinkStatement` (VIII.4.1(ii) and its reduction to the bottom Levi),
`StableSystem.StableSupportStatement` (the compactness VIII.1.9(2) for the stable
integrals, VIII.2.5), `Schwartz.VanishingStepStatement` (the analytic step of VIII.1.8)
and `StableSystem.StableVanishingStatement` (Proposition VIII.2.4),
`OrbitalChart.CompactClassStatement` (an almost compact class whose orbital values vanish
off finitely many heights is compact) and `Schwartz.RegularChamberStatement` (Fourier
expansion and chamber sums of regular functions).

**Data.**

* The orbital chart `O : OrbitalChart DH κ` of the bottom Levi: `O.almost.Q` plays
  $SI_{ac}(\tilde M(F))\otimes\mathrm{Mes}(M(F))$, `O.compact.Q` plays
  $SI(\tilde M(F))\otimes\mathrm{Mes}(M(F))$, `O.ofCompact` is the inclusion and
  `O.almost.eval i`, of height `O.ht i`, are the stable orbital values.
* `pst : U →ₗ[ℂ] O.almost.Q` is the stable projection and `θc : Row A U` the ordinary
  compact theta to the bottom Levi, so that `S.stableTheta pst θc G` is
  ${}^cS\theta^{\tilde G}_{\tilde M}$ on ordinary classes (VIII.2.2(1)).
* `cI`, `P`, `θ` are the data of `StableLinkStatement`: `fun G' => cI G' δ'` is the row of
  ordinary compact weighted integrals at the distribution `δ'`, so that
  `S.stableIntegral (fun G' => cI G' δ') G` is ${}^cS^{\tilde G}_{\tilde M}(\delta',\cdot)$;
  `θ G l` is the stable compact theta to the Levi `l` and `P δ' G l` the stable weighted
  form at `δ'` for `l`. `Δ` is the set of distributions for which the link data are
  supplied (in the application the stable geometric ones), and `δ i ∈ Δ` is the stable
  distribution whose value is `O.almost.eval i`; `supp i` is its support, a subset of a
  space `X` on which `K` acts by conjugation.
* `tr ρ` sends a class to the function $\tilde\lambda\mapsto S^{\tilde M}(\rho,\tilde\lambda,\cdot)$
  on the complex torus `Torus Λ`, for `ρ` in a family `Rep` of stable elliptic
  representations, and `Dc ρ` is the chamber and denominator datum of
  `StableSystem.ChamberData` for `ρ`. `cst R` are the stable constant terms to the proper
  Levis `R : Lev` of the bottom Levi.

**Hypotheses on the whole system.**

* the link data `LinkData S cI δ' (P δ') θ` for every `δ' ∈ Δ`;
* VIII.1.9(2) for the ordinary integrals at the points `δ i`, at every node
  (`SupportedOnCompact`);
* finiteness of heights: for every compact `Ω ⊆ X` there is a finite set `T` of heights
  such that `supp i` misses $\Omega^K$ whenever `O.ht i ∉ T` (the height map is constant on
  classes and takes finitely many values on a compact set);
* `FullLattice Λ` and the ordinary chamber vanishing VIII.1.8 for
  `fun G' => pst.comp (θc G')` with the denominators of `Dc ρ`, for every `ρ`;
* regularity: `tr ρ (O.ofCompact y)` is a regular function (a finite exponential sum) for
  every compact class `y`;
* separation as used in VIII.4.2. A compact class whose constant terms `cst R` all
  vanish and whose values `tr ρ · (point Λ 0)` at $\tilde\lambda=0$ all vanish is zero.

In the 2016 edition XI.4.2, p. 1275, treats globalization. The spectral
criterion of XI.5.2(i), p. 1284, assumes vanishing against every stable
tempered representation in the quasi-split inner case with trivial
character. Its application to elliptic tests on cuspidal classes also
requires the reduction by induction from proper Levi subgroups.

**Hypotheses at the node `G`.** A linear map `j : O.almost.Q →ₗ[ℂ] Y G ⊥` with
`θ G ⊥ = j.comp (S.stableTheta pst θc G)` (the bottom theta of the link is the stable
compact theta) and `P (δ i) G ⊥ (j y) = O.almost.eval i y` (the bottom stable form at
`δ i` is the value at `δ i`); deep shifts exist for the poles of `Dc ρ` at `G`
(`IsDeep`, the points "assez positifs" of VIII.2.4); and the two inductive inputs for
every `f` with `S.proj G f = 0`: `θ G l f = 0` for `l ≠ ⊥` (step 2; for the top Levi
this is the vanishing of the stable image of `f`, since
${}^cS\theta^{\tilde G}_{\tilde G}(f)$ is that image), and `cst R (S.stableTheta pst θc G f) = 0`
for every `R` (step 1).

**Conclusion.** `S.Descends (fun G' => pst.comp (θc G')) G` (Proposition VIII.2.2 at
`G`) and `S.Descends (fun G' => cI G' δ') G` for every `δ' ∈ Δ` (Proposition VIII.2.5
at `G`).

## Route of a proof

Let `S.proj G f = 0` and `φ = S.stableTheta pst θc G f`. The second clause of
`StableLinkStatement`, with the higher theta values zero, gives
`S.stableIntegral (fun G' => cI G' δ') G f = P δ' G ⊥ (j φ)` for `δ' ∈ Δ`, which is (1).
`StableSupportStatement` provides a compact `Ω` for `f`; the finite set `T` of heights for
`Ω` and (1) at `δ i` give `O.almost.eval i φ = 0` whenever `O.ht i ∉ T`, so
`CompactClassStatement` writes `φ = O.ofCompact y`. For each `ρ`,
`StableVanishingStatement` turns the ordinary chamber vanishing into the vanishing of the
chamber sum of `tr ρ φ` at a deep shift, and `RegularChamberStatement` identifies that sum
with the unshifted Fourier coefficients of the regular function `tr ρ φ`; these vanish,
so the Fourier expansion gives `tr ρ φ (point Λ 0) = 0`. Separation then gives `φ = 0`,
and (1) gives the vanishing of the stable compact weighted integrals.
