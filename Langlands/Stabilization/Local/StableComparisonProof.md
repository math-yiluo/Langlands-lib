# Proof of the stability of stable compact theta and of the stable compact weighted integrals (MW VIII.4.2)

The module `Langlands.Stabilization.Local.StableComparisonProof` proves
`StableSystem.StableComparisonStatement` as the theorem
`Langlands.Stabilization.Local.StableSystem.stableComparison`. The statement, in the
module `Langlands.Stabilization.Local.StableComparison`, is the argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.2,
printed pp. 972–973 (`moeglin-waldspurger-2016-twisted-stabilization-2`), which proves
Propositions VIII.2.2 and VIII.2.5. The page `StableComparison.md` explains the notation,
every hypothesis and the relation to the source. The proof is a single tactic proof with
no helper lemmas. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

The proof uses the seven results assumed by the statement:
`CompactSystem.LinkStatement`, `StableSystem.StableLinkStatement`,
`StableSystem.StableSupportStatement`, `Schwartz.VanishingStepStatement`,
`StableSystem.StableVanishingStatement`, `OrbitalChart.CompactClassStatement` and
`Schwartz.RegularChamberStatement`. It also uses two definitional facts from
`Langlands.Stabilization.Local.StableTheta`: `S.stableTheta pst θc` is
`S.subtract (fun G' => pst.comp (θc G'))` and `S.stableIntegral cI` is `S.subtract cI`.
`S.Descends base G` is the inclusion of `LinearMap.ker (S.proj G)` in
`LinearMap.ker (S.subtract base G)`.

Throughout, `G` is the node of the statement, `f : (A G).Q` is an ordinary class with
`S.proj G f = 0`, and $\varphi$ denotes `S.stableTheta pst θc G f`. This is
${}^cS\theta^{\tilde G}_{\tilde M}(f)$ in the notation of the source.

## Step 1: the link at the bottom Levi (`hlink`)

For `δ' ∈ Δ`,
$$\texttt{S.stableIntegral (fun G' => cI G' δ') G f} = \texttt{P δ' G ⊥ (j φ)}.$$
This is formula (1) of VIII.4.2. The Lean proof applies `StableLinkStatement`, with
`LinkStatement` as its input, to `S`, `cI`, `δ'`, `P δ'`, `θ` and the link data
`LinkData S cI δ' (P δ') θ` that the system hypothesis provides for `δ' ∈ Δ`. The second
clause of the conclusion, at `G` and `f`, needs `θ G l f = 0` for `l ≠ ⊥`, which is the
node hypothesis on the higher theta values. It gives
`S.stableIntegral (fun H => cI H δ') G f = P δ' G ⊥ (θ G ⊥ f)`. Rewriting with
`θ G ⊥ = j.comp (S.stableTheta pst θc G)` turns the right side into
`P δ' G ⊥ ((j.comp (S.stableTheta pst θc G)) f)`, which is the claimed expression by
definition of composition (`rfl`).

## Step 2: $\varphi$ is a compact class

`StableSupportStatement` is applied to `S`, the group `K`, the supports `supp` and the
family of rows `i ↦ (G' ↦ cI G' (δ i))` indexed by `κ`. Its input is the system
hypothesis that, at every node `G'`, the family `i ↦ cI G' (δ i)` is
`SupportedOnCompact K supp`. The first clause of its
conclusion at `G`, applied to `f`, gives a compact `Ω ⊆ X` such that
`S.stableIntegral (fun G' => cI G' (δ i)) G f = 0` whenever `supp i` is disjoint from
`saturation K Ω`. The finiteness hypothesis on heights gives, for this `Ω`, a finite set
`T` of heights such that `supp i` is disjoint from `saturation K Ω` whenever
`O.ht i ∉ T`.

Now let `O.ht i ∉ T`. The node hypothesis `P (δ i) G ⊥ (j y) = O.almost.eval i y`, read
from right to left, and step 1 at `δ i ∈ Δ`, also read from right to left, rewrite
`O.almost.eval i φ` as `S.stableIntegral (fun G' => cI G' (δ i)) G f`. This vanishes by
the choice of `Ω` and `T`. So the values of $\varphi$ vanish at every height outside `T`.
By the reverse direction of the second part of `CompactClassStatement`, $\varphi$ lies in
the range of `O.ofCompact`. This yields a compact class `y` with `O.ofCompact y = φ`.
This is step 3 of the source: $\varphi$ lies in $SI(\tilde M(F))\otimes\mathrm{Mes}(M(F))$.

## Step 3: the stable characters at $\lambda = 0$ vanish (`hzero`)

Fix `ρ : Rep` and write $F$ for `tr ρ (O.ofCompact y)`.

* $F$ lies in `regular Λ`, by the regularity hypothesis on compact classes.
* `RegularChamberStatement`, with `FullLattice Λ` and `σ`, is applied to $F$. Two of its
  four parts are used: the Fourier expansion
  `F s = ∑ᶠ x : Λ, shifted σ 0 F x * monomial x s` for every `s`, and the identity
  `chamberCoefficient σ ω ν F = shifted σ 0 F` for every partition `ω` and every family
  of shifts `ν`.
* `StableVanishingStatement`, with `VanishingStepStatement` and `FullLattice Λ`, is
  applied to `S`, `σ`, the chamber data `Dc ρ`, the map `tr ρ` and the base row
  `fun G' => pst.comp (θc G')`. Its input is the ordinary chamber vanishing hypothesis
  for `ρ`. It gives `(Dc ρ).Vanishes σ (tr ρ) (S.subtract (fun G' => pst.comp (θc G')))`.
  The second component of this at `G` and `f` says that
  `chamberCoefficient σ ((Dc ρ).weight G) ν (tr ρ φ) = 0` for all `w`, `ν` with
  `IsDeep w ν ((Dc ρ).poles G f)`. Here `S.subtract … G f` is $\varphi$ by definition
  of `stableTheta`.
* The node hypothesis on deep shifts gives such `w`, `ν` for `ρ` and `f`.

The identity of chamber sums with `ω = (Dc ρ).weight G` (a partition by
`(Dc ρ).partition G`) and this `ν` rewrites `shifted σ 0 F` as
`chamberCoefficient σ ((Dc ρ).weight G) ν F`. Rewriting `O.ofCompact y` as $\varphi$
makes this the chamber sum of `tr ρ φ`, which vanishes by the previous point. So
`shifted σ 0 F = 0`. Then the Fourier expansion at `point Λ 0` is
`∑ᶠ x : Λ, 0 * monomial x (point Λ 0)`, and `simp` reduces it to `0`, which proves
`F (point Λ 0) = 0`. This is step 4 of
the source: every $\nu_{\tilde S}$ may be replaced by $0$, and Fourier inversion gives
$S^{\tilde M}(\tilde\pi,\varphi)=0$.

## Step 4: $\varphi = 0$ (`key`)

The separation hypothesis is applied to `y`. Its two inputs are:

* the vanishing of the constant terms `cst R (O.ofCompact y)`, which is the cuspidality
  node hypothesis `cst R (S.stableTheta pst θc G f) = 0` transported along
  `O.ofCompact y = φ`;
* the vanishing of `tr ρ (O.ofCompact y) (point Λ 0)` for every `ρ`, from step 3.

It gives `O.ofCompact y = 0`, hence $\varphi = 0$. This is the separation
step of VIII.4.2, p. 973. The proof takes cuspidal separation as a hypothesis.
The criterion in XI.5.2(i), p. 1284, uses all stable tempered tests and
requires a further induction argument to give this step for elliptic tests.

## Conclusion

*Proposition VIII.2.2 at `G`.* For `f ∈ LinearMap.ker (S.proj G)`, step 4 gives
`S.stableTheta pst θc G f = 0`. By definition this is
`S.subtract (fun G' => pst.comp (θc G')) G f = 0`, so `f` lies in the kernel of that map.
This proves `S.Descends (fun G' => pst.comp (θc G')) G`.

*Proposition VIII.2.5 at `G`.* For `δ' ∈ Δ` and `f ∈ LinearMap.ker (S.proj G)`, step 1
gives `S.stableIntegral (fun G' => cI G' δ') G f = P δ' G ⊥ (j φ)`. Substituting
$\varphi = 0$ and applying `map_zero` to `j` and then to `P δ' G ⊥` makes the right side
`0`. Since `S.stableIntegral` is `S.subtract` by definition, `f` lies in the kernel of
`S.subtract (fun G' => cI G' δ') G`. This proves `S.Descends (fun G' => cI G' δ') G`.

## Relation to the source

The Lean proof follows steps 2–5 of VIII.4.2 in the source's order. The source derives
two facts by induction: the cuspidality of $\varphi$ (step 1, from Lemma VIII.2.3) and
the vanishing of ${}^cS\theta^{\tilde G}_{\tilde L}(f)$ for $\tilde L\neq\tilde M$
(step 2). The statement takes both as node hypotheses, and the proof uses them as given.
