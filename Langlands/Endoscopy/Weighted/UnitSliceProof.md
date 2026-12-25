# Equisingular unit slices from point integrals in a parabolic chart: the proof

`Langlands.Endoscopy.Weighted.Unramified.unitSlice` proves
`UnitSliceStatement.{u,v,t,s,e,l}` (module `Langlands.Endoscopy.Weighted.UnitSlice`)
at arbitrary universes. The theorem has no hypotheses; its type is exactly the
statement.
[Target statement](UnitSlice.md) ·
[Parabolic incidence](ParabolicIncidence.md) ·
[Integrability from the Levi fibers](UnitIntegrability.md) ·
[Orbital slices](OrbitalSlices.md) ·
[Orbit values](OrbitValues.md)

The setting is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2: near an equisingular class $c$ the weighted orbital
integral of the hyperspecial unit is cut into slices over a Levi subgroup $M$.
The statement asks for two conclusions, `LeviSlices.UnitData` and
`LeviSlices.AtClass`, from a contracting chart with isolated radical
stabilizers, an Iwasawa decomposition $G=MNK$, and point integrals near $c$
whose convergence is assumed only on the Levi.

## Results used

The proof uses five theorems of the Library:

- `parabolicIncidenceStatement` (module
  `Langlands.Endoscopy.Weighted.ParabolicIncidenceProof`), of which only the
  component `SliceIncidenceStatement` is used. It gives a neighborhood $U$ of $c$
  over which the incidence map `D.incidence U → U` is proper.
- `leviFiberIntegrability` (module
  `Langlands.Endoscopy.Weighted.UnitIntegrabilityProof`), proving
  `LeviFiberIntegrabilityStatement`. If the support of the test, conjugated
  along $g$, lies over a compact set of $M\backslash G$, and every Levi fiber
  integral converges absolutely, then the ambient twisted integrand is strongly
  measurable and integrable.
- `orbitalSlices` (module `Langlands.Endoscopy.Weighted.OrbitalSlicesProof`), of
  which the component `OrbitAtClassStatement` is used: `LeviSlices.OrbitData`
  implies `LeviSlices.AtClass`.
- `orbitValues` (module `Langlands.Endoscopy.Weighted.OrbitValuesProof`), of which
  the second half of `GeneratorCoverageStatement` is used: the point formulas at
  $y$ imply that the geometric distributions at $y$ lie in the span of the
  matching orbital distributions.
- `Ordinary.conj_mem_coset_iff_via_chart` (module
  `Langlands.Endoscopy.Weighted.UnitParabolicProof`): conjugation by an element of
  the hyperspecial compact $K$ preserves the hyperspecial coset.

Conjugation is the right conjugation `B.conj g x` $=g^{-1}xg$ of
`TwistedSpace`, so `B.conj (g * h) x = B.conj h (B.conj g x)`.

## Auxiliary lemmas

- `isClosed_of_t2Space_leftQuotient`: a subgroup $H$ whose left coset space is
  Hausdorff is closed. It is the preimage of the point $H\cdot 1$ under the
  continuous projection $G\to H\backslash G$. The Levi of `LeviSlices` has a
  Hausdorff coset space by a structure field, so `D.M` is closed.
- `integrable_twistedIntegrand_of_leviFiber`: `LeviFiberIntegrabilityStatement`
  specialized to the case where the Levi group is the subgroup $H$ itself,
  identified with itself by the identity. The three coset spaces may carry any
  Borel structures. Every Borel structure on a coset space equals the Borel
  structure of its quotient topology (`BorelSpace.measurable_eq`), so the
  orbit measures `OrbitMeasure` and the comparison `OuterMeasures` of the
  statement can be built from the given compatible measures. $H$ is locally
  compact, being closed in $G$, and second countable as a subspace of $G$.
- `LeviSlices.incl_injective_of_contractingRadical`: the Levi inclusion is
  injective. The chart $(x,n)\mapsto n\cdot\iota(x)$ of `ContractingRadical` is
  injective, and at $n=1$ it is $\iota$.
- `LeviSlices.sFinite_dm` and `LeviSlices.sFinite_ν`: the Levi Haar measure and
  the quotient measure are σ-finite. The closed Levi of the σ-compact group
  $G$ is σ-compact. The quotient measure is regular, hence finite on compact
  sets, and the coset space is locally compact and second countable, being an
  open quotient of $G$.

## The point formulas

`LeviSlices.pointFormulas_of_pointIntegrals` derives `LeviSlices.PointFormulas`
at $y$ from `LeviSlices.PointIntegrals` at $y$. Its hypotheses are: a $y$ in a
set $U$ over which the incidence is proper, the closedness of $M$, the
injectivity of $\iota$, and the continuity of the inverse group isomorphism.
Fix a relevant point $x$ over $y$. `PointIntegrals` supplies the orbit
measures, the linear data $\alpha,\beta$ and a distribution $\tau$ with the
Levi formula
$$
  \tau(\mathrm{test}\,f)=d(\alpha)\int_{M_x\backslash M}(\text{Levi orbital integrand of }f),
  \qquad d(\alpha)\neq 0,
$$
and the ambient formula for $r(\tau)$.

1. *Kernel.* If $\mathrm{test}\,f=0$ then $0=\tau(0)=d(\alpha)\cdot I_f$,
   so the Levi integral $I_f$ vanishes, because $d(\alpha)\ne0$.
2. *Uniqueness.* Let $\tau'$ satisfy the same Levi formula. Then
   $\tau'$ and $\tau$ agree on the image of the test map, which is surjective
   (`OrbitalSpace.onto`), so $\tau'=\tau$, and the ambient formula for
   $r(\tau')$ is the one given.
3. *Integrability.* The ambient integrand is strongly measurable and
   integrable by `integrable_twistedIntegrand_of_leviFiber`, applied with
   $H=M$, $Z$ the centralizing subgroup, $K$ the hyperspecial compact open
   subgroup and $f$ the indicator of the hyperspecial coset. Its hypotheses
   hold as follows.
   - The character is trivial on $K$ (`unramified`).
   - The indicator is $K$-conjugation invariant by
     `Ordinary.conj_mem_coset_iff_via_chart`.
   - The weight is left $Z$-invariant and $(M,K)$-invariant by the field
     `invariant`.
   - *Compact bound.* Take $T$ to be the image, under the second projection,
     of the fiber of the proper incidence map over $y$. It is compact. If the
     indicator does not vanish at $g^{-1}\iota(x)g$, then $(y,Mg)$ lies in the
     incidence, witnessed by $(g,x)$, so $Mg\in T$.
   - *Fibers.* For each $g$ the Levi fiber integrand is the Levi orbital
     integrand of the restricted unit `D.test g`. By the field `unit` and
     `LeviSlices.incl_symm_inv_smul`, its value at a coset $q$ is the
     indicator at $g^{-1}q^{-1}\iota(x)qg$ times the character at $q$. Its
     integrability is part of `PointIntegrals`.

## The theorem

`unitSlice_of` derives `UnitSliceStatement.{u,v,t,s,e,l}` from
`SliceIncidenceStatement.{u,v,s,e}` and `LeviFiberIntegrabilityStatement.{u,u,u}`.
Given the data of the statement:

1. The Levi is closed (`isClosed_of_t2Space_leftQuotient`) and the inclusion is
   injective (`LeviSlices.incl_injective_of_contractingRadical`).
2. `SliceIncidenceStatement` gives a neighborhood $U$ of $c$ with proper
   incidence.
3. `LeviSlices.UnitData` follows: $G$ is Hausdorff and locally compact by
   hypothesis, the two measures are σ-finite, and $U$ is the neighborhood.
   The function $\Delta$ is the one given. On the neighborhood where both the
   hypothesis on point integrals holds and $y\in U$, the ratio identity is
   given and the point formulas follow from
   `LeviSlices.pointFormulas_of_pointIntegrals`.
4. `LeviSlices.AtClass` follows from `OrbitAtClassStatement`, applied to the
   `LeviSlices.OrbitData` obtained from the unit data. At each nearby $y$ the
   point formulas yield the generation condition of `OrbitData` through
   `GeneratorCoverageStatement`. This step uses the hypothesis that the
   character $O.\omega$ has absolute value one.

Finally `unitSlice` applies `unitSlice_of` to the component
`SliceIncidenceStatement` of `parabolicIncidenceStatement` and to
`leviFiberIntegrability`.
