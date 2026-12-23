# The ordinary specialization of the real weighted orbital integrals

The module `Langlands.Stabilization.Local.WeightedReal.OrdinarySpecialization`
states `OrdinarySpecializationStatement`: when the automorphism of `G` is the
identity and the character `ω` is trivial, the real twisted weighted orbital
integrals of the module `OrbitalIntegral` (`weightedJ`, `arthurJ`) and the
equisingular integral of the module `Equisingular` (`equisingularJ`) are the
ordinary weighted orbital integrals, written with ordinary conjugation
`x⁻¹ γ x`, the ordinary centralizer and the ordinary discriminant.

## Ordinary objects

For an affine group scheme `G` over `ℝ`:

- `ordinaryAdjoint y` is `Ad(y)`, the differential at the identity
  (`Lie.targetMapLinear`) of the inner automorphism `G.innerIso y`,
  `x ↦ y x y⁻¹`, acting on the Lie algebra `lieKernel G ℝ`.
- `ordinaryDiscriminantRoot y` is `|D^G(y)|^{1/2}`: the positive square root
  of `|movingDet (jordanSemisimplePart (Ad(y)))|`, i.e. of the absolute value
  of `det(1 - Ad(y)_s)` on the quotient of the Lie algebra by the kernel of
  `1 - Ad(y)_s`, where `Ad(y)_s` is the semisimple part of the operator
  `Ad(y)`. When the semisimple part of `Ad(y)` is `Ad(σ)` for the semisimple
  part `σ` of `y` and the kernel of `1 - Ad(σ)` is the Lie algebra of the
  centralizer of `σ`, this is Arthur's `|D(y)|^{1/2}` with
  `D(y) = det(1 - Ad(σ))_{𝔤/𝔤_σ}`; these two identifications are not proved
  here.
- `ordinaryOrbit y h f` is the function `H x ↦ f(x⁻¹ y x)` on the left coset
  space `H \ G(ℝ)`, for a subgroup `H` of the ordinary centralizer
  `Subgroup.centralizer {y}` (the proof `h`).
- `rationalTwist_refl_centralizer_le y`: for the identity automorphism the
  twisted centralizer `(rationalTwist (Iso.refl G)).centralizer y` lies in
  the ordinary centralizer of `y`.
- `RealJData.ordinary_le X p H`: for a Levi chart `D` of the identity
  automorphism, the common subgroup `D.stabilizer (X.C p)` of the perturbed
  formula (the image in `G(ℝ)` of the neutral centralizer of `p`) lies in the
  ordinary centralizer of every perturbed point `γ_H = D.point (exp H · p)`.
- `RealJData.ordinaryTerm X p dg dh f H L` is the ordinary term
  `|D^G(γ_H)|^{1/2} ∫ f(x⁻¹ γ_H x) v_L(x) dν(x)` of the perturbation sum: the
  integral over the quotient `M_p(ℝ)^0 \ G(ℝ)` with the quotient measure `ν`
  of `X.measures p` for the Haar measures `dg` and `dh`, and `v_L` the weight
  `X.quotientWeight p L` (Arthur's volume function for the Levi space `L`).

## Statement

`OrdinarySpecializationStatement` says: for affine group schemes `G`, `M` of
finite type over `ℝ`, an automorphism `τ` of `M`, a Levi chart
`D : LeviChart (Iso.refl G) τ`, Euclidean root data `R`, `a`, a charted space
structure on `G(ℝ)` modelled on `V`, a Haar measure `dg` on `G(ℝ)` and a
test `f`,

1. `rationalTwist (Iso.refl G) = TwistedSpace.ordinary (rationalPoints G)`:
   the twisted space of the identity automorphism is the ordinary space, so
   twisted conjugation is `x⁻¹ y x` and twisted centralizers are ordinary
   centralizers;
2. `realDiscriminantRoot (Iso.refl G) = ordinaryDiscriminantRoot`: the
   twisted discriminant factor is the ordinary one;
3. for all data `X : RealJData D R a`, points `p` of `M(ℝ)` and Haar
   measures `dh` on the neutral centralizer,
   `weightedJ X 1 p dg dh f` is the limit along `regularApproach R a` of
   `H ↦ ∑_L r̃_L(H) · X.ordinaryTerm p dg dh f H L`, with the MW factors
   `r̃_L(H) = leviCorrection R a L ((X.correction p).mwFamily H)`, and
   `arthurJ X 1 p dg dh f` is the limit of the same sum with Arthur's
   factors `(X.correction p).arthurFamily`;
4. for every point `p`, every representing centralizer `C` with an
   equisingularity proof `h`, all heights `A`, every Haar measure `dV` on the
   relative space and every orbit measure `m` on the image of the neutral
   centralizer,
   `equisingularJ A dV C h m 1 f = |D^G(γ)|^{1/2} ∫ f(x⁻¹ γ x) v(x) dm.ν(x)`
   with `γ = D.point p` and `v = A.orbitWeight dV C`.

The statement keeps `weightedJ` (the MW modified correction factors) and
`arthurJ` (Arthur's correction factors) apart: it does not assert that the
two families of factors or the two limits agree in the ordinary case.

## Mathematical origin

MW II.1.2 (Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, printed pp. 185–186) recalls Arthur's definition of the
weighted orbital integrals: for `G̃`-equisingular `γ`,
`J(γ, ω, f) = D^{G̃}(γ)^{1/2} ∫_{M_γ(F)\G(F)} ω(g) f(g⁻¹ γ g) v_{M̃}(g) dg`,
and in general `J^{Art}(γ, ω, f)` is the limit as `a → 1` of
`∑_{L̃} r^{L̃,Art}_{M̃}(γ, a) J^{G̃}_{L̃}(aγ, ω, f)`; MW II.1.5 replaces
Arthur's factors by modified ones, and MW V.1.3 uses the modified factors at
the real place. For `G̃ = G` (identity twist) and `ω = 1` these are Arthur's
ordinary weighted orbital integrals. The statement makes this specialization
explicit for the Library's real objects: the integrand becomes
`f(x⁻¹ γ x)`, the centralizers are ordinary centralizers and the
discriminant is the ordinary one.
