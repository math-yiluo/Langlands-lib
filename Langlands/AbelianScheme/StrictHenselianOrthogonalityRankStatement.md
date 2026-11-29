# The rank inequality of the orthogonality theorem over a strictly Henselian trait

`Langlands.AbelianScheme.StrictHenselianOrthogonalityRankStatement` is the numerical content
of the hard half of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4),
stated without the dual abelian variety: the inertia-fixed vectors of the rational Tate
module that also lie in the span of the vectors `(σ - 1) x` form a space of dimension at most
`dim V - 2 a`, where `V` is the space of all inertia-fixed vectors and `a` the abelian rank of
the special fibre; in the source's notation this bound is the toric rank `μ`. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field, and a fraction field `L` of `W`;
- an abelian scheme `A` over `Spec L`, a Néron model `N : NeronModel W L A`, and a prime `ℓ`
  with `IsUnit (ℓ : W)`;
- a commutative group scheme `J` over `Spec k`, where `k` is
  `AlgebraicClosure (ResidueField W)`, with a homomorphism `i : J ⟶ N.geometricSpecialFibre`
  such that `CommGroupScheme.groupHom i` satisfies `GroupScheme.IsRelativeIdentityComponent`
  for `N.geometricSpecialFibre`, so that `J` is the identity component of the geometric
  special fibre of `N`;
- an abelian scheme `B` over `Spec k`, a natural number `a` with `B.HasRelativeDimension a`,
  and a homomorphism `q : J ⟶ B.toCommGroupScheme` whose underlying morphism is smooth and
  surjective and whose scheme-theoretic kernel is smooth, affine and connected, that is, a
  Chevalley decomposition of `J` as in `CommutativeChevalleyStatement`;
- an algebraically closed field `Ω` in universe `u`, a geometric point
  `s : Spec Ω ⟶ Spec L`, and invertibility witnesses `hu` for the powers of `ℓ` in
  `Γ(Spec L, ⊤)`.

Write `ρ` for
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`, the action of `FundamentalGroup s (geometricFiberFinite s)` on
`U = Tate.PrimeAdic.Rational A (Over.mk s) ℓ`, and put

- `V = ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)`, the fixed part of `U`;
- `I_U = ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)`, the augmentation submodule spanned
  by the vectors `(ρ g - 1) x`.

The conclusion is the inequality of `ℚ_ℓ`-dimensions

`2 * a + Module.finrank ℚ_ℓ (V ⊓ I_U) ≤ Module.finrank ℚ_ℓ V`.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, section 2, with the
notation (2.1.9) and (2.5.3): `U = T_ℓ(A(K̄))`, `V = U^I` its fixed part, `U^t` its toric
part (written `W` in the source), and `μ`, `λ`, `α` the toric, unipotent and abelian ranks
of the identity component `A_o^o` of the special fibre.

- Théorème 2.4 (orthogonality) over a Henselian trait, for `ℓ` different from the residue
  characteristic: the toric part is the intersection of the fixed part with the orthogonal of
  the fixed part of the dual abelian variety for the canonical pairing. In terms of the
  alternating form (2.5.1) of a polarization, this is (2.5.2): `U^t = V ∩ V^⊥`. Part a) of
  the proof gives the inclusion (2.4.6), `U^t ⊂ V ∩ V^⊥` in this notation; part b) proves
  that (2.4.6) is an equality, by passing to the special fibre and using the left
  nondegeneracy of the biextension of the special fibres, which IX 1.5 derives from a result
  of Raynaud's thesis. Remarque 2.6 a) notes that an arithmetic argument proves the inclusion
  (2.4.6) but apparently not the equality.
- The diagram (2.5.4) records `rank U^t = μ` and `rank V / U^t = 2α`, the latter from
  (2.1.11) and Proposition 2.2.5. The displayed formula (2.5.5) of the source,
  `rang V/V ∩ V^⊥ = rang V/W = 2λ`, disagrees with the diagram and with the rank `2α` of
  `V / W` stated just before it; the formula consistent with (2.5.4) is
  `rank V^⊥ / (V ∩ V^⊥) = 2λ`. This statement uses only `rank V / U^t = 2α`, which agrees
  with the diagram.

The Lean statement follows from these facts in the strictly Henselian case. There the finite
étale fundamental group of `Spec L` is the inertia group `I`, and `I` acts trivially on
`ℚ_ℓ(1)` because `W` contains all `ℓ`-power roots of unity, so the polarization form is an
`I`-invariant nondegenerate form on `U ⊗ ℚ_ℓ`. For any nondegenerate `I`-invariant bilinear
form `β` on a finite-dimensional space, `β ((σ - 1) y, x) = β (σ y, x - σ x)`, so `x` is
orthogonal to `I_U` exactly when `σ x = x` for every `σ`. Thus the orthogonal of `I_U` is
`V` and, by counting dimensions, `V^⊥ = I_U` (for the alternating polarization form, left and
right orthogonals agree). Consequently `V ∩ I_U = V ∩ V^⊥`, which is `U^t ⊗ ℚ_ℓ` by (2.5.2),
of dimension `μ`, while `dim V = μ + 2α`.

The structure of `J` as an extension of an abelian variety by a smooth connected affine group
is unique (the remark after (2.1.3) in the source), so the abelian variety `B` of the Lean
statement has dimension `a = α`; by 2.1.12 the ranks `μ`, `λ` and `α` may be computed after
passing to an algebraic closure of the residue field. The inequality
`2 a + dim (V ∩ I_U) ≤ dim V` therefore says `dim (V ∩ V^⊥) ≤ μ`, which is the inclusion
`V ∩ V^⊥ ⊂ U^t` proved in part b) of Théorème 2.4. The opposite inequality, which is the
inclusion of part a), is not part of the statement.

The source states the theorem for the integral Tate modules and the inertia group of a
Henselian trait; the Lean statement uses the rational Tate module, the finite étale
fundamental group at an arbitrary geometric point and the identity component of the special
fibre after base change to the algebraic closure of the residue field, which has the same
abelian rank.
