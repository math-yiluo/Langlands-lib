# Connected real points of `GL_n(ℝ)`, `GL_n(ℂ)`, `U(p, q)` and the Harris similitude group

Module `Langlands.Representation.RealReductive.Instances.ConnectedRealPoints`, namespace
`Langlands.RealReductive`. The module states that the Library's linear real reductive groups
`GL_n(ℝ)`, `GL_n(ℂ)`, `U(p, q)` and the Harris similitude group have connected real points.
It states this and does not prove it. It does not state the property for the generic
similitude group `similitudeReal σ h`, which can fail it (last section).

This is the item S3.2 of the design note `notes/representation/real-reductive-groups-design.md`
(§1.7 and WP3). The design note classifies its statements by three scopes: general, *inner
type* and *connected real points*. The instances below are the groups to which statements of
the two narrower scopes are applied. Its item S1.7 (iii), a separate statement that this
module does not contain, says that connected real points imply inner type.

## The property

`R.IsConnectedRealPoints` (module `Langlands.Representation.RealReductive.InnerType`), for
`R : RealReductiveGroup 𝔸 G`, is the conjunction of

- `R.toUnits.range = R.hull`: the image of `G` in `𝔸ˣ` is the whole hull, and
- every `p ∈ polynomialFunctions 𝔸` (the real polynomial functions on `𝔸`) that vanishes on
  `connectedComponent (1 : R.hull)`, the identity component of the hull in its subspace
  topology from `𝔸ˣ`, vanishes on all of `R.hull`.

The second condition says that the hull lies in the Zariski closure of its identity component.
Both conditions hold for the group of real points of a connected algebraic group over `ℝ`.
This is the setting `G = 𝐆(ℝ)`, `𝐆` connected reductive, of Clozel–Delorme 1990
(Introduction, printed p. 193), as the page of the module `InnerType` explains.

## The statements

Five propositions, one for each family of instances, and their conjunction:

```
def GLRealConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (glReal n).IsConnectedRealPoints

def GLComplexConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (glComplex n).IsConnectedRealPoints

def UnitaryGroupConnectedRealPointsStatement : Prop :=
  ∀ n p : ℕ, (unitaryGroup n p).IsConnectedRealPoints

def ClozelNoncompactUnitaryConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (clozelNoncompactUnitary n).IsConnectedRealPoints

def HarrisSimilitudeConnectedRealPointsStatement.{u, v, w} : Prop :=
  ∀ {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ),
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).IsConnectedRealPoints

def InstancesConnectedRealPointsStatement.{u, v, w} : Prop :=
  GLRealConnectedRealPointsStatement ∧ GLComplexConnectedRealPointsStatement ∧
    UnitaryGroupConnectedRealPointsStatement ∧
    ClozelNoncompactUnitaryConnectedRealPointsStatement ∧
    HarrisSimilitudeConnectedRealPointsStatement.{u, v, w}
```

The groups are those of the modules
`Langlands.Representation.RealReductive.Instances.GeneralLinear` (`glReal n`, `glComplex n`),
`Langlands.Representation.RealReductive.Instances.Unitary` (`unitaryGroup n p`,
`clozelNoncompactUnitary n`) and
`Langlands.Representation.RealReductive.Instances.Similitude` (`harrisSimilitude D C`), used
unchanged. The binders and the universes `u`, `v`, `w` of the Harris item are those of
`harrisSimilitude`: `E`, `F`, `A`, `n` and `Φ` are implicit, `D` and `C` explicit. The
`Module.Finite ℚ A` instance that the type of `harrisSimilitude D C` and the finite
dimensionality of `SimilitudeAmbient A` need is the Library's `D.finite_rat`; any two such
instances are equal.

The item for `unitaryGroup n p` quantifies over all natural numbers `p`. For `p ≤ n` the group
is `U(p, n − p)`. For `p ≥ n` the signature matrix `signatureMatrix n p` is the identity, and
the group is `U(n)`; in particular `clozelCompactUnitary n`, an abbreviation of
`unitaryGroup n n`, is covered; for `n = 0` the group is trivial. The group
`clozelNoncompactUnitary n` lives on the carrier
`(ClozelRealPlace.noncompactInvolution n).unitary` of the noncompact real place, the unitary
group of `X ↦ J X* J` with `J = signatureMatrix n (n − 1)` on `Unit → M_n(ℂ)`. For `n ≥ 1`
this is `U(n − 1, 1)` (for `n = 1`, `U(0, 1) = U(1)`). For `n = 0` the matrix algebra `M_0(ℂ)`
has one element, `J` is the empty matrix, and the group is trivial, not `U(0, 1)`. The
structure `clozelNoncompactUnitary n` is definitionally equal to `unitaryGroup n (n − 1)`
(the two are equal by `rfl` for every `n`), so item (d) is the case `p = n − 1` of item (c).
The separately named proposition states the property directly for
`clozelNoncompactUnitary n`, the name under which the noncompact real place of the Clozel
setting uses this group, and quantifies over every `n : ℕ`.

## Why the statements hold

The reasons below are mathematical arguments for each item. The module contains no proof of
them.

### `GL_n(ℝ)`

For `glReal n` the map `toUnits` is the identity of `GL_n(ℝ) = M_n(ℝ)ˣ` and the hull is `⊤`
(`glReal.toUnits_eq`, `glReal.hull_eq`), so the first condition holds. The units of
`M_n(ℝ)` form the open subset `{det ≠ 0}` of `M_n(ℝ) ≅ ℝ^{n²}`, and the topology of the unit
group is the subspace topology. An open subset of a Euclidean space is locally connected, so
the identity component of `GL_n(ℝ)` is open in `GL_n(ℝ)`, hence open in `M_n(ℝ)`, and it
contains `1`. (It is `GL_n(ℝ)⁺ = {det > 0}`, but only its openness is needed.) A polynomial
function on `ℝ^{n²}` that vanishes on a non-empty open set vanishes everywhere: all its
partial derivatives vanish at an interior point, and these determine its coefficients. So
the second condition holds. For `n ≥ 1` this happens although `GL_n(ℝ)` has two connected
components. For `n = 0`, `M_0(ℝ)` is the zero ring, `GL_0(ℝ)` is its one-element unit group,
and the argument above applies to this single point.

### `GL_n(ℂ)`

For `glComplex n` again `toUnits` is the identity and the hull is `⊤`
(`glComplex.toUnits_eq`, `glComplex.hull_eq`). The group `GL_n(ℂ)` is connected: for
invertible `g` and `h`, the polynomial `z ↦ det((1 − z) g + z h)` on `ℂ` does not vanish at
`0`, so it has finitely many zeros, and a path from `0` to `1` in `ℂ` avoiding them gives a
path from `g` to `h` in `GL_n(ℂ)`. So the hull is its own identity component, and the second
condition holds trivially.

### `U(p, q)` and `U(n − 1, 1)`

For `unitaryGroup n p` and `clozelNoncompactUnitary n` the map `toUnits` is the inclusion of
the unitary group of the involution `X ↦ J X* J` (with `J = signatureMatrix n p`, resp.
`J = signatureMatrix n (n − 1)`), and the hull is that unitary group
(`unitaryGroup_toUnits`, `unitaryGroup_hull`, `clozelNoncompactUnitary_toUnits`,
`clozelNoncompactUnitary_hull`). So the first condition holds.

The group is connected. By the Cartan decomposition, `K × 𝔭 → G`, `(k, X) ↦ k exp X`, is a
homeomorphism, where `K` is the fixed subgroup of the Cartan involution and `𝔭` a real vector
space (the Library's `CartanDecompositionStatement`, module
`Langlands.Representation.RealReductive.CartanDecomposition`, proved as `cartanDecomposition`
in `Langlands.Representation.RealReductive.CartanDecompositionProof`). The group `K` consists
of the elements commuting with `J` (`unitaryGroup_mem_maximalCompact_iff`,
`clozelNoncompactUnitary_maximalCompact`): for `J = diag(1_p, −1_q)` these are the block
diagonal unitary matrices, `K = U(p) × U(q)`, and for `p ≥ n` all of `U(n)`. Each `U(m)` is
connected: a unitary matrix is `v diag(e^{iθ_1}, …, e^{iθ_m}) v⁻¹` with `v` unitary, joined
to `1` by `t ↦ v diag(e^{itθ_1}, …, e^{itθ_m}) v⁻¹`. So `G ≅ K × 𝔭` is connected, the hull is
its own identity component, and the second condition holds trivially. The groups are
Wallach's Example 2.1.2 (7) (`U(p, q)` on `ℂ^{p+q}`).

The degenerate cases fit the same pattern. For `n = 0` the algebra `Unit → M_0(ℂ)` has one
element, so the unitary group of `unitaryGroup 0 p` and of `clozelNoncompactUnitary 0` is the
one-element group of the empty form. Its image is its hull, and the hull is its own identity
component, so both conditions hold.

### The Harris similitude group

Let `σ = D.rationalInvolution`, the involution of the central simple `F`-algebra `A` of
dimension `n²` (with `n > 1`) restricted to `ℚ`. It is of the second kind: on the centre `F`
it is the complex conjugation of the CM extension `F / E`
(`Langlands.Shimura.SecondKindInvolution.onCenter`).
`harrisSimilitude D C` is `similitudeReal σ (D.realPositiveKottwitzHom C)`. Its hull is the
image of the real similitudes, the pairs `(x, r)` of units of `ℝ ⊗[ℚ] A` and of `ℝ` with
`x σ(x) = r`, and the image of `G = σ.Points ℝ` is that hull
(`range_similitudeReal_toUnits`). So the first condition holds.

Let `𝐆` be the algebraic group over `ℚ` whose points in a commutative `ℚ`-algebra `S` are the
pairs `(x, ν) ∈ (S ⊗[ℚ] A)ˣ × Sˣ` with `x σ(x) = ν` (the Library's functor of points
`Langlands.Shimura.AlgebraInvolution.similitudeFunctor σ`, module
`Langlands.Shimura.Unitary.Similitude`). When `A` is a division algebra this is Kottwitz's
group `G(R) = {x ∈ D ⊗ R | x x* ∈ R^×}` (Kottwitz 1992, §1, printed p. 654), with the
multiplier `c(x) = x x*` recorded as a coordinate; the Library's data allow any central
simple `A`, and the argument below uses only that. The hull of `harrisSimilitude D C` is the
group `𝐆(ℝ)`, as a closed subset of the units of `𝔸 = (ℝ ⊗[ℚ] A) × ℝ`.

`𝐆` is connected. Over `ℂ`, `ℂ ⊗[ℚ] A ≅ ∏_φ M_n(ℂ)`, the product over the embeddings
`φ : F → ℂ`. Because `σ` is of the second kind, its `ℂ`-linear extension maps the factor of
`φ` onto the factor of the conjugate embedding `φ̄`. The equation `x σ(x) = ν` in the factor
of `φ` reads `x_φ σ(x_φ̄) = ν`, which determines `x_φ̄` from `x_φ` and `ν`, and then the
equation in the factor of `φ̄` holds. Choosing one `φ` above each real embedding of `E`
gives `𝐆_ℂ ≅ GL_1 × ∏_{E → ℝ} GL_n`, which is connected. Kottwitz (§1, printed pp. 654–655)
describes the kernel `G_0` of `c` as the restriction of scalars of an inner form of a unitary
group, isomorphic over `ℝ` to a product of groups `U(n(i), n(i'))`.

The identity component of `𝐆(ℝ)` is Zariski dense in `𝐆`. By Borel 1991, Corollary 18.3,
`𝐆(ℝ)` is Zariski dense in `𝐆`, since `𝐆` is connected and `ℝ` is infinite and perfect. The
real algebraic set `𝐆(ℝ)` has finitely many connected components (Whitney's theorem, as
recalled in Borel's lecture notes, §5.1), so its identity component `𝐆(ℝ)⁰` has finite index
`m` in `𝐆(ℝ)`. The Zariski closure `𝐇` of `𝐆(ℝ)⁰` is a closed subgroup of `𝐆`, and `m` of
its translates cover `𝐆(ℝ)`. Their union is Zariski closed, so it contains the closure `𝐆` of
`𝐆(ℝ)`. Hence `𝐇` has finite index in the connected group `𝐆`, and `𝐇 = 𝐆`. A real
polynomial function on `𝔸` that vanishes on `𝐆(ℝ)⁰` therefore vanishes on `𝐆`, in particular
on `𝐆(ℝ)`, the hull. The identity component of the hull in its subspace topology is
`𝐆(ℝ)⁰`, so the second condition holds.

The topological group `𝐆(ℝ)` need not be connected. For example, for `n = 2` and `E = ℚ`
the group is `GU(1, 1)`, in which the multiplier takes both signs (`[[0, 1], [1, 0]]` has
multiplier `−1` for `diag(1, −1)`). The condition concerns
connectedness of the algebraic group `𝐆`, not of `𝐆(ℝ)`.

## The generic similitude group is not covered

The module does not state the property for `similitudeReal σ h` with an arbitrary finite
`ℚ`-algebra `A`, involution `σ` and positive complex homomorphism `h`: then the algebraic
group of similitudes can be disconnected. The design note (§1.7, second example) gives an
example of an involution of the first kind. Let `A` be the rational Hamilton quaternions,
`σ(x) = i x̄ i⁻¹` with `x̄` the quaternion conjugation, and `h` the inclusion of `ℂ = ℝ(i)`
into `ℝ ⊗ A`. Then `σ(h(z)) = h(z̄)`, and the twist `x ↦ h(i)⁻¹ σ(x) h(i)` is the
quaternion conjugation, which is positive. The similitudes `x i x̄ = r i` are the `x ∈ ℂˣ`,
with `r = |x|² > 0`, and the `x ∈ ℂˣ j`, with `r = −|x|² < 0`. These two pieces are closed
and connected, so the identity component of the hull is the first one. The polynomial
function "coefficient of `j` in `x`" vanishes on it but not at `(j, −1)`, so
`IsConnectedRealPoints` fails. The group is not of inner type either: its Lie algebra `ℂ` is
abelian, so its adjoint group is trivial, while `Ad(j)` is complex conjugation on `ℂ`. A
statement of scope *inner type* or *connected real points* applies to `similitudeReal σ h`
only under an explicit hypothesis. The Harris data avoid this case: their involution is of the
second kind.

## Sources

- Borel, *Linear Algebraic Groups*, 2nd enlarged ed., GTM 126 (1991)
  (`borel-1991-linear-algebraic-groups-second`), Corollary 18.3, printed p. 220: if `G` is
  connected and `k` is infinite, and either `k` is perfect or `G` is reductive, then `G(k)` is
  Zariski dense in `G`.
- Borel, *Lie Groups and Linear Algebraic Groups, I. Complex and Real Groups*, lecture notes
  (`borel-lie-groups-linear-algebraic-groups-2000`), §5.1, printed p. 35: Whitney's theorem
  that the real points of a real affine variety have finitely many connected components
  (H. Whitney, Ann. of Math. 66 (1957), 545–556).
- Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992) (`kottwitz-1992-lambda-adic-simple-shimura`), §1, printed
  pp. 654–655: the group `G` of a division algebra with centre a CM field and an involution of
  the second kind, the multiplier `c`, its kernel `G_0` and its real form.
- Wallach, *Real Reductive Groups I* (1988) (`wallach-1988-real-reductive-groups-i`),
  Example 2.1.2 (1), (3) and (7), printed pp. 42–43: `GL(n, ℝ)`, `GL(n, ℂ)` and `U(p, q)` as
  real reductive groups.
