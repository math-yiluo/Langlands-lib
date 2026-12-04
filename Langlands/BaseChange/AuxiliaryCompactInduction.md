# Compact induction from a character with small intertwining

Let `K` be a nonarchimedean local field, `J` an open subgroup of
`GL_N(K)` and `Λ : J → ℂˣ` a character with open kernel. This module proves
three facts about the compact induction of `Λ`:

* it is irreducible when every element of `GL_N(K)` intertwining the
  restriction of `Λ` to a compact open subgroup `K₁ ≤ J` lies in `J`;
* for `N > 0`, an irreducible compact induction of `Λ` is supercuspidal when
  `J ∩ {g : |det g| = 1}` is compact;
* for every open `J`, the function equal to `Λ` on `J` and to `0` off `J` is
  one of its matrix coefficients.

The intertwining condition alone does not give supercuspidality: for `N ≥ 2`, `J = GL_N(K)`, `K₁ = GL_N(O_K)` and `Λ` trivial, every
intertwiner lies in `J`, but the compact induction is the trivial
representation, which is not supercuspidal. Henniart–Herb, *Automorphic
induction for GL(n)*, Appendix A.1 (printed p. 185), cite Gérardin for the
supercuspidal representation `π(θ)` and recall that it is compactly induced
from a character of `K_θ = E'^× (1 + ϖ^a End_{O_F}(O_{E'}))`. The proofs here
apply criteria already in the Library.

## Statements

* `charRep J Λ` is the one-dimensional representation
  `Langlands.BushnellKutzko.characterRepresentation Λ` of `J`, and
  `charInduced J Λ` is its compact induction `compactInduced J (charRep J Λ)`
  (functions `f` with `f(j x) = Λ(j) f(x)`, compactly supported modulo `J`,
  with `GL_N(K)` acting by right translation).
* `isSmooth_charRep`: `charRep J Λ` is smooth when the kernel of `Λ` is open
  in `J`; `isIrreducible_charRep`: it is irreducible, being one-dimensional.
* `restrictChar h Λ` is the restriction of `Λ` to `K₁ ≤ J`.
* `isIrreducible_charInduced`: let `K₁ ≤ J` be compact open, and suppose
  every `x ∈ GL_N(K)` with `Λ(x h x⁻¹) = Λ(h)` for all `h ∈ K₁` such that
  `x h x⁻¹ ∈ K₁` lies in `J`. Then `charInduced J Λ` is irreducible.
* `isSupercuspidal_charInduced`: for `N > 0`, if `J ∩ {g : |det g| = 1}` is
  compact and `charInduced J Λ` is irreducible, then it is supercuspidal in
  the sense of `GeneralLinear.IsSupercuspidal`.
* `exists_coefficient_charInduced`: there are a vector `w` and a smooth
  vector `ℓ` of the dual such that `ℓ(π(g) w)` is `Λ(g)` for `g ∈ J` and `0`
  otherwise.

## Proof

For irreducibility, the Library theorem
`Induction.Carayol.isIrreducible_compactInduced` is applied with inducing
group `J`, type `(K₁, Λ|_{K₁})` and inducing representation `charRep J Λ`.
The identity map is a nonzero `K₁`-map from the type to `Λ`, and it makes the
sum map `typeSum` surjective since the representation is one-dimensional. The
intertwining hypothesis is translated by
`mem_representationIntertwining_characterRepresentation_iff`.

For supercuspidality, an irreducible smooth representation of `GL_N(K)` is
admissible (`GLSimpleTypeData.isAdmissible_of_isIrreducible`). Its
coefficients restricted to `{|det g| = 1}` are compactly supported by
`Induction.hasCompactSupport_determinantUnit_coefficient`, and
`GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients`
concludes.

For the coefficient, `w` is `unitFunction J hJ (charRep J Λ) _ 1`, the
function supported on `J` with `w(j) = Λ(j)`, and `ℓ` is evaluation at `1`.
Then `ℓ(π(g) w) = w(g)`. The functional `ℓ` is fixed by the image in
`GL_N(K)` of the kernel of `Λ`: `(π(k⁻¹) f)(1) = f(k⁻¹) = Λ(k)⁻¹ f(1) = f(1)`
for such `k`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed pp. 185–186. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.

The reference [Ge] of Henniart–Herb (bibliography, printed p. 190) is
P. Gérardin, *Cuspidal unramified series for central simple algebras over
local fields*, in *Automorphic Forms, Representations, and L-Functions I*,
Proc. Sympos. Pure Math. 33, Amer. Math. Soc., Providence, 1979, 157–170.
This module does not use it; the citation is recorded from the
Henniart–Herb bibliography.
