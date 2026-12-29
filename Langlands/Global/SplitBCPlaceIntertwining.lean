import Langlands.Global.SplitBCChamberLocalization
import Langlands.Global.AdelicLocalInclusion
import Langlands.Endoscopy.GenericIntertwining.SameLevi
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure
import Langlands.Global.ClassicalIntegralSubgroup

/-!
# Place-by-place intertwining integrals for split `Sp_{2n}` and `SO_{2n+1}`

The global same-Levi intertwining integral of `sameLeviIntertwiningOperator` runs over
`N_{P'}(𝔸)`. This module provides its pieces at one finite place and away from a set of places.

* `placeTrivialSubgroup K G S`: the adelic points of `G` whose components at the places of `S`
  are trivial; for `S = {u}` these are the points of `G(𝔸^u)`.
* `weylQuotientIntegral θ mu Φ x = ∫_{(N ∩ N') \ N'} Φ(θ(n) x) dn` for a group homomorphism
  `θ : H → X`, subgroups `N, N'` of `H` and a measure `mu` on `(N ∩ N') \ N'`, evaluated at a
  chosen representative of each class.
* `finitePlaceIntertwining`: Arthur's local operator `M_{P'|P}(λ)` at a finite place `v`, acting
  on functions on `G(𝔸)`: `m_{P'}(x)^{-λ'} ∫_{(N_P ∩ N_{P'})(K_v) \ N_{P'}(K_v)} φ_λ(n x) dn`,
  where the integral runs over the quotient of the local chamber parabolics of the labels `-e`
  and `-e'` of the matrix model over a `p`-adic field identified with `K_v`.
* `awayWeylIntegral`: the integral of `Φ(n x)` over `(N_P ∩ N_{P'})(𝔸) \ N_{P'}(𝔸)` restricted
  to the adelic points trivial at the places of `S`.

The theorem `weylQuotientIntegral_slice` computes the place integral on functions whose slices
through the local group are scalar tests of a section of an induced representation: where the
local operator `J` is given by the same-Levi integral (`LeviParabolic.Realizes`), the place
integral of the function has the slices of `J f`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy.GenericIntertwining

section Trivial

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

/-- The adelic points of `G` whose components at the places of `S` are trivial. For `S = {u}`
these form the group `G(𝔸^u)` of points away from `u`, for `S` the set of finite places the
group `G(𝔸_∞)` of archimedean points. -/
def placeTrivialSubgroup (S : Set (Place F)) : Subgroup (AdelicGroupPoints F G) where
  carrier := {x | ∀ i ∈ S, atPlace F G i x = 1}
  mul_mem' {x y} hx hy i hi := by rw [map_mul, hx i hi, hy i hi, one_mul]
  one_mem' i _ := map_one _
  inv_mem' {x} hx i hi := by rw [map_inv, hx i hi, inv_one]

omit [IsAffine G.X.left] in
theorem mem_placeTrivialSubgroup_iff (S : Set (Place F)) (x : AdelicGroupPoints F G) :
    x ∈ placeTrivialSubgroup F G S ↔ ∀ i ∈ S, atPlace F G i x = 1 :=
  Iff.rfl

/-- A point of `G(K_i)`, placed at `i`, is trivial at every place other than `i`. -/
theorem ofPlace_mem_placeTrivialSubgroup (S : Set (Place F)) (i : Place F) (hi : i ∉ S)
    (g : PlaceGroupPoints F G i) : ofPlace F G i g ∈ placeTrivialSubgroup F G S := by
  intro j hj
  exact atPlace_ofPlace_of_ne F G i j (fun h => hi (h ▸ hj)) g

/-- Every adelic point is the product of its component at `i`, placed at `i`, and a point
trivial at `i`. -/
theorem ofPlace_atPlace_inv_mul_mem (i : Place F) (x : AdelicGroupPoints F G) :
    (ofPlace F G i (atPlace F G i x))⁻¹ * x ∈ placeTrivialSubgroup F G {i} := by
  intro j hj
  rw [Set.mem_singleton_iff.1 hj, map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]

end Trivial

section Integral

variable {H X : Type*} [Group H] [Group X]

/-- The integral `∫_{(N ∩ N') \ N'} Φ(θ(n) x) dn` of `Φ : X → ℂ` against a measure `mu` on the
left quotient `(N ∩ N') \ N'` of subgroups of `H`, transported to `X` by the homomorphism
`θ : H → X` and evaluated at the chosen representative `n ∈ N'` of each class. It is `0` where
the integrand is not integrable. -/
def weylQuotientIntegral (θ : H →* X) {N N' : Subgroup H}
    [MeasurableSpace (WeylQuotient N N' 1)] (mu : Measure (WeylQuotient N N' 1)) (Φ : X → ℂ)
    (x : X) : ℂ :=
  ∫ q, Φ (θ ((Quotient.out q : N') : H) * x) ∂mu

/-- **Slices of a place integral.** Let `J : I_Q(π) → I_{Q'}(π)` be given by the same-Levi
integral against `mu` (`LeviParabolic.Realizes`), let `f` be a section of `I_Q(π)`, and let
`Φ : X → ℂ` have, through `θ` and at the point `y`, the slice `g ↦ T(f(g))` for a smooth
functional `T` of `π`. Then the integral of `Φ` over `(N_Q ∩ N_{Q'}) \ N_{Q'}` transported by
`θ` has, at `y`, the slice `g ↦ T((J f)(g))`. -/
theorem weylQuotientIntegral_slice {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] (θ : G →* X) {M : Subgroup G}
    {Q Q' : LeviParabolic M} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} [MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    {mu : Measure (WeylQuotient Q.N Q'.N 1)}
    {J : (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)}
    (hJ : Q.Realizes Q' π mu J) (f : Q.toParabolic.sections π) (Φ : X → ℂ)
    (T : SmoothDual π) (y : X)
    (hΦ : ∀ g : G, Φ (θ g * y) = T.val (Q.toParabolic.eval π f g)) (g : G) :
    weylQuotientIntegral θ mu Φ (θ g * y) = T.val (Q'.toParabolic.eval π (J f) g) := by
  obtain ⟨E, hE, hint⟩ := hJ f g
  rw [← (hint T).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change Φ (θ _ * (θ g * y)) = T.val (E q)
  rw [← mul_assoc, ← map_mul, hΦ]
  conv_rhs => rw [← Quotient.out_eq q, hE]
  simp

end Integral

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.GenericIntertwining _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}
  {c : EvenOrthogonal.Cuts n}

variable (K b n) in
/-- The adelic points `N_P(𝔸)` of the unipotent radical of the block parabolic of the weights
`e`, as a subgroup of `G(𝔸_K)`. -/
abbrev chamberUnipotentAdelicPoints (e : SplitBC.Index b n → ℤ) :
    Subgroup (AdelicGroupPoints K (splitBC K b n)) :=
  AdelicSubgroupPoints.adelicPoints K (splitBC K b n)
    (SubgroupFunctor.range (chamberUnipotentHom K b n e ≫ chamberParabolicHom K b n e))

/-- **Same-Levi intertwining integral away from `S`.** For weights `e`, `e'`, a set `S` of places
and a measure `mu` on `(N_P ∩ N_{P'})(𝔸^S) \ N_{P'}(𝔸^S)` (the points of
`N_P(𝔸)`, `N_{P'}(𝔸)` trivial at the places of `S`), the integral
`∫ Φ(n x) dn` over this quotient. -/
def awayWeylIntegral (e e' : SplitBC.Index b n → ℤ) (S : Set (Place K))
    [MeasurableSpace (WeylQuotient
      ((chamberUnipotentAdelicPoints K b n e).subgroupOf (placeTrivialSubgroup K (splitBC K b n) S))
      ((chamberUnipotentAdelicPoints K b n e').subgroupOf
        (placeTrivialSubgroup K (splitBC K b n) S)) 1)]
    (mu : Measure (WeylQuotient
      ((chamberUnipotentAdelicPoints K b n e).subgroupOf (placeTrivialSubgroup K (splitBC K b n) S))
      ((chamberUnipotentAdelicPoints K b n e').subgroupOf
        (placeTrivialSubgroup K (splitBC K b n) S)) 1))
    (Φ : AdelicGroupPoints K (splitBC K b n) → ℂ) (x : AdelicGroupPoints K (splitBC K b n)) : ℂ :=
  weylQuotientIntegral (placeTrivialSubgroup K (splitBC K b n) S).subtype mu Φ x

open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (v : FinitePlace K)
  (eF : F.Carrier ≃+* placeCompletion K (.inr v)) (heF : Continuous eF)
  (heF' : Continuous eF.symm)

/-- The embedding of the matrix model over a `p`-adic field `F ≅ K_v` into `G(𝔸_K)` at the
finite place `v`. -/
def finitePlaceEmbedding : SplitBC.points b n F.Carrier →* AdelicGroupPoints K (splitBC K b n) :=
  (ofPlace K (splitBC K b n) (.inr v)).comp
    (finitePointsHomeomorph (b := b) (n := n) v F eF heF heF').toMulEquiv.toMonoidHom

/-- **Local same-Levi intertwining operator at a finite place.** For chamber weights `e`, `e'` of
the cuts `c`, a finite place `v`, a `p`-adic field `F` identified with `K_v` by `eF`, a measure
`mu` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` for the local chamber parabolics `Q`, `Q'` of the labels `-e`,
`-e'` of the matrix model over `F` (the `K_v`-points of `N_P`, `N_{P'}`), a subgroup `𝒦` with
`P(𝔸)𝒦 = P'(𝔸)𝒦 = G(𝔸)`, a function `φ` on `G(𝔸_K)` and `λ ∈ X^*(P) ⊗ ℂ`, the value at `x` of
`m_{P'}(x)^{-λ'} ∫_{(N_Q ∩ N_{Q'}) \ N_{Q'}} φ_λ(ι_v(n) x) dn`, with `λ'` the transport of `λ`
to `X^*(P') ⊗ ℂ` through `M` and `φ_λ = φ · m_P^λ`. -/
def finitePlaceIntertwining {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') {𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n))}
    (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
    (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦)
    [MeasurableSpace (WeylQuotient
      (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg).N
      (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg).N 1)]
    (mu : Measure (WeylQuotient
      (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg).N
      (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg).N 1))
    (φ : AdelicGroupPoints K (splitBC K b n) → ℂ)
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (x : AdelicGroupPoints K (splitBC K b n)) : ℂ :=
  hK'.heightPower (-weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) x *
    weylQuotientIntegral (finitePlaceEmbedding F v eF heF heF') mu (hK.parameterTwist φ lam) x

section Measures

open scoped ENNReal

variable (K b n) in
/-- The adelic points of `G` trivial at every finite place: the archimedean points
`G(𝔸_∞) = ∏_{w | ∞} G(K_w)`. -/
abbrev archimedeanSubgroup : Subgroup (AdelicGroupPoints K (splitBC K b n)) :=
  placeTrivialSubgroup K (splitBC K b n) (Set.range Sum.inr)

variable (K b n) in
/-- The adelic points of `G` trivial at the archimedean places and at the finite place `u`: the
points `G(𝔸^{∞,u})` of the finite adeles away from `u`. -/
abbrev finiteAwaySubgroup (u : FinitePlace K) : Subgroup (AdelicGroupPoints K (splitBC K b n)) :=
  placeTrivialSubgroup K (splitBC K b n) (Set.range Sum.inl ∪ {Sum.inr u})

variable (K b n) in
/-- The quotient `(N_P ∩ N_{P'})(𝔸^S) \ N_{P'}(𝔸^S)` of the points of `N_{P'}(𝔸)` trivial at the
places of `S` by those also in `N_P(𝔸)`. -/
abbrev AwayQuotient (e e' : SplitBC.Index b n → ℤ) (H : Subgroup (AdelicGroupPoints K (splitBC K b n))) :=
  WeylQuotient ((chamberUnipotentAdelicPoints K b n e).subgroupOf H)
    ((chamberUnipotentAdelicPoints K b n e').subgroupOf H) 1

/-- The quotient `(N_Q ∩ N_{Q'}) \ N_{Q'}` of the local chamber parabolics of the labels `-e`,
`-e'` of the matrix model over `F`. -/
abbrev LocalQuotient {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') :=
  WeylQuotient (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg).N
    (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg).N 1

/-- The volume, for Arthur's measure of the self-dual Haar measure `μF` of a character of
`K_v` (with `F = CompletionPadic.padicField v`), of the image in `(N_Q ∩ N_{Q'}) \ N_{Q'}` of the
points of `N_{Q'}` lying in the integral subgroup `integralSubgroup K b n v` of `G(K_v)`: the
volume of `(N_P ∩ N_{P'})(𝒪_v) \ N_{P'}(𝒪_v)`. -/
def localIntegralVolume (v : FinitePlace K)
    {ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology}
    (μF : LocalFactor.PadicAbelian.SelfDualHaar
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) ψ)
    {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') : ℝ≥0∞ :=
  splitBCArthurMeasure (CompletionPadic.padicField v) b n μF _ _
    ((fun y => (Quotient.mk _ y : LocalQuotient (CompletionPadic.padicField v) he he')) ''
      {y | finitePointsHomeomorph v (CompletionPadic.padicField v) (finiteCompletionEquiv v)
        (continuous_finiteCompletionEquiv v) (continuous_finiteCompletionEquiv_symm v)
        (y : SplitBC.points b n (CompletionPadic.padicField v).Carrier) ∈
          integralSubgroup K b n v})

/-- **The pinned measure on the finite adeles away from `u`.** A Borel measure on
`(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` is pinned for the self-dual measures `μF v` if it is
invariant under right translation by `N_{P'}(𝔸^{∞,u})`, finite on compact sets, and gives the
image of the points of `N_{P'}(𝔸^{∞,u})` whose components lie in the integral subgroups
`integralSubgroup K b n v` (`v ≠ u` finite) the volume
`∏_{v ≠ u} vol((N_P ∩ N_{P'})(𝒪_v) \ N_{P'}(𝒪_v))` of `localIntegralVolume`. -/
def IsPinnedAwayMeasure (u : FinitePlace K)
    {ψ : ∀ v : FinitePlace K,
      @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
        (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology}
    (μF : ∀ v : FinitePlace K, LocalFactor.PadicAbelian.SelfDualHaar
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) (ψ v))
    {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e')
    (mu : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _)) : Prop :=
  letI : MeasurableSpace (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) := borel _
  (∀ x, MeasurePreserving (QuotientIntegration.rightTranslate _ x) mu mu) ∧
    IsFiniteMeasureOnCompacts mu ∧
    mu ((fun y => (Quotient.mk _ y : AwayQuotient K b n e e' (finiteAwaySubgroup K b n u))) ''
      {y | ∀ v : FinitePlace K, v ≠ u →
        atPlace K (splitBC K b n) (.inr v) ((y : finiteAwaySubgroup K b n u) :
          AdelicGroupPoints K (splitBC K b n)) ∈ integralSubgroup K b n v}) =
      ∏ᶠ (v : FinitePlace K) (_ : v ≠ u), localIntegralVolume v (μF v) he he'

/-- **Fubini compatibility of place measures.** Borel measures `mu_u` on the local quotient at
the finite place `u`, `mu_inf` on `(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` and `mu_fin` on
`(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` are compatible if, for every measurable
`f : G(𝔸) → [0, ∞]` invariant under left translation by `N_P(𝔸)`, the integral of `f` over
`(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)` for the Haar measure of `N_{P'}(𝔸)` with
`vol(N_{P'}(K) \ N_{P'}(𝔸)) = 1` (the measure of `sameLeviIntertwiningOperator`) is the iterated
integral `∫ ∫ ∫ f(ι_u(n_u) n_∞ n^{∞,u}) dn^{∞,u} dn_∞ dn_u`. -/
def IsFubiniCompatible (u : FinitePlace K) (eF : F.Carrier ≃+* placeCompletion K (.inr u))
    (heF : Continuous eF) (heF' : Continuous eF.symm) {e e' : SplitBC.Index b n → ℤ}
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (mu_u : @Measure (LocalQuotient F he he') (borel _))
    (mu_inf : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
    (mu_fin : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _)) : Prop :=
  letI : MeasurableSpace (LocalQuotient F he he') := borel _
  letI : MeasurableSpace (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) := borel _
  letI : MeasurableSpace (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) := borel _
  ∀ f : AdelicGroupPoints K (splitBC K b n) → ℝ≥0∞, Measurable f →
    (∀ m ∈ chamberUnipotentAdelicPoints K b n e, ∀ y, f (m * y) = f y) →
    ∫⁻ q, f (Quotient.out q : AdelicSubgroupPoints.adelicPoints K (splitBC K b n)
        (SubgroupFunctor.range (chamberUnipotentHom K b n e' ≫ chamberParabolicHom K b n e')))
      ∂intertwiningMeasure K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
        (chamberUnipotentHom K b n e' ≫ chamberParabolicHom K b n e')
        (innerAdelicPoint K (splitBC K b n) 1) =
    ∫⁻ q₁, ∫⁻ q₂, ∫⁻ q₃,
      f (finitePlaceEmbedding F u eF heF heF' (Quotient.out q₁ : _) *
        (((Quotient.out q₂ : _) : archimedeanSubgroup K b n) : AdelicGroupPoints K (splitBC K b n)) *
        (((Quotient.out q₃ : _) : finiteAwaySubgroup K b n u) :
          AdelicGroupPoints K (splitBC K b n))) ∂mu_fin ∂mu_inf ∂mu_u

end Measures

end Langlands.Global.ClassicalMatrixModel
