import Langlands.GroupTheory.DivisibleCocycleDescent
import Langlands.Geometry.Building.UnramifiedRootFieldFiltrationLie
import Langlands.Geometry.Building.FilteredRootProducts
import Langlands.Geometry.Building.KPTorusCharacterFiltration
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.GroupScheme.Rational.OrthogonalOrbitDescent
import Langlands.GroupScheme.Rational.RootDoubleCommutatorBilinear
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # Galois descent of the factors of a root block

Over a finite Galois extension `K/k` whose degree is a unit in the integers of `K`, a rational
point of `G` whose extension lies in a Galois-stable root block `U_{a,x,r} U_{2a,x,r}` is a
product of two rational points of `G` whose extensions lie in the two factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RelativeRoot

/-! ### Fixed factors of a fixed product of rational points -/

namespace Langlands.GroupScheme.GaloisPointComparison

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- Let `U` and `V` be subgroups of `G(K)` stable under coefficient conjugation by
`Gal(K/k)`, whose intersection is commutative, divisible by `[K : k]` and without
`[K : k]`-torsion. If the extension of `g ∈ G(k)` is a product `u v` with `u ∈ U` and `v ∈ V`,
then `g = u₀ v₀` with `u₀, v₀ ∈ G(k)` whose extensions lie in `U` and `V`. -/
theorem exists_rationalExtend_factors_of_divisible
    (U V : Subgroup (rationalPoints (baseChanged k K G)))
    (hU : ∀ σ : K ≃ₐ[k] K, ∀ u ∈ U, rationalConjugate k K G σ u ∈ U)
    (hV : ∀ σ : K ≃ₐ[k] K, ∀ v ∈ V, rationalConjugate k K G σ v ∈ V)
    (hcomm : ∀ a ∈ U ⊓ V, ∀ b ∈ U ⊓ V, a * b = b * a)
    (hdiv : ∀ m ∈ U ⊓ V, ∃ m' ∈ U ⊓ V, m' ^ Module.finrank k K = m)
    (htors : ∀ m ∈ U ⊓ V, m ^ Module.finrank k K = 1 → m = 1)
    {g : rationalPoints G} {u v : rationalPoints (baseChanged k K G)} (hu : u ∈ U) (hv : v ∈ V)
    (huv : u * v = rationalExtend k K G g) :
    ∃ u₀ v₀ : rationalPoints G, rationalExtend k K G u₀ ∈ U ∧
      rationalExtend k K G v₀ ∈ V ∧ u₀ * v₀ = g := by
  classical
  have hcard : Fintype.card (K ≃ₐ[k] K) = Module.finrank k K := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank k K
  obtain ⟨u₁, hu₁, v₁, hv₁, hprod, hfu, hfv⟩ :=
    Langlands.GroupTheory.exists_fixed_factors_of_divisible
      (fun σ : K ≃ₐ[k] K => rationalConjugate k K G σ) (rationalConjugate_mul k K G) U V hU hV
      hcomm (by rw [hcard]; exact hdiv) (by rw [hcard]; exact htors) hu hv
      (fun σ => by rw [huv, rationalConjugate_rationalExtend])
  obtain ⟨u₀, rfl⟩ := exists_rationalExtend_eq_of_fixed k K hfu
  obtain ⟨v₀, rfl⟩ := exists_rationalExtend_eq_of_fixed k K hfv
  refine ⟨u₀, v₀, hu₁, hv₁, ?_⟩
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply Langlands.Geometry.Building.rationalExtend_injective_of_isAffine k K G
  rw [map_mul, hprod, huv]

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-! ### Root groups without higher roots are uniquely divisible -/

section RootGroup

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G) {a : characterLattice S} (ha : a ≠ 0)
  (hhigh : HasNoHigherRoots i a)

include hS ha hhigh in
/-- The rational points of the root group of a root without higher multiples commute. -/
theorem rootGroupPoints_mul_comm {g h : rationalPoints G} (hg : g ∈ rootGroupPoints i a)
    (hh : h ∈ rootGroupPoints i a) : g * h = h * g := by
  let e := rootPointLieEquiv hS i ha hhigh
  have key (x y : Additive ((subgroup i a).carrier (Over.mk (𝟙 _)))) : x + y = y + x :=
    e.injective (by rw [map_add, map_add, add_comm])
  exact congrArg (fun z => ((Additive.toMul z : (subgroup i a).carrier (Over.mk (𝟙 _))) :
    rationalPoints G)) (key (Additive.ofMul ⟨g, hg⟩) (Additive.ofMul ⟨h, hh⟩))

include hS ha hhigh in
/-- The rational points of the root group of a root without higher multiples have no
`n`-torsion when `n` is nonzero in `k`. -/
theorem rootGroupPoints_eq_one_of_pow_eq_one {n : ℕ} (hn : (n : k) ≠ 0) {g : rationalPoints G}
    (hg : g ∈ rootGroupPoints i a) (hgn : g ^ n = 1) : g = 1 := by
  let e := rootPointLieEquiv hS i ha hhigh
  let y : (subgroup i a).carrier (Over.mk (𝟙 _)) := ⟨g, hg⟩
  have hy : y ^ n = 1 := Subtype.ext (by simpa [y] using hgn)
  have h1 : (n : k) • e (Additive.ofMul y) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← ofMul_pow, hy, ofMul_one, map_zero]
  have h2 : e (Additive.ofMul y) = 0 := (smul_eq_zero.mp h1).resolve_left hn
  have h3 : Additive.ofMul y = 0 := e.injective (h2.trans (map_zero e).symm)
  exact congrArg (fun z : (subgroup i a).carrier (Over.mk (𝟙 _)) => (z : rationalPoints G))
    (show y = 1 from h3)

end RootGroup

/-! ### The doubled-root filtration inside the primitive filtration -/

namespace KPApartmentData

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)

/-- **Axiom V 4 on filtrations.** If `a` and `2a` are relative roots, then
`U_{a,x,r} ∩ U_{2a}(k) = U_{2a,x,2r}`. -/
theorem mem_filtration_iff_mem_filtration_two_nsmul (x : D.Apartment) {a : characterLattice S}
    (ha : a ∈ relativeRoots i) (h2a : 2 • a ∈ relativeRoots i) (r : ℝ)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints i (2 • a)) :
    g ∈ D.filtration x a r ↔ g ∈ D.filtration x (2 • a) (2 * r) := by
  rw [KPApartmentData.mem_filtration, KPApartmentData.mem_filtration,
    x.isValuation.double a ha h2a g hg]
  refine ⟨fun h => ⟨hg, ?_⟩,
    fun h => ⟨RelativeRoot.double_subgroup_le i a (Over.mk (𝟙 _)) hg, ?_⟩⟩
  · have h2 := h.2
    induction hv : x.val a g using WithTop.recTopCoe with
    | top => rw [two_nsmul, WithTop.top_add]; exact le_top
    | coe t =>
      rw [hv, WithTop.coe_le_coe] at h2
      rw [two_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · have h2 := h.2
    induction hv : x.val a g using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      rw [hv, two_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
      rw [WithTop.coe_le_coe]
      linarith

end KPApartmentData

/-! ### Divisibility of root filtrations -/

namespace IntegerValuationBuildingData

section Divisible

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)

/-- Let `G` be quasi-split over a field with a surjective Henselian discrete valuation, and let
`b` be a relative root without higher multiples. If `n` is a unit in the valuation ring, then
every element of `U_{b,x,s}` is the `n`-th power of an element of `U_{b,x,s}`. -/
theorem exists_pow_eq_of_mem_filtration (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (hQS : IsQuasiSplit G) (x : B.Apartment)
    (b : relativeRoots B.i) (hhigh : HasNoHigherRoots B.i b) {n : ℕ}
    (hn : IsUnit (n : v.valuationSubring)) {s : ℝ} {g : rationalPoints G}
    (hg : g ∈ B.apartment.filtration x b s) :
    ∃ g' ∈ B.apartment.filtration x b s, g' ^ n = g := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  obtain ⟨E, _, _, _, _, Lin, c, hc⟩ :=
    Langlands.BruhatTits.IntegralModels.quasiSplit_exists_rootPointLieEquiv_filtration_iff
      B.isConnectedReductive hQS B.i B.isMaximalSplitTorus v hv hH B.apartment B.centralizer
      B.isOmegaCompatible x b hhigh
  let e := rootPointLieEquiv B.isMaximalSplitTorus.1.1 B.i b.2.1 hhigh
  obtain ⟨d, hd⟩ := hn.exists_right_inv
  have hdk : (n : k) * (d : k) = 1 := by
    have h := congrArg (fun z : v.valuationSubring => (z : k)) hd
    simpa using h
  let y : (subgroup B.i b).carrier (Over.mk (𝟙 _)) :=
    ⟨g, B.apartment.filtration_le_rootGroupPoints x b s hg⟩
  let w := (d : k) • e (Additive.ofMul y)
  let y' : (subgroup B.i b).carrier (Over.mk (𝟙 _)) := Additive.toMul (e.symm w)
  have hey' : e (Additive.ofMul y') = w := e.apply_symm_apply w
  refine ⟨(y' : rationalPoints G), (hc s y').mpr ?_, ?_⟩
  · rw [hey']
    have hmem := Submodule.smul_mem _ d ((hc s y).mp hg)
    rw [← IsScalarTower.algebraMap_smul k d, ← map_smul] at hmem
    exact hmem
  · have hpow : y' ^ n = y := by
      apply Additive.ofMul.injective
      apply e.injective
      rw [ofMul_pow, map_nsmul, hey', ← Nat.cast_smul_eq_nsmul k, smul_smul, hdk, one_smul]
    exact congrArg (fun z : (subgroup B.i b).carrier (Over.mk (𝟙 _)) => (z : rationalPoints G))
      hpow

end Divisible

/-! ### Descent of the two factors of a root block -/

section BlockDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "G_K" => baseChanged k K G

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

variable [FiniteDimensional k K] [IsGalois k K]

/-- Let `K/k` be finite Galois whose degree is a unit in the valuation ring of `K`, let
`G_K` be quasi-split, and let `x` be a point of the apartment of `G_K` at which the
filtrations `U_{a,x,r}` and `U_{2a,x,r}` (`r ≥ 0`) are stable under coefficient conjugation.
If the extension of `g ∈ G(k)` lies in the block `U_{a,x,r} U_{2a,x,r}`, then `g = u₀ v₀`
with `u₀, v₀ ∈ G(k)` whose extensions lie in `U_{a,x,r}` and `U_{2a,x,r}` respectively. -/
theorem exists_rationalExtend_filtrationBlock_factors {v : Valuation K (WithZero (Multiplicative ℤ))}
    (C : IntegerValuationBuildingData v G_K) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (hQS : IsQuasiSplit G_K) (x : C.Apartment)
    (a : relativeRoots C.i) {r : ℝ} (hr : 0 ≤ r)
    (hn : IsUnit ((Module.finrank k K : ℕ) : v.valuationSubring))
    (hU : ∀ σ : K ≃ₐ[k] K, ∀ z ∈ C.apartment.filtration x a r,
      rationalConjugate k K G σ z ∈ C.apartment.filtration x a r)
    (hV : ∀ σ : K ≃ₐ[k] K, ∀ z ∈ C.apartment.doubleFiltration x a r,
      rationalConjugate k K G σ z ∈ C.apartment.doubleFiltration x a r)
    {g : rationalPoints G}
    (hg : rationalExtend k K G g ∈ C.apartment.filtrationBlock x (fun _ => r) a) :
    ∃ u₀ v₀ : rationalPoints G, rationalExtend k K G u₀ ∈ C.apartment.filtration x a r ∧
      rationalExtend k K G v₀ ∈ C.apartment.doubleFiltration x a r ∧ u₀ * v₀ = g := by
  classical
  rw [KPApartmentData.mem_filtrationBlock] at hg
  obtain ⟨u, hu, w, hw, huw⟩ := hg
  by_cases h2a : 2 • (a : characterLattice C.S) ∈ relativeRoots C.i
  · have : Smooth (G_K).X.hom := C.isConnectedReductive.smooth
    have hV2 := C.apartment.doubleFiltration_of_mem x (a : characterLattice C.S) r h2a
    have hinf (m : rationalPoints G_K) :
        m ∈ C.apartment.filtration x a r ⊓ C.apartment.doubleFiltration x a r ↔
          m ∈ C.apartment.filtration x (2 • (a : characterLattice C.S)) (2 * r) := by
      rw [Subgroup.mem_inf, hV2]
      constructor
      · rintro ⟨h1, h2⟩
        exact (C.apartment.mem_filtration_iff_mem_filtration_two_nsmul x a.2 h2a r
          (C.apartment.filtration_le_rootGroupPoints x _ _ h2)).mp h1
      · intro h
        exact ⟨(C.apartment.mem_filtration_iff_mem_filtration_two_nsmul x a.2 h2a r
          (C.apartment.filtration_le_rootGroupPoints x _ _ h)).mpr h,
          C.apartment.filtration_antitone x _ (by linarith) h⟩
    let b : relativeRoots C.i := ⟨2 • (a : characterLattice C.S), h2a⟩
    have hhigh : HasNoHigherRoots C.i b :=
      hasNoHigherRoots_two_nsmul fun _ hm =>
        (relativeRootSystem K G_K C.isConnectedReductive C.S C.i
          C.isMaximalSplitTorus).nsmul_not_mem_of_three_le a.property hm
    have hS := C.isMaximalSplitTorus.1.1
    have hnK : ((Module.finrank k K : ℕ) : K) ≠ 0 := by
      intro h0
      apply hn.ne_zero
      apply Subtype.ext
      simpa using h0
    have hroot (m : rationalPoints G_K)
        (hm : m ∈ C.apartment.filtration x a r ⊓ C.apartment.doubleFiltration x a r) :
        m ∈ rootGroupPoints C.i b :=
      C.apartment.filtration_le_rootGroupPoints x _ _ ((hinf m).mp hm)
    refine exists_rationalExtend_factors_of_divisible k K _ _ hU hV ?_ ?_ ?_ hu hw huw
    · intro m hm m' hm'
      exact rootGroupPoints_mul_comm hS C.i b.2.1 hhigh (hroot m hm) (hroot m' hm')
    · intro m hm
      obtain ⟨m', hm', hpow⟩ :=
        C.exists_pow_eq_of_mem_filtration hv hH hQS x b hhigh hn ((hinf m).mp hm)
      exact ⟨m', (hinf m').mpr hm', hpow⟩
    · intro m hm hpow
      exact rootGroupPoints_eq_one_of_pow_eq_one hS C.i b.2.1 hhigh hnK (hroot m hm) hpow
  · have hV0 := C.apartment.doubleFiltration_of_not_mem x (a : characterLattice C.S) r h2a
    rw [hV0, Subgroup.mem_bot] at hw
    subst hw
    rw [mul_one] at huw
    refine ⟨g, 1, huw ▸ hu, ?_, mul_one g⟩
    rw [map_one]
    exact one_mem _

end BlockDescent

end IntegerValuationBuildingData

/-- **Galois descent of the factors of a root block.** Let `K/k` be a finite Galois extension,
`v` a surjective discrete valuation of `K` with Henselian valuation ring in which `[K : k]` is a
unit, `G` an affine group over `k` whose base change `G_K` is quasi-split, and `C` building
data for `G_K` over `(K, v)`. Let `x` be a point of the apartment of `C`, `a` a relative root
and `r ≥ 0`, such that coefficient conjugation by `Gal(K/k)` preserves `U_{a,x,r}` and
`U_{2a,x,r}` (the trivial group when `2a` is not a root). If the extension of `g ∈ G(k)` lies in
the block `U_{a,x,r} U_{2a,x,r}`, then `g = u₀ v₀` with `u₀, v₀ ∈ G(k)` whose extensions lie in
`U_{a,x,r}` and `U_{2a,x,r}` respectively. -/
def RootBlockFactorDescentStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (C : IntegerValuationBuildingData v (baseChanged k K G)),
    Function.Surjective v → HenselianLocalRing v.valuationSubring →
    IsQuasiSplit (baseChanged k K G) →
    ∀ (x : C.Apartment) (a : relativeRoots C.i) (r : ℝ), 0 ≤ r →
    IsUnit ((Module.finrank k K : ℕ) : v.valuationSubring) →
    (∀ σ : K ≃ₐ[k] K, ∀ z ∈ C.apartment.filtration x a r,
      rationalConjugate k K G σ z ∈ C.apartment.filtration x a r) →
    (∀ σ : K ≃ₐ[k] K, ∀ z ∈ C.apartment.doubleFiltration x a r,
      rationalConjugate k K G σ z ∈ C.apartment.doubleFiltration x a r) →
    ∀ g : rationalPoints G,
      rationalExtend k K G g ∈ C.apartment.filtrationBlock x (fun _ => r) a →
      ∃ u₀ v₀ : rationalPoints G, rationalExtend k K G u₀ ∈ C.apartment.filtration x a r ∧
        rationalExtend k K G v₀ ∈ C.apartment.doubleFiltration x a r ∧ u₀ * v₀ = g

theorem rootBlockFactorDescent : RootBlockFactorDescentStatement.{u} := by
  intro k K _ _ _ _ _ G _ v C hv hH hQS x a r hr hn hU hV g hg
  exact C.exists_rationalExtend_filtrationBlock_factors hv hH hQS x a hr hn hU hV hg

end Langlands.Geometry.Building
