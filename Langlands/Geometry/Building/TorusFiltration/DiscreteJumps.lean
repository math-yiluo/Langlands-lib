import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.Geometry.Building.TorusFiltration.InducedStandardShift
import Langlands.Geometry.Building.TorusFiltration.CongruenceProof
import Langlands.BruhatTits.IntegralModels.InducedTorusShallowCharacters
import Langlands.Geometry.Building.KPLocalCoordinateValuationComparison
import Langlands.Geometry.Building.UnramifiedQuasiSplitReduction

/-! # Geometric character congruences with discrete jumps -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F (SeparableClosure F)

/-! ### Values on a finite Galois extension of `K` -/

/-- On a finite Galois extension `E` of `K` inside `Ω`, the normalized valuation of a nonzero
element times `[E : K]` is an integer. -/
theorem exists_int_finrank_nsmul_value (E : IntermediateField K Ω) [FiniteDimensional K E]
    [IsGalois K E] {y : Ω} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ m : ℤ, Module.finrank K E • ν y = ((m : ℝ) : WithTop ℝ) := by
  classical
  let y' : E := ⟨y, hy⟩
  have hy'0 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have hH := MaximalUnramified.valuationSubring_isHenselian F
  have hinv (σ : E ≃ₐ[K] E) : ν ((σ y' : E) : Ω) = ν y := by
    have h1 := MaximalUnramified.coordinateEmbedding_preserves_value F E hH
      (E.val.comp σ.toAlgHom) y'
    have h2 := MaximalUnramified.coordinateEmbedding_preserves_value F E hH E.val y'
    exact h1.trans h2.symm
  have hprod (s : Finset (E ≃ₐ[K] E)) :
      ν (∏ σ ∈ s, ((σ y' : E) : Ω)) = s.card • ν y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      rw [Finset.prod_insert hσ, AddValuation.map_mul, hinv, ih, Finset.card_insert_of_notMem hσ]
      simp [add_nsmul, add_comm]
  have : Module.Free K E := Module.Free.of_divisionRing K E
  have hn0 : Algebra.norm K y' ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy'0
  have hnorm : algebraMap K Ω (Algebra.norm K y') = ∏ σ : E ≃ₐ[K] E, ((σ y' : E) : Ω) := by
    change E.val (algebraMap K E (Algebra.norm K y')) = _
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    rfl
  refine ⟨-WithZero.log (MaximalUnramified.valuation F (Algebra.norm K y')), ?_⟩
  rw [← MaximalUnramified.geometricAddValuation_base F hn0, hnorm, hprod, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-- On a finite Galois extension `E` of `K` inside `Ω`, the conditions `u ≤ ν(y)` and
`v ≤ ν(y)` agree when `⌈u [E:K]⌉ = ⌈v [E:K]⌉`. -/
theorem le_value_iff_of_ceil_eq (E : IntermediateField K Ω) [FiniteDimensional K E]
    [IsGalois K E] {y : Ω} (hy : y ∈ E) {u v : ℝ≥0}
    (huv : ⌈(u : ℝ) * Module.finrank K E⌉ = ⌈(v : ℝ) * Module.finrank K E⌉) :
    (((u : ℝ) : WithTop ℝ) ≤ ν y) ↔ (((v : ℝ) : WithTop ℝ) ≤ ν y) := by
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨m, hm⟩ := exists_int_finrank_nsmul_value F E hy hy0
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    ((algebraicExtensionAddValuation F Ω).ne_top_iff.mpr hy0)
  rw [← ht] at hm ⊢
  rw [← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at hm
  have hN : (0 : ℝ) < Module.finrank K E := by exact_mod_cast Module.finrank_pos
  have key (w : ℝ≥0) : (((w : ℝ) : WithTop ℝ) ≤ (t : WithTop ℝ)) ↔
      ⌈(w : ℝ) * Module.finrank K E⌉ ≤ m := by
    rw [WithTop.coe_le_coe, Int.ceil_le, ← hm, mul_comm _ t]
    exact (mul_le_mul_iff_of_pos_right hN).symm
  rw [key, key, huv]

/-! ### Geometric character congruences with jumps in `(1/[E:K])ℤ` -/

/-- A finite product of intermediate fields is a projective module over the ground field. -/
local instance piIntermediateFieldProjective {k L : Type u} [Field k] [Field L] [Algebra k L]
    {I : Type u} (D : I → IntermediateField k L) : Module.Projective k (∀ i, D i) :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace k _)

/-- The image of a subgroup under a composite of homomorphisms of commutative group schemes. -/
theorem map_rationalPoints_comp_le {W R Q : CommGroupScheme (Spec (CommRingCat.of K))}
    (a : W ⟶ R) (g : R ⟶ Q) (X : Subgroup (rationalPoints W.toGrp)) :
    X.map (rationalPoints.map (CommGroupScheme.groupHom (a ≫ g))) ≤
      (X.map (rationalPoints.map (CommGroupScheme.groupHom a))).map
        (rationalPoints.map (CommGroupScheme.groupHom g)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, (comp_groupHom_comp x a g).symm⟩

/-- Homomorphisms carry geometric character congruences into each other. -/
theorem map_localGeometricCharacterCongruence_le {W R : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : W ⟶ R) (r : ℝ≥0) :
    (localGeometricCharacterCongruence F W r).map
        (rationalPoints.map (CommGroupScheme.groupHom f)) ≤
      localGeometricCharacterCongruence F R r :=
  map_extendedCharacterCongruence_le _ _ _ W.toGrp (CommGroupScheme.groupHom f) r

/-- Isomorphisms carry geometric character congruences onto each other. -/
theorem map_localGeometricCharacterCongruence_iso
    {W R : CommGroupScheme (Spec (CommRingCat.of K))} (d : W ≅ R) (r : ℝ≥0) :
    (localGeometricCharacterCongruence F W r).map
        (rationalPoints.map (CommGroupScheme.groupHom d.hom)) =
      localGeometricCharacterCongruence F R r := by
  apply le_antisymm (map_localGeometricCharacterCongruence_le F d.hom r)
  intro x hx
  have h := map_localGeometricCharacterCongruence_le F d.inv r ⟨x, hx, rfl⟩
  refine ⟨rationalPoints.map (CommGroupScheme.groupHom d.inv) x, h, ?_⟩
  change (x ≫ (CommGroupScheme.groupHom d.inv).hom.hom) ≫
    (CommGroupScheme.groupHom d.hom).hom.hom = x
  rw [← comp_groupHom_comp, d.inv_hom_id]
  exact Category.comp_id x

/-- For finitely many intermediate fields `D i` of `Ω/K` inside a finite Galois extension `E`
of `K`, the geometric character congruences of `Res_{(∏ D i)/K} 𝔾ₘ` at positive depths `u` and
`v` agree when `⌈u [E:K]⌉ = ⌈v [E:K]⌉`. -/
theorem weil_localGeometricCharacterCongruence_eq_of_ceil_eq {I : Type u} [Fintype I]
    (D : I → IntermediateField K Ω) [∀ i, FiniteDimensional K (D i)]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] (hD : ∀ i, D i ≤ E)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (huv : ⌈(u : ℝ) * Module.finrank K E⌉ = ⌈(v : ℝ) * Module.finrank K E⌉) :
    localGeometricCharacterCongruence F
        (WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, D i)) u =
      localGeometricCharacterCongruence F
        (WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, D i)) v := by
  ext x
  rw [InducedTorusShallow.mem_geometricCharacterCongruence_iff F D u hu x,
    InducedTorusShallow.mem_geometricCharacterCongruence_iff F D v hv x]
  refine forall_congr' fun i => le_value_iff_of_ceil_eq F E ?_ huv
  exact E.sub_mem (hD i ((WeilGm.rationalUnitsEquiv K (∀ i, D i) x : ∀ i, D i) i).2) E.one_mem

/-! ### Factorization of maps from induced tori -/

/-- The degree over `K` of the chosen finite Galois splitting field of a `K`-torus. -/
abbrev splittingDegree (T : CommGroupScheme (Spec (CommRingCat.of K))) (hT : IsTorus T.toGrp) :
    ℕ :=
  Module.finrank K (localTorusSplittingData F T hT).L

theorem splittingDegree_pos (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (hT : IsTorus T.toGrp) : 0 < splittingDegree F T hT :=
  Module.finrank_pos

/-- The jump property transported along an isomorphism with a Weil restriction from
intermediate fields of `Ω/K` contained in a finite Galois extension `E` of `K`. -/
theorem localGeometricCharacterCongruence_eq_of_iso_weil {I : Type u} [Fintype I]
    (D : I → IntermediateField K Ω) [∀ i, FiniteDimensional K (D i)]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] (hD : ∀ i, D i ≤ E)
    {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (d : S ≅ WeilGm.commGroupScheme (CommRingCat.of K) (∀ i, D i))
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (huv : ⌈(u : ℝ) * Module.finrank K E⌉ = ⌈(v : ℝ) * Module.finrank K E⌉) :
    localGeometricCharacterCongruence F S u = localGeometricCharacterCongruence F S v := by
  rw [← map_localGeometricCharacterCongruence_iso F d.symm u,
    ← map_localGeometricCharacterCongruence_iso F d.symm v,
    weil_localGeometricCharacterCongruence_eq_of_ceil_eq F D E hD hu hv huv]

end Local

end Langlands.Geometry.Building
