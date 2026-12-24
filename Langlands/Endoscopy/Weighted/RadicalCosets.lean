import Langlands.Endoscopy.Weighted.RankOneShell

/-! # Exhausting the radical support by integral cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital GroupScheme LeviDescentActual LeviLatticeActual
open Langlands.AlgebraicGeometry.PointTopology Nonstandard InvariantFrame
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000

/-- Distinct cosets in a right-invariant set exhaust it as soon as their
number reaches the mass of the set in units of the subgroup volume. -/
theorem cosets_exhaust_of_mass_le {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
    (du : Measure H) [du.IsMulLeftInvariant] (K : Subgroup H) (hk : MeasurableSet (K : Set H))
    (hvol : du (K : Set H) = 1) (S : Set H) {I : Type*} [Finite I]
    (hs : du S ≤ Nat.card I) (hinv : ∀ t ∈ S, ∀ k ∈ K, t * k ∈ S)
    (f : I → H) (hf : ∀ i, f i ∈ S) (hd : ∀ i j, (f i)⁻¹ * f j ∈ K → i = j)
    {t : H} (ht : t ∈ S) : ∃ i, (f i)⁻¹ * t ∈ K := by
  classical
  let := Fintype.ofFinite I
  let T := fun x : H => (fun g => x⁻¹ * g) ⁻¹' (K : Set H)
  have hm (x : H) : MeasurableSet (T x) := hk.preimage (measurable_const_mul _)
  have hv (x : H) : du (T x) = 1 := (measure_preimage_mul _ _ _).trans hvol
  have hsub (x : H) (hx : x ∈ S) : T x ⊆ S := fun g hg => by
    simpa using hinv x hx (x⁻¹ * g) hg
  have hprod {x y g : H} (hx : g ∈ T x) (hy : g ∈ T y) : x⁻¹ * y ∈ K := by
    simpa [mul_assoc] using K.mul_mem (show x⁻¹ * g ∈ K from hx) (K.inv_mem (show y⁻¹ * g ∈ K from hy))
  have hdis : Pairwise (fun i j => Disjoint (T (f i)) (T (f j))) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hi hj => hij (hd i j (hprod hi hj))
  have hmass : du (⋃ i, T (f i)) = Nat.card I := by
    rw [measure_iUnion hdis (fun i => hm _), tsum_fintype]
    simp [hv, Nat.card_eq_fintype_card]
  by_contra! hn
  have hsep : Disjoint (⋃ i, T (f i)) (T t) := by
    refine Set.disjoint_left.mpr fun g hg ht' => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    exact hn i (hprod hi ht')
  have h : du ((⋃ i, T (f i)) ∪ T t) ≤ Nat.card I :=
    (measure_mono (Set.union_subset (Set.iUnion_subset (fun i => hsub _ (hf i))) (hsub _ ht))).trans hs
  rw [measure_union hsep (hm t), hmass, hv] at h
  exact (not_le_of_gt (ENNReal.lt_add_right (by finiteness) one_ne_zero)) h

namespace RationalLie.ToralCell
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd unipotentScheme_isAffineHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {M : IntegralModel ↥𝒪[F] F G}
  {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffineHom (M.cellLevi χ).X.hom]
  {x : Space (M.cellLevi χ)} (A : ToralCell M χ x)

local notation "U" => IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))
local notation "L" => M.cellLevi χ

omit [LocallyOfFiniteType G.X.hom] in
include A in
theorem integral_levi_of_support (m : rationalPoints (L)) {t : rationalPoints G} (ht : t ∈ U)
    (hs : t⁻¹ • leviLie M χ (m⁻¹ • x) ∈ lattice M) : leviLie M χ (m⁻¹ • x) ∈ lattice M := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨_, _, ⟨du, _, hdu⟩, _⟩ := unipotentHaar A.group M A.special χ
  exact (((A.shift_volume du hdu m).2 ⟨t, ht⟩).mp hs).1

include A in
theorem radical_cosets {I : Type*} [Finite I]
    (hr : lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x) ≤ Nat.card I)
    (m : rationalPoints (L)) (f : I → rationalPoints G) (hu : ∀ i, f i ∈ U)
    (hf : ∀ i, (f i)⁻¹ • leviLie M χ (m⁻¹ • x) ∈ lattice M)
    (hd : ∀ i j, (f i)⁻¹ * f j ∈ M.integralPoints → i = j)
    {t : rationalPoints G} (ht : t ∈ U) (hs : t⁻¹ • leviLie M χ (m⁻¹ • x) ∈ lattice M) :
    ∃ i, (f i)⁻¹ * t ∈ M.integralPoints := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨_, _, ⟨du, _, hdu⟩, _⟩ := unipotentHaar A.group M A.special χ
  obtain ⟨hv, he⟩ := A.shift_volume du hdu m
  let K : Subgroup (U) := M.integralPoints.comap (U).subtype
  have hk : MeasurableSet (K : Set (U)) :=
    (M.isOpen_integralPoints_localField.preimage continuous_subtype_val).measurableSet
  have hle : du (integralShift M χ (leviLie M χ (m⁻¹ • x))) ≤ Nat.card I := by
    rw [hv]
    simpa using ENNReal.ofReal_le_ofReal hr
  obtain ⟨hz, ht'⟩ := (he ⟨t, ht⟩).mp hs
  refine cosets_exhaust_of_mass_le (I := I) (t := ⟨t, ht⟩) du K hk hdu _ hle ?_ (fun i => ⟨f i, hu i⟩)
    (fun i => ((he ⟨f i, hu i⟩).mp (hf i)).2) (fun i j hij => hd i j hij) ht'
  intro u h k hk'
  refine ((he (u * k)).mp ?_).2
  rw [Subgroup.coe_mul, mul_inv_rev, mul_smul,
    smul_mem_lattice M (M.integralPoints.inv_mem (show (k : rationalPoints G) ∈ M.integralPoints from hk'))]
  exact (he u).mpr ⟨hz, h⟩

include A in
theorem radical_cosets_at {I : Type*} [Finite I] {z : Space G}
    (he : leviLie M χ x = z) (hr : lieDiscriminantFactor F x / lieDiscriminantFactor F z ≤ Nat.card I)
    {g : rationalPoints G} (hg : g ∈ (rationalPoints.map (M.cellLeviHom χ)).range)
    {t : rationalPoints G} (ht : t ∈ U) (hy : (g * t)⁻¹ • z ∈ lattice M) :
    g⁻¹ • z ∈ lattice M ∧ ∀ f : I → rationalPoints G, (∀ i, f i ∈ U) →
      (∀ i, (f i)⁻¹ • g⁻¹ • z ∈ lattice M) → (∀ i j, (f i)⁻¹ * f j ∈ M.integralPoints → i = j) →
        ∃ i, (f i)⁻¹ * t ∈ M.integralPoints := by
  obtain ⟨l, rfl⟩ := hg
  subst z
  rw [mul_inv_rev, mul_smul, ← map_inv, leviLie, smul_targetMapLieHom] at hy
  rw [← map_inv, leviLie, smul_targetMapLieHom]
  exact ⟨A.integral_levi_of_support l ht hy, fun f hu hf hd => A.radical_cosets hr l f hu hf hd ht hy⟩

end RationalLie.ToralCell

open RationalLie
attribute [local instance] affine_cell affine_cell_source finiteType_cell
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi
variable (C)

/-- A residue field's worth of distinct supported integral cosets, with the
opposite factorization required only at the nonintegral representatives. -/
structure RadicalRepresentatives (a b : Fin (C.parabolics.n + 1)) (i : D.I) (z : Space C.G) where
  point : LocalField.ResidueField F → rationalPoints C.G
  radical (j) : point j ∈ C.radical (C.chartVector a)
  support (j) : (point j)⁻¹ • z ∈ RationalLie.lattice C.B
  distinct (j k) : (point j)⁻¹ * point k ∈ C.B.integralPoints → j = k
  pole (j) : point j ∉ C.B.integralPoints → C.OppositePole b i (point j)

variable {C} {a b : Fin (C.parabolics.n + 1)} {i : D.I}

theorem OppositePole.of_coset {g t : rationalPoints C.G}
    (ho : C.OppositePole b i g) (ht : g⁻¹ * t ∈ C.B.integralPoints) : C.OppositePole b i t := by
  obtain ⟨n, hn, m, hm, k, hk, he⟩ := ho
  refine ⟨n, hn, m, hm, k * (g⁻¹ * t), C.B.integralPoints.mul_mem hk ht, ?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_assoc n _ k, ← he, mul_inv_cancel_left]

theorem RadicalRepresentatives.pole_of_coset {z : Space C.G}
    (R : C.RadicalRepresentatives a b i z) {t : rationalPoints C.G} (ht : t ∉ C.B.integralPoints)
    (hh : ∃ j, (R.point j)⁻¹ * t ∈ C.B.integralPoints) : C.OppositePole b i t := by
  obtain ⟨j, hj⟩ := hh
  refine (R.pole j ?_).of_coset hj
  intro h
  exact ht (by simpa using C.B.integralPoints.mul_mem h hj)

local notation "q₀" => LocalField.residueCardinality F

theorem chart_levi_range (h : C.Integral) (m : rationalPoints C.M) :
    rationalPoints.map C.i m ∈ (rationalPoints.map (C.B.cellLeviHom
      (C.modelVector h (C.chartVector a)))).range := by
  rw [C.faceGroup_range]
  have hm : rationalPoints.map C.i m ∈ (SubgroupFunctor.range C.i).rationalPoints := ⟨m, rfl⟩
  rw [((C.centralizer_iff _).mpr (C.chart_zeros a)).2] at hm
  exact hm

theorem chart_radical_mem (h : C.Integral) {g : rationalPoints C.G}
    (hg : g ∈ C.radical (C.chartVector a)) : g ∈ IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (C.B.genericCocharacter (C.modelVector h (C.chartVector a)))) := by
  rw [C.generic_modelVector]
  exact hg

set_option maxHeartbeats 500000 in
theorem oppositePole_of_representatives (h : C.Integral)
    {y : Space (C.B.cellLevi (C.modelVector h (C.chartVector a)))}
    (A : ToralCell C.B (C.modelVector h (C.chartVector a)) y) {z : Space C.G}
    (he : leviLie C.B (C.modelVector h (C.chartVector a)) y = z)
    (hr : lieDiscriminantFactor F y / lieDiscriminantFactor F z = q₀)
    (m : rationalPoints C.M)
    (hreps : (rationalPoints.map C.i m)⁻¹ • z ∈ RationalLie.lattice C.B →
      Nonempty (C.RadicalRepresentatives a b i ((rationalPoints.map C.i m)⁻¹ • z)))
    (n : rationalPoints C.G) (hn : n ∈ C.radical (C.chartVector a)) (hk : n ∉ C.B.integralPoints)
    (hy : (rationalPoints.map C.i m * n)⁻¹ • z ∈ RationalLie.lattice C.B) : C.OppositePole b i n := by
  obtain ⟨hy', hcos⟩ := A.radical_cosets_at (I := LocalField.ResidueField F) he hr.le
    (chart_levi_range (a := a) h m) (chart_radical_mem h hn) hy
  obtain ⟨R⟩ := hreps hy'
  exact R.pole_of_coset hk (hcos R.point (fun j => chart_radical_mem h (R.radical j)) R.support R.distinct)

end LocalLevi

namespace LocalLieFamily
variable (U : LocalLieFamily C e)

/-- Finite root representatives at each integral Levi conjugate. -/
def HasRadicalRepresentatives (b : RegularParameter π ρ S) (a a' : Fin (C.parabolics.n + 1))
    (i : D.I) : Prop := ∀ (c : LeviClasses (U.y b)) (m : rationalPoints C.M),
  let z := (rationalAdjoint C.G).smul (rationalPoints.map C.i m)⁻¹ ((U.family.data b).point c)
  z ∈ lattice C.B → Nonempty (C.RadicalRepresentatives a a' i z)

local notation "q₀" => LocalField.residueCardinality F

theorem value_of_representatives (he : InvariantFrame ρ e) (h : C.Integral) (hp : S ≠ Set.univ)
    (hd : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    (b : RegularParameter π ρ S) {a a' : Fin (C.parabolics.n + 1)} (hne : a ≠ a')
    {i : D.I} (hr : ∀ c : LeviClasses (U.y b),
      lieDiscriminantFactor F (U.facePoint h (C.chartVector a) (C.chart_zeros a).ge b c) /
        lieDiscriminantFactor F ((U.family.data b).point c) = q₀)
    (hu : U.HasRadicalRepresentatives b a a' i) (χ : LeviClasses (U.y b) → ℂ) :
    U.family.value b χ = ((‖(fixedFlat e ρ S).starProjection (vector e (D.datum.coroot i))‖ *
      (1 - (q₀ : ℝ)⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  have hq : 1 ≤ (q₀ : ℝ) := by exact_mod_cast (LocalField.residueCardinality_gt_one F).le
  refine U.value_of_oppositePole he h hp hd b hne i hq hr ?_ χ
  intro c m n hn hk hy
  exact LocalLevi.oppositePole_of_representatives h
    (U.facePoint_cell h (C.chartVector a) (C.chart_zeros a).ge b c)
    (U.facePoint_image h (C.chartVector a) (C.chart_zeros a).ge b c) (hr c) m (hu c m) n hn hk hy

end LocalLieFamily
end Langlands.Endoscopy.Weighted
