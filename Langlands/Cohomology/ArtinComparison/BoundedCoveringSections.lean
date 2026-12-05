import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections

/-! # The sheaf of bounded holomorphic functions on a covering -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology (schemePointTopCatFunctor)

namespace Langlands.Cohomology.ArtinComparison

variable {X R : Over (Spec (.of ℂ))} {j : X ⟶ R} {T : TopCat} {π : T ⟶ complexPoints X}
variable {V W : Opens (complexPoints R)} {f g : T → ℂ}

/-- The structural map from the covering space to the complex point space of the ambient
scheme. -/
abbrev coveringAmbientMap (j : X ⟶ R) (π : T ⟶ complexPoints X) : T ⟶ complexPoints R :=
  π ≫ (schemePointTopCatFunctor ℂ ℂ).map j

theorem IsBoundedCoveringFunctionOn.mono (hf : IsBoundedCoveringFunctionOn j π V f)
    (hWV : W ≤ V) : IsBoundedCoveringFunctionOn j π W f := by
  refine ⟨fun t ht => hf.1 t (hWV ht), ?_⟩
  intro r hr
  obtain ⟨N, hN, C, hC⟩ := hf.2 r (hWV hr)
  exact ⟨N, hN, C, fun t ht => hC t ⟨ht.1, hWV ht.2⟩⟩

theorem IsBoundedCoveringFunctionOn.congr (hf : IsBoundedCoveringFunctionOn j π V f)
    (hfg : Set.EqOn f g ((coveringAmbientMap j π) ⁻¹' V)) :
    IsBoundedCoveringFunctionOn j π V g := by
  constructor
  · intro t ht
    obtain ⟨a, ha, he⟩ := hf.1 t ht
    refine ⟨a, ha, ?_⟩
    filter_upwards [he, (V.isOpen.preimage (coveringAmbientMap j π).hom.continuous).mem_nhds ht]
      with s hs hV
    exact (hfg hV).symm.trans hs
  · intro r hr
    obtain ⟨N, hN, C, hC⟩ := hf.2 r hr
    exact ⟨N, hN, C, fun t ht => (hfg ht.2) ▸ hC t ht⟩

theorem isBoundedCoveringFunctionOn_const (c : ℂ) :
    IsBoundedCoveringFunctionOn j π V (fun _ => c) :=
  ⟨fun _ _ => ⟨fun _ => c, isComplexAnalyticAt_const c, EventuallyEq.rfl⟩,
    fun _ _ => ⟨Set.univ, univ_mem, ‖c‖, fun _ _ => le_rfl⟩⟩

theorem IsBoundedCoveringFunctionOn.add (hf : IsBoundedCoveringFunctionOn j π V f)
    (hg : IsBoundedCoveringFunctionOn j π V g) :
    IsBoundedCoveringFunctionOn j π V (f + g) := by
  constructor
  · intro t ht
    obtain ⟨a, ha, hfa⟩ := hf.1 t ht
    obtain ⟨b, hb, hgb⟩ := hg.1 t ht
    exact ⟨a + b, ha.add hb, hfa.add hgb⟩
  · intro r hr
    obtain ⟨N, hN, C, hC⟩ := hf.2 r hr
    obtain ⟨M, hM, D, hD⟩ := hg.2 r hr
    refine ⟨N ∩ M, inter_mem hN hM, C + D, fun t ht => ?_⟩
    exact (norm_add_le (f t) (g t)).trans (add_le_add (hC t ⟨ht.1.1, ht.2⟩)
      (hD t ⟨ht.1.2, ht.2⟩))

theorem IsBoundedCoveringFunctionOn.mul (hf : IsBoundedCoveringFunctionOn j π V f)
    (hg : IsBoundedCoveringFunctionOn j π V g) :
    IsBoundedCoveringFunctionOn j π V (f * g) := by
  constructor
  · intro t ht
    obtain ⟨a, ha, hfa⟩ := hf.1 t ht
    obtain ⟨b, hb, hgb⟩ := hg.1 t ht
    exact ⟨a * b, ha.mul hb, hfa.mul hgb⟩
  · intro r hr
    obtain ⟨N, hN, C, hC⟩ := hf.2 r hr
    obtain ⟨M, hM, D, hD⟩ := hg.2 r hr
    refine ⟨N ∩ M, inter_mem hN hM, C * D, fun t ht => ?_⟩
    have hft := hC t ⟨ht.1.1, ht.2⟩
    have hgt := hD t ⟨ht.1.2, ht.2⟩
    change ‖f t * g t‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul hft hgt (norm_nonneg _) ((norm_nonneg _).trans hft)

theorem isBoundedCoveringFunctionOn_pullback {a : complexPoints R → ℂ}
    (ha : ∀ r ∈ V, IsComplexAnalyticAt a r) :
    IsBoundedCoveringFunctionOn j π V (a ∘ coveringAmbientMap j π) := by
  constructor
  · intro t ht
    exact ⟨a ∘ (schemePointTopCatFunctor ℂ ℂ).map j, (ha _ ht).pullback j, EventuallyEq.rfl⟩
  · intro r hr
    have h : ‖a r‖ < ‖a r‖ + 1 := lt_add_of_pos_right _ zero_lt_one
    refine ⟨{s | ‖a s‖ < ‖a r‖ + 1}, (ha r hr).continuousAt.norm (Iio_mem_nhds h),
      ‖a r‖ + 1, fun t ht => le_of_lt ht.1⟩

theorem exists_complexHolomorphicSections_extension (a : complexHolomorphicSections R V) :
    ∃ b : complexPoints R → ℂ, (∀ r ∈ V, IsComplexAnalyticAt b r) ∧ ∀ r : V, b r.1 = a.1 r := by
  classical
  let b : complexPoints R → ℂ := fun r => if hr : r ∈ V then a.1 ⟨r, hr⟩ else 0
  have hb (r : V) : b r.1 = a.1 r := dite_eq_left r.2
  refine ⟨b, fun r hr => ?_, hb⟩
  obtain ⟨g, hg, he⟩ := a.2 ⟨r, hr⟩
  apply hg.congr
  filter_upwards [he, V.isOpen.mem_nhds hr] with q hq hqV
  exact (hq hqV).symm.trans (hb ⟨q, hqV⟩).symm

/-- A function on the part of the covering over `V`, indexed by the fibres over `V`. -/
abbrev CoveringFibreFunctions (j : X ⟶ R) (π : T ⟶ complexPoints X)
    (V : Opens (complexPoints R)) :=
  (r : V) → {t : T // coveringAmbientMap j π t = r.1} → ℂ

private theorem coveringFibreFunctions_ext {a b : CoveringFibreFunctions j π V}
    (h : ∀ t (ht : coveringAmbientMap j π t ∈ V), a ⟨_, ht⟩ ⟨t, rfl⟩ =
      b ⟨_, ht⟩ ⟨t, rfl⟩) : a = b := by
  funext r t
  obtain ⟨r, hr⟩ := r
  obtain ⟨t, ht⟩ := t
  change coveringAmbientMap j π t = r at ht
  subst r
  exact h t hr

/-- Restriction of an ambient function to the fibres over `V`. -/
def coveringFibreFunctionsOf (j : X ⟶ R) (π : T ⟶ complexPoints X)
    (V : Opens (complexPoints R)) (f : T → ℂ) : CoveringFibreFunctions j π V :=
  fun _ t => f t.1

private theorem exists_coveringFibreFunctionsOf (a : CoveringFibreFunctions j π V) :
    ∃ f, coveringFibreFunctionsOf j π V f = a := by
  classical
  refine ⟨fun t => if ht : coveringAmbientMap j π t ∈ V then a ⟨_, ht⟩ ⟨t, rfl⟩ else 0, ?_⟩
  apply coveringFibreFunctions_ext
  intro t ht
  exact dite_eq_left ht

/-- The local condition on sections over the ambient analytic space. -/
def boundedCoveringLocal (j : X ⟶ R) (π : T ⟶ complexPoints X) :
    TopCat.LocalPredicate (fun r : complexPoints R =>
      {t : T // coveringAmbientMap j π t = r} → ℂ) where
  pred {V} a := ∃ f, IsBoundedCoveringFunctionOn j π V f ∧ coveringFibreFunctionsOf j π V f = a
  res {V W} i a ha := by
    obtain ⟨f, hf, rfl⟩ := ha
    exact ⟨f, hf.mono i.le, rfl⟩
  locality {V} a h := by
    obtain ⟨f, rfl⟩ := exists_coveringFibreFunctionsOf a
    have local_restriction (r : V) :
        ∃ (W : Opens (complexPoints R)) (_ : r.1 ∈ W) (_ : W ≤ V),
          IsBoundedCoveringFunctionOn j π W f := by
      obtain ⟨W, hrW, i, hf⟩ := h r
      obtain ⟨g, hg, he⟩ := hf
      refine ⟨W, hrW, i.le, hg.congr ?_⟩
      intro t ht
      exact congrFun (congrFun he ⟨coveringAmbientMap j π t, ht⟩) ⟨t, rfl⟩
    refine ⟨f, ⟨?_, ?_⟩, rfl⟩
    · intro t ht
      obtain ⟨W, htW, _, hf⟩ := local_restriction ⟨_, ht⟩
      exact hf.1 t htW
    · intro r hr
      obtain ⟨W, hrW, _, hf⟩ := local_restriction ⟨r, hr⟩
      obtain ⟨N, hN, C, hC⟩ := hf.2 r hrW
      exact ⟨N ∩ W, inter_mem hN (W.isOpen.mem_nhds hrW), C, fun t ht => hC t ht.1⟩

/-- The algebra of locally bounded holomorphic functions on the covering over `V`. -/
def boundedCoveringSections (j : X ⟶ R) (π : T ⟶ complexPoints X)
    (V : Opens (complexPoints R)) : Subalgebra ℂ (CoveringFibreFunctions j π V) where
  carrier := {a | (boundedCoveringLocal j π).pred a}
  algebraMap_mem' c := ⟨fun _ => c, isBoundedCoveringFunctionOn_const c, rfl⟩
  add_mem' {a b} ha hb := by
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    exact ⟨f * g, hf.mul hg, rfl⟩

/-- Restriction of bounded holomorphic sections. -/
def boundedCoveringRestrict (i : V ⟶ W) :
    boundedCoveringSections j π W →ₐ[ℂ] boundedCoveringSections j π V where
  toFun a := ⟨fun r => a.1 (i r), (boundedCoveringLocal j π).res i _ a.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Scalar holomorphic functions act by pulling them back to the covering. -/
def boundedCoveringScalar (j : X ⟶ R) (π : T ⟶ complexPoints X)
    (V : Opens (complexPoints R)) :
    complexHolomorphicSections R V →ₐ[ℂ] boundedCoveringSections j π V where
  toFun a := ⟨fun r _ => a.1 r, by
    obtain ⟨b, hb, he⟩ := exists_complexHolomorphicSections_extension a
    refine ⟨b ∘ coveringAmbientMap j π, isBoundedCoveringFunctionOn_pullback hb, ?_⟩
    exact coveringFibreFunctions_ext fun t ht => he ⟨coveringAmbientMap j π t, ht⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

instance (j : X ⟶ R) (π : T ⟶ complexPoints X) (V : Opens (complexPoints R)) :
    Algebra (complexHolomorphicSections R V) (boundedCoveringSections j π V) :=
  (boundedCoveringScalar j π V).toRingHom.toAlgebra

/-- The ring presheaf of bounded holomorphic functions. -/
def boundedCoveringPresheaf (j : X ⟶ R) (π : T ⟶ complexPoints X) :
    (complexPoints R).Presheaf CommRingCat where
  obj V := CommRingCat.of (boundedCoveringSections j π V.unop)
  map i := CommRingCat.ofHom (boundedCoveringRestrict i.unop).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of bounded holomorphic functions over the ambient analytic space. -/
def boundedCoveringSheaf (j : X ⟶ R) (π : T ⟶ complexPoints X) :
    (complexPoints R).Sheaf CommRingCat :=
  ⟨boundedCoveringPresheaf j π,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
      (TopCat.subpresheafToTypes.isSheaf (boundedCoveringLocal j π))⟩

/-- The scalar structure map for the sheaf of bounded holomorphic functions. -/
def boundedCoveringSheafScalar (j : X ⟶ R) (π : T ⟶ complexPoints X) :
    complexHolomorphicSheaf R ⟶ boundedCoveringSheaf j π where
  hom :=
    { app V := CommRingCat.ofHom (boundedCoveringScalar j π V.unop).toRingHom
      naturality _ _ _ := rfl }

end Langlands.Cohomology.ArtinComparison
