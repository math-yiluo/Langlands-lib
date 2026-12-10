import Langlands.BaseChange.Unitary.SimilitudeSplitSphericalTensor
import Langlands.Representation.Hecke.DoubleCosetSandwich
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Double coset expansions in split spherical coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Langlands.Unramified Langlands.CharZeroLocalField
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

private theorem mem_doubleCoset_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {K : Subgroup G} {J : Subgroup H} (he : ∀ x, x ∈ K ↔ e x ∈ J) (g x : G) :
    x ∈ DoubleCoset.doubleCoset g K K ↔ e x ∈ DoubleCoset.doubleCoset (e g) J J := by
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨e a, (he a).mp ha, e b, (he b).mp hb, by simp only [map_mul]⟩
  · rintro ⟨a, ha, b, hb, h⟩
    change a ∈ J at ha
    change b ∈ J at hb
    refine ⟨e.symm a, (he _).mpr (by simpa only [e.apply_symm_apply] using ha),
      e.symm b, (he _).mpr (by simpa only [e.apply_symm_apply] using hb), e.injective ?_⟩
    simpa only [map_mul, e.apply_symm_apply] using h

private theorem mem_doubleCoset_prod {G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (J : Subgroup H) (g x : G × H) :
    x ∈ DoubleCoset.doubleCoset g (K.prod J) (K.prod J) ↔
      x.1 ∈ DoubleCoset.doubleCoset g.1 K K ∧ x.2 ∈ DoubleCoset.doubleCoset g.2 J J := by
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a.1, ha.1, b.1, hb.1, rfl⟩, ⟨a.2, ha.2, b.2, hb.2, rfl⟩⟩
  · rintro ⟨⟨a, ha, b, hb, h₁⟩, ⟨c, hc, d, hd, h₂⟩⟩
    exact ⟨(a, c), ⟨ha, hc⟩, (b, d), ⟨hb, hd⟩, Prod.ext h₁ h₂⟩

private theorem mem_doubleCoset_pi {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (K : ∀ i, Subgroup (G i)) (g x : ∀ i, G i) :
    x ∈ DoubleCoset.doubleCoset g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ K) ↔
      ∀ i, x i ∈ DoubleCoset.doubleCoset (g i) (K i) (K i) := by
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i (Set.mem_univ i), b i, hb i (Set.mem_univ i), rfl⟩
  · intro h
    choose a ha b hb he using h
    exact ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext he⟩

private theorem doubleCosetSphereExpansion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (hμ : μ (K : Set G) = 1) (f : SchwartzBruhat G)
    (hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup) :
    ∃ (m : ℕ) (g : Fin m → G) (c : Fin m → ℂ),
      ∀ x, f x = ∑ i, c i * (Hecke.TestFunction.doubleCosetSet K (g i)).indicator (fun _ => 1) x := by
  classical
  let C := Hecke.HeckeAlgebra.Corner μ K hK
  let a : C := ⟨f, hf⟩
  let b := Hecke.HeckeAlgebra.Corner.doubleCoset K hK μ
  have ha : a ∈ Submodule.span ℂ (Set.range b) := by
    rw [Hecke.HeckeAlgebra.Corner.span_range_doubleCoset K hK μ]
    exact Submodule.mem_top
  obtain ⟨z, hz⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  let I := {x // x ∈ z.support}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => (e i).val, fun i => z (e i).val, fun x => ?_⟩
  let ev : C →ₗ[ℂ] ℂ :=
    { toFun := fun a => a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh := congrArg ev hz.symm
  change f x = ev (z.sum fun g c => c • b g) at hh
  rw [hh, Finsupp.sum, map_sum]
  have hm : μ.real (K : Set G) = 1 := by rw [measureReal_def, hμ, ENNReal.toReal_one]
  simp only [map_smul]
  rw [← Finset.sum_attach]
  apply Fintype.sum_equiv e.symm
  intro i
  rw [e.apply_symm_apply]
  change z i.val * b i.val x = _
  rw [Hecke.HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one K hK μ hm]

section Supplied

variable {p : ℕ} [Fact p.Prime] {K : PadicField p}

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- The volume-one spherical double-coset test. -/
def sphericalDoubleCoset (r : ℕ) (g : GeneralLinear (r + 1) K.Carrier) :
    SphericalHeckeAlgebra K r :=
  Hecke.HeckeAlgebra.Corner.doubleCoset (sphericalOpenSubgroup K r) (sphericalOpenSubgroup_isCompact K r)
    (sphericalHaar K r) g

theorem sphericalDoubleCoset_value (T : K.TopologicalData) (r : ℕ)
    (g x : GeneralLinear (r + 1) K.Carrier) :
    sphericalValue r (sphericalDoubleCoset r g) x =
      let J := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) T.toLocalFieldData.Integers
      (DoubleCoset.doubleCoset g J J).indicator (fun _ => 1) x := by
  have h := T.eq_canonicalTopologicalData
  subst T
  let J := GeneralLinearGroup.integralSubgroup (Fin (r + 1))
    K.canonicalTopologicalData.toLocalFieldData.Integers
  change _ = (DoubleCoset.doubleCoset g J J).indicator (fun _ => 1) x
  rw [sphericalValue, sphericalDoubleCoset, Hecke.HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one
    _ _ _ (sphericalHaar_real_self K r)]
  change (DoubleCoset.doubleCoset g (sphericalOpenSubgroup K r).toSubgroup
    (sphericalOpenSubgroup K r).toSubgroup).indicator (fun _ => 1) x = _
  rw [sphericalOpenSubgroup_eq_integralGL]
  rfl

end Supplied

namespace UnramifiedSimilitudeDatum

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))
  (P : D.base.SplitCoefficients) (A : D.extension.Cycle D.generator D.degree)

local notation "K" => CharZeroLocalField.padicField F
local notation "Q" => D.upperSplitCoefficients P
local notation "E" => D.extension

private theorem indicator_prod_pair {X Y Z : Type*} {s : Set X} {t : Set Y} {u : Set Z}
    {x : X} {y : Y} {z : Z} (h : x ∈ s ↔ y ∈ t ∧ z ∈ u) :
    s.indicator (fun _ => (1 : ℂ)) x =
      t.indicator (fun _ => (1 : ℂ)) y * u.indicator (fun _ => (1 : ℂ)) z := by
  by_cases hy : y ∈ t <;> by_cases hz : z ∈ u <;> simp [h, hy, hz]

private theorem baseDoubleCoset_value (g x : D.base.G) :
    (Hecke.TestFunction.doubleCosetSet D.base.K.openSubgroup g).indicator (fun _ => (1 : ℂ)) x =
      sphericalValue r (@sphericalDoubleCoset _ _ K r (P.groupLinearEquiv g).1) (P.groupLinearEquiv x).1 *
      sphericalValue 0 (@sphericalDoubleCoset _ _ K 0 (P.groupLinearEquiv g).2) (P.groupLinearEquiv x).2 := by
  let T := CharZeroLocalField.topologicalData F
  let : T2Space F := (LocalFieldData.ofInstances F).fieldT2
  let J₁ := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (LocalFieldData.ofInstances F).Integers
  let J₂ := GeneralLinearGroup.integralSubgroup (Fin 1) (LocalFieldData.ofInstances F).Integers
  let e := P.groupLinearEquiv
  have he (y : D.base.G) : y ∈ D.base.K.subgroup ↔ e y ∈ J₁.prod J₂ :=
    P.groupLinearEquiv_mem_K_iff _ (HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances F)) y
  have hm := (mem_doubleCoset_map_iff e.toMulEquiv he g x).trans
    (mem_doubleCoset_prod J₁ J₂ (e g) (e x))
  exact (indicator_prod_pair hm).trans (congrArg₂ (· * ·)
    (sphericalDoubleCoset_value T r (e g).1 (e x).1).symm
    (sphericalDoubleCoset_value T 0 (e g).2 (e x).2).symm)

/-- Every base spherical function has a finite expansion in products of tests in
general linear rank `r + 1` and rank one. -/
theorem baseSpherical_expansion (f : SchwartzBruhat D.base.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → SphericalHeckeAlgebra K r)
      (b : Fin m → SphericalHeckeAlgebra K 0),
      ∀ x, f x = ∑ i, c i * (sphericalValue r (a i) (P.groupLinearEquiv x).1 *
        sphericalValue 0 (b i) (P.groupLinearEquiv x).2) := by
  have : D.base.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  obtain ⟨m, g, c, hg⟩ := doubleCosetSphereExpansion D.base.K.openSubgroup D.base.K.isCompact
    D.base.normalizedHaar D.base.normalizedHaar_K f hf
  refine ⟨m, c, fun i => sphericalDoubleCoset r (P.groupLinearEquiv (g i)).1,
    fun i => sphericalDoubleCoset 0 (P.groupLinearEquiv (g i)).2, fun x => (hg x).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (D.baseDoubleCoset_value P (g i) x)

private theorem upper_factor_doubleCoset (s : ℕ) (g x : GeneralLinear (s + 1) (E).L) :
    let O := (E).localData A.index
    let J := GeneralLinearGroup.integralSubgroup (Fin (s + 1)) O.Integers
    let H := GeneralLinearGroup.integralSubgroup (Fin (s + 1)) (E).integralCoefficients
    x ∈ DoubleCoset.doubleCoset g H H ↔
      ∀ i, A.linearCoordinates (s + 1) x i ∈
        DoubleCoset.doubleCoset (A.linearCoordinates (s + 1) g i) J J := by
  intro O J H
  let e := A.linearCoordinates (s + 1)
  let Kπ := Subgroup.pi Set.univ (fun _ : Fin (A.lengthPred + 1) => J)
  have h (y : GeneralLinear (s + 1) (E).L) : y ∈ H ↔ e y ∈ Kπ := by
    simp only [Kπ, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]
    exact (A.linearCoordinates_integral_iff (s + 1) y).symm
  exact (mem_doubleCoset_map_iff e.toMulEquiv h g x).trans (mem_doubleCoset_pi _ (e g) (e x))

private theorem upper_factor_doubleCoset_value (s : ℕ) (g x : GeneralLinear (s + 1) (E).L) :
    let H := GeneralLinearGroup.integralSubgroup (Fin (s + 1)) (E).integralCoefficients
    (DoubleCoset.doubleCoset g H H).indicator (fun _ => (1 : ℂ)) x =
      ∏ i, sphericalValue s (@sphericalDoubleCoset _ _ A.fieldPadic s (A.linearCoordinates (s + 1) g i))
        (A.linearCoordinates (s + 1) x i) := by
  classical
  intro H
  have hm := D.upper_factor_doubleCoset A s g x
  by_cases hx : x ∈ DoubleCoset.doubleCoset g H H
  · rw [indicator_of_mem hx]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact (sphericalDoubleCoset_value A.fieldPadicData s _ _).trans (indicator_of_mem (hm.mp hx i) _)
  · obtain ⟨i, hi⟩ := not_forall.mp (mt hm.mpr hx)
    rw [indicator_of_notMem hx]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (sphericalDoubleCoset_value A.fieldPadicData s _ _).trans (indicator_of_notMem hi _)

private def upperDoubleCosetTensor (g : D.upper.G) : D.SplitSphericalTensor A where
  linear i := sphericalDoubleCoset r
    (A.linearCoordinates (r + 1) ((Q).groupLinearEquiv g).1 i)
  multiplier i := sphericalDoubleCoset 0 (A.linearCoordinates 1 ((Q).groupLinearEquiv g).2 i)

private theorem upperDoubleCoset_value (g x : D.upper.G) :
    (Hecke.TestFunction.doubleCosetSet D.upper.K.openSubgroup g).indicator (fun _ => (1 : ℂ)) x =
      (D.upperDoubleCosetTensor P A g).toConcordant.upperFunction P x := by
  let (i : (E).I) : T2Space ((E).B i) := ((E).localData i).fieldT2
  let : T2Space (E).L := inferInstanceAs (T2Space (∀ i, (E).B i))
  let J₁ := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (E).integralCoefficients
  let J₂ := GeneralLinearGroup.integralSubgroup (Fin 1) (E).integralCoefficients
  let e := (Q).groupLinearEquiv
  have he (y : D.upper.G) : y ∈ D.upper.K.subgroup ↔ e y ∈ J₁.prod J₂ :=
    (Q).groupLinearEquiv_mem_K_iff (E).integralCoefficients (E).hasCompactPowers_iff y
  have hm := (mem_doubleCoset_map_iff e.toMulEquiv he g x).trans
    (mem_doubleCoset_prod J₁ J₂ (e g) (e x))
  rw [SplitSphericalTensor.toConcordant_upperFunction]
  exact (indicator_prod_pair hm).trans (congrArg₂ (· * ·)
    (D.upper_factor_doubleCoset_value A r (e g).1 (e x).1)
    (D.upper_factor_doubleCoset_value A 0 (e g).2 (e x).2))

/-- Every upper spherical function has a finite expansion in cyclic spherical tensors. -/
theorem upperSpherical_expansion (φ : SchwartzBruhat D.upper.G)
    (hφ : φ ∈ Hecke.TestFunction.biInvariant D.upper.K.subgroup D.upper.K.subgroup) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → D.SplitSphericalTensor A),
      ∀ x, φ x = ∑ i, c i * (t i).toConcordant.upperFunction P x := by
  have : D.upper.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  obtain ⟨m, g, c, hg⟩ := doubleCosetSphereExpansion D.upper.K.openSubgroup D.upper.K.isCompact
    D.upper.normalizedHaar D.upper.normalizedHaar_K φ hφ
  refine ⟨m, c, fun i => D.upperDoubleCosetTensor P A (g i), fun x => (hg x).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (D.upperDoubleCoset_value P A (g i) x)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
