import Langlands.Representation.Hecke.SphericalTranslation
import Langlands.Representation.Hecke.SphericalSquareBound
import Langlands.Representation.Hecke.SimpleCornerRealizationProof
import Langlands.Representation.Hecke.MassIndicatorProducts

/-! # A local unboundedness criterion for spherical characters -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open MeasureTheory MeasureTheory.Measure Module HeckeAlgebra

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- Translation operators and wall relations in a compact open corner below `K`. -/
structure TranslationData where
  I : OpenSubgroup G
  hI : IsCompact (I : Set G)
  hIK : I ≤ K
  ι : Type v
  T : Corner μ I hI
  B : ι → Corner μ I hI
  unit : IsUnit T
  orthogonal : ∀ i j : ℕ, (star (T ^ i) * T ^ j) 1 = if i = j then (1 : Corner μ I hI) 1 else 0
  commute : ∀ i, Commute T (B i)
  pairwise : ∀ i j, Commute (B i) (B j)
  wall : ∀ i, ∃ (S : Corner μ I hI) (c d : ℝ), 0 ≤ c ∧ 0 < d ∧
    S * Corner.inclusion μ K hK hI hIK 1 = (d : ℂ) • Corner.inclusion μ K hK hI hIK 1 ∧
    T * S * T = B i ^ 2 * S + (c : ℂ) • (B i ^ 2 + B i * T)
  L : List ι
  product : (L.map B).prod * T = T ^ L.length

variable {μ K hK}

private theorem weight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : TranslationData μ K hK) (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    [FiniteDimensional ℂ (fixedVectors ρ D.I.toSubgroup)]
    (v : fixedVectors ρ K.toSubgroup) (hv : v ≠ 0) :
    let w : fixedVectors ρ D.I.toSubgroup := ⟨v, fun i => v.property ⟨i, D.hIK i.property⟩⟩
    ∃ (f : Dual ℂ (fixedVectors ρ D.I.toSubgroup)) (z : ℂ), f w ≠ 0 ∧ 1 ≤ ‖z‖ ∧
      ∀ n : ℕ, f (cornerAction μ ρ hρ D.I D.hI (D.T ^ n) w) = z ^ n * f w := by
  intro w
  let π := cornerAction μ ρ hρ D.I D.hI
  have hw : w ≠ 0 := by
    intro h
    apply hv
    apply Subtype.ext
    exact congrArg (fun y : fixedVectors ρ D.I.toSubgroup => (y : V)) h
  have he : π (Corner.inclusion μ K hK D.hI D.hIK 1) w = w := by
    apply Subtype.ext
    rw [show (π (Corner.inclusion μ K hK D.hI D.hIK 1) w : V) =
      (cornerAction μ ρ hρ K hK 1 v : V) from cornerAction_refinement μ ρ hρ K hK _ _ _ _, map_one]
    rfl
  have hinj := ((End.isUnit_iff _).mp (D.unit.map π)).1
  have hs (i : D.ι) : ∃ (S : End ℂ (fixedVectors ρ D.I.toSubgroup)) (c d : ℝ),
      0 ≤ c ∧ 0 < d ∧ S w = (d : ℂ) • w ∧
      π D.T * S * π D.T = π (D.B i) ^ 2 * S + (c : ℂ) • (π (D.B i) ^ 2 + π (D.B i) * π D.T) := by
    obtain ⟨S, c, d, hc, hd, heS, hr⟩ := D.wall i
    refine ⟨π S, c, d, hc, hd, ?_, ?_⟩
    · have eq := LinearMap.congr_fun (congrArg π heS) w
      rwa [map_mul, map_smul, End.mul_apply, LinearMap.smul_apply, he] at eq
    · simpa only [map_mul, map_add, map_smul, map_pow] using congrArg π hr
  have hp : (D.L.map (π ∘ D.B)).prod * π D.T = π D.T ^ D.L.length := by
    simpa only [map_mul, map_pow, map_list_prod, List.map_map] using congrArg π D.product
  obtain ⟨f, z, hf, hz, hfz⟩ := exists_weight_of_translation (π D.T) (π ∘ D.B) w hw hinj
    (fun i => (D.commute i).map π) (fun i j => (D.pairwise i j).map π) hs D.L hp
  exact ⟨f, z, hf, hz, fun n => by rw [map_pow]; exact hfz n⟩

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private theorem realization (χ : Corner μ K hK →ₐ[ℂ] ℂ) :
    ∃ (A : SmoothRep.{0, u, u} ℂ G), A.IsIrreducible ∧
      ∃ (v : fixedVectors A.representation K.toSubgroup)
        (l : Dual ℂ (fixedVectors A.representation K.toSubgroup)), l v ≠ 0 ∧
        ∀ X, l (cornerAction μ A.representation A.isSmooth K hK X v) = χ X := by
  let : Module (Corner μ K hK) ℂ := χ.toRingHom.toModule
  have hs : IsSimpleModule (Corner μ K hK) ℂ := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
    intro x hx y
    refine ⟨algebraMap ℂ _ (y / x), ?_⟩
    change χ (algebraMap ℂ _ (y / x)) * x = y
    rw [χ.commutes]
    exact div_mul_cancel₀ _ hx
  obtain ⟨A, hir, he⟩ := simpleCornerModuleRealization G μ K hK ℂ hs
  let := cornerModule μ A.representation A.isSmooth K hK
  have := cornerModule_isScalarTower μ A.representation A.isSmooth K hK
  obtain ⟨e⟩ := he
  let l : Dual ℂ (fixedVectors A.representation K.toSubgroup) :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := by
        intro c x
        rw [← IsScalarTower.algebraMap_smul (Corner μ K hK) c x, e.map_smul]
        change χ (algebraMap ℂ _ c) * e x = c * e x
        rw [χ.commutes]
        rfl }
  refine ⟨A, hir, e.symm 1, l, ?_, ?_⟩
  · change e (e.symm 1) ≠ 0
    rw [e.apply_symm_apply]
    exact one_ne_zero
  · intro X
    change e (X • e.symm 1) = _
    rw [e.map_smul, e.apply_symm_apply]
    exact mul_one (χ X)

/-- The local criterion uses only admissibility of smooth irreducibles,
the corner relations and the orthogonality of the translation powers. -/
theorem unbounded [IsMulRightInvariant μ] [IsInvInvariant μ]
    (D : TranslationData μ K hK)
    (had : ∀ A : SmoothRep.{0, u, u} ℂ G, A.IsIrreducible → IsAdmissible A.representation)
    (χ : Corner μ K hK →ₐ[ℂ] ℂ) (C : ℝ) :
    ∃ X : Corner μ K hK, C * ((star X * X) 1).re < ‖χ X‖ ^ 2 := by
  by_contra! h
  obtain ⟨A, ha, v, l, hv, hl⟩ := realization χ
  have := (had A ha).2 D.I
  have hv0 : v ≠ 0 := fun he => hv (by rw [he, map_zero])
  let w : fixedVectors A.representation D.I.toSubgroup :=
    ⟨v, fun i => v.property ⟨i, D.hIK i.property⟩⟩
  obtain ⟨f, z, hf, hz, he⟩ := weight D A.representation A.isSmooth v hv0
  obtain ⟨R, hR, hbound⟩ := matrix_bound (μ := μ) K hK A.representation A.isSmooth ha
    D.I D.hI D.hIK v l hv C (fun X => by rw [hl]; exact h X) f
  let p := f.comp ((LinearMap.applyₗ w).comp
    (cornerAction μ A.representation A.isSmooth D.I D.hI).toLinearMap)
  exact incompatible_powers (Corner.evalLinear D.I D.hI μ 1) D.T D.orthogonal
    p R hR hbound z (f w) hz hf he

end Langlands.Hecke.SphericalTranslation
