import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.IrreducibleIntertwining

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis
open NormalizedTwoCocycle.Extension (inl)
open scoped ComplexInnerProductSpace

/-- A subspace in a closed orthogonal sum lies in the closed sum of any subfamily
containing all summands to which it is nonorthogonal. -/
theorem le_closed_sum_of_nonorthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : Set (Submodule ℂ E)}
    (hB : B.Pairwise (fun X Y => X ⟂ Y)) (P : Submodule ℂ E → Prop)
    {Y : Submodule ℂ E} (hY : Y ≤ (sSup B).topologicalClosure)
    (hP : ∀ X ∈ B, ¬ Y ⟂ X → P X) :
    Y ≤ (⨆ i : {X // X ∈ B ∧ P X}, i.val).topologicalClosure := by
  let S := (⨆ i : {X // X ∈ B ∧ P X}, i.val).topologicalClosure
  have hS : S ≤ (sSup B).topologicalClosure :=
    Submodule.topologicalClosure_mono (iSup_le fun i => le_sSup i.2.1)
  intro y hy
  let z := y - S.starProjection y
  have hz : z ∈ (sSup B).topologicalClosure :=
    Submodule.sub_mem _ (hY hy) (hS (S.starProjection_apply_mem y))
  have hzX (X) (hX : X ∈ B) : z ∈ Xᗮ := by
    by_cases h : P X
    · have hXS : X ≤ S := (le_iSup (fun i : {X // X ∈ B ∧ P X} => i.val) ⟨X, hX, h⟩).trans
        (Submodule.le_topologicalClosure _)
      exact Submodule.orthogonal_le hXS (S.sub_starProjection_mem_orthogonal y)
    · have hYX : Y ⟂ X := Classical.byContradiction fun hn => h (hP X hX hn)
      have hSX : S ≤ Xᗮ := by
        refine Submodule.topologicalClosure_minimal _ (iSup_le fun i => ?_) X.isClosed_orthogonal
        exact hB i.2.1 hX (fun he => h (he ▸ i.2.2))
      exact Xᗮ.sub_mem (hYX hy) (hSX (S.starProjection_apply_mem y))
  have horth : z ∈ (sSup B)ᗮ := by
    have ho : (ℂ ∙ z) ⟂ sSup B := by
      rw [sSup_eq_iSup', Submodule.isOrtho_iSup_right]
      exact fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (hzX i.val i.prop)
    exact ho (Submodule.mem_span_singleton_self z)
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hz
  have he : z = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hz z horth)
  have hye : y = S.starProjection y := sub_eq_zero.mp he
  rw [hye]
  exact S.starProjection_apply_mem y

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {ε : A →* ℂˣ} {Y X : Submodule ℂ (Lp ℂ 2 ν)}

/-- Nonorthogonal irreducible summands have the same genuine character and the same
isotypic restrictions along every local embedding. -/
theorem IsKPDiscreteAutomorphicRepresentation.transfer
    (hY : IsKPDiscreteAutomorphicRepresentation ν hν ε Y)
    (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) (hne : ¬ Y ⟂ X) :
    IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧
    ∀ {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ G W) (j : G →* D.cocycle.Extension),
      IsKPL2RightTranslationIsotypic ν hν τ j Y → IsKPL2RightTranslationIsotypic ν hν τ j X := by
  have hρ (g) (x) : ‖kpL2RightAction ν hν g x‖ = ‖x‖ := (kpL2RightTranslate ν hν g).norm_map x
  rw [Submodule.isOrtho_iff_inner_eq] at hne
  push Not at hne
  obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero _ hρ hY.2 hX 1 1
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hne
  have : CompleteSpace Y := hY.2.1.completeSpace_coe
  let U := X.subtypeL ∘L u.toContinuousLinearEquiv.toContinuousLinearMap ∘L Y.orthogonalProjectionOnto
  have hU (y : Y) : U y = (u y : Lp ℂ 2 ν) := by simp [U]
  have hmap : X ≤ Y.map U.toLinearMap := by
    intro x hx
    obtain ⟨y, hy⟩ := u.surjective ⟨x, hx⟩
    exact ⟨y, y.prop, (hU y).trans (congrArg Subtype.val hy)⟩
  constructor
  · refine ⟨fun x hx a => ?_, hX⟩
    obtain ⟨y, rfl⟩ := u.surjective (⟨x, hx⟩ : X) |>.imp fun y hy => congrArg Subtype.val hy
    exact (hu (inl D.cocycle a) y ((ε a : ℂ) • y) (hY.1 y.prop a).symm).symm.trans
      (congrArg Subtype.val (map_smul u (ε a : ℂ) y))
  intro G _ W _ _ τ j hτ
  let Hom (V : Submodule ℂ (Lp ℂ 2 ν)) : Set (W →ₗ[ℂ] Lp ℂ 2 ν) :=
    {T | (∀ x, T x ∈ V) ∧ ∀ g x, T (τ g x) = kpL2RightAction ν hν (j g) (T x)}
  have trans (T) (hT : T ∈ Hom Y) : U.toLinearMap.comp T ∈ Hom X := by
    have he (x) : U (T x) = (u ⟨T x, hT.1 x⟩ : Lp ℂ 2 ν) := hU ⟨T x, hT.1 x⟩
    refine ⟨fun x => (he x).symm ▸ (u ⟨T x, hT.1 x⟩).prop, fun g x => ?_⟩
    change U (T (τ g x)) = kpL2RightAction ν hν (j g) (U (T x))
    rw [he, he]
    exact hu _ _ _ (hT.2 g x)
  obtain ⟨⟨T, hT, ht⟩, hcl⟩ := hτ
  refine ⟨⟨_, trans T hT, fun he => ht ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : u ⟨T x, hT.1 x⟩ = 0 := Subtype.ext ((hU _).symm.trans (LinearMap.congr_fun he x))
    exact congrArg Subtype.val (u.injective (hx.trans u.map_zero.symm))
  · refine hmap.trans ((Submodule.map_mono hcl).trans ((Submodule.topologicalClosure_map
      U _).trans (Submodule.topologicalClosure_mono ?_)))
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun T => iSup_le fun ht => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem (U.toLinearMap.comp T)
      (Submodule.mem_iSup_of_mem (trans T ht) ⟨x, rfl⟩)

end Langlands.KazhdanPatterson
