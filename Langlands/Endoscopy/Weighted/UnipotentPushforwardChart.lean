import Langlands.Endoscopy.Weighted.UnipotentPushforward
import Langlands.Endoscopy.Weighted.UnipotentPushforwardMeasure
import Langlands.Representation.Aubert.General.DynamicNestedParabolicTopology

/-! # The unipotent change of variables from weighted coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.UnipotentPushforward

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u

/-- The coordinates of weight at most `i` vanish. -/
def coordFiltration (F : Type u) [Field F] {n : ℕ} (d : Fin n → ℕ) (i : ℕ) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ j, d j ≤ i → v j = 0}
  add_mem' {v w} hv hw j hj := by simp [hv j hj, hw j hj]
  zero_mem' j _ := rfl
  smul_mem' c v hv j hj := by simp [hv j hj]

theorem mem_coordFiltration {F : Type u} [Field F] {n : ℕ} {d : Fin n → ℕ} {i : ℕ}
    {v : Fin n → F} : v ∈ coordFiltration F d i ↔ ∀ j, d j ≤ i → v j = 0 := Iff.rfl

attribute [local instance] Langlands.Endoscopy.Weighted.unipotentPointTop
  Langlands.Endoscopy.Weighted.unipotentPointMeasurable Langlands.Endoscopy.Weighted.lieSpaceTop
  Langlands.Endoscopy.Weighted.lieSpaceMeasurable

/-- The change of variables `u ↦ Ad(u⁻¹) Z - Z` from weighted coordinates. -/
theorem lintegral_unipotentPushforward_of_coordinates (hbij : UnipotentBijectionStatement.{u, u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (M : GroupScheme.IntegralModel ↥𝒪[F] F G)
    (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    [IsAffineHom (M.cellLevi χ).X.hom]
    [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
    (du : Measure (GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))) [du.IsHaarMeasure]
    (hdu : du {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} = 1)
    (dN : Measure (unipotentLie M χ)) [dN.IsAddHaarMeasure]
    (hdN : dN {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M} = 1)
    (z : RationalLie.Space (M.cellLevi χ))
    (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ)
    (hdet : LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu) ≠ 0)
    (φ : RationalLie.Space G → ℝ≥0∞) (hφ : Measurable φ)
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (E : (Fin n → F) ≃ₜ GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))
    (htrans : ∀ g y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
      E.symm (g * E (y + w)) k = E.symm (g * E y) k + w k)
    (ℓ : (Fin n → F) ≃L[F] unipotentLie M χ)
    (hNmem : ∀ t : GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)),
      (t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z ∈ unipotentLie M χ)
    (hNcont : Continuous fun v => ℓ.symm ⟨_, hNmem (E v)⟩)
    (hNtri : ∀ y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
      ℓ.symm ⟨_, hNmem (E (y + w))⟩ k = ℓ.symm ⟨_, hNmem (E y)⟩ k +
        ℓ.symm ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (ℓ w)) k)
    (hAgr : ∀ w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i →
      ℓ.symm ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (ℓ w)) k = 0)
    (hK : E ⁻¹' {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} =
      ℓ ⁻¹' {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M}) :
    ∫⁻ t, φ ((t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z) ∂du =
      ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
          (LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu)))⁻¹ *
        ∫⁻ N, φ N ∂dN := by
  have : IsTopologicalGroup (GroupScheme.rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : BorelSpace (GroupScheme.rationalPoints G) := ⟨rfl⟩
  have : BorelSpace (RationalLie.Space G) := ⟨rfl⟩
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space G) :=
    IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space G)
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace (Fin n → F) := borel _
  have : BorelSpace (Fin n → F) := ⟨rfl⟩
  let N : GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)) → unipotentLie M χ :=
    fun t => ⟨_, hNmem t⟩
  have hNm : Measurable N := by
    have hc : Continuous N := by
      have : N = fun t => ℓ (ℓ.symm ⟨_, hNmem (E (E.symm t))⟩) := by
        funext t
        simp [N]
      rw [this]
      exact ℓ.continuous.comp (hNcont.comp E.symm.continuous)
    exact hc.measurable
  have h := lintegral_comp_eq_of_chart hbij (V := Fin n → F) (coordFiltration F d)
    (Finset.univ.sup d) ?_ ?_ ?_ E ?_ ℓ N hNm ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu)
    ?_ hdet ?_ _ _ hK du hdu dN hdN (fun x => φ x) (hφ.comp measurable_subtype_coe)
  · exact h
  · ext v
    simp only [Submodule.mem_top, iff_true, mem_coordFiltration]
    intro j hj
    exact absurd hj (Nat.not_le.2 (hd j))
  · ext v
    simp only [Submodule.mem_bot, mem_coordFiltration]
    refine ⟨fun hv => funext fun j => hv j (Finset.le_sup (Finset.mem_univ j)), ?_⟩
    rintro rfl j _
    rfl
  · intro i i' hii' v hv j hj
    exact hv j (hj.trans hii')
  · intro g i y w hw k hk
    simp only [Pi.sub_apply]
    rw [htrans g y w i hw k hk]
    ring
  · intro i w hw k hk
    exact hAgr w i hw k hk
  · intro i y w hw k hk
    simp only [Pi.sub_apply]
    rw [hNtri y w i hw k hk]
    ring

/-- The target statement follows from weighted coordinates with the triangularity properties. -/
theorem unipotentPushforwardStatement_of_coordinates (hbij : UnipotentBijectionStatement.{u, u})
    (hcoord : ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
      GroupScheme.IsConnectedReductive G →
      ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
      GroupScheme.IsConnectedReductive
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
      ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
        [IsAffineHom (M.cellLevi χ).X.hom]
        [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
        (z : RationalLie.Space (M.cellLevi χ))
        (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ),
      LocallyOfFiniteType G.X.hom ∧
      ∃ (n : ℕ) (d : Fin n → ℕ) (E : (Fin n → F) ≃ₜ GroupScheme.IntegralModel.subgroupFunctorPoints
          (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))
        (ℓ : (Fin n → F) ≃L[F] unipotentLie M χ)
        (hNmem : ∀ t : GroupScheme.IntegralModel.subgroupFunctorPoints
            (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)),
          (t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z ∈ unipotentLie M χ),
        (∀ i, 0 < d i) ∧
        (∀ g y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
          E.symm (g * E (y + w)) k = E.symm (g * E y) k + w k) ∧
        (Continuous fun v => ℓ.symm ⟨_, hNmem (E v)⟩) ∧
        (∀ y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
          ℓ.symm ⟨_, hNmem (E (y + w))⟩ k = ℓ.symm ⟨_, hNmem (E y)⟩ k +
            ℓ.symm ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (ℓ w)) k) ∧
        (∀ w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i →
          ℓ.symm ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu (ℓ w)) k = 0) ∧
        E ⁻¹' {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} =
          ℓ ⁻¹' {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M}) :
    UnipotentPushforwardStatement.{u} := by
  intro F _ _ _ _ G _ _ hG M hspecial χ _ _ du _ hdu dN _ hdN z hu hdet φ hφ
  obtain ⟨hft, n, d, E, ℓ, hNmem, hd, htrans, hNcont, hNtri, hAgr, hK⟩ :=
    hcoord hG M hspecial χ z hu
  exact lintegral_unipotentPushforward_of_coordinates hbij M χ du hdu dN hdN z hu hdet φ hφ d hd E
    htrans ℓ hNmem hNcont hNtri hAgr hK

end Langlands.Endoscopy.Weighted.UnipotentPushforward
