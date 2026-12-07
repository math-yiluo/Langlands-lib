import Langlands.Cohomology.ArtinComparison.FreeModuleMatrixTransport
import Langlands.Cohomology.ArtinComparison.MatrixRankSplitting
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # Free cokernels of scalar presentations with a Schur complement decomposition -/

universe v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SheafOfModules

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

section Splitting

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{0}}
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- **Freeness from a Schur complement decomposition.** Let `M` be the cokernel of the morphism
of free modules whose matrix is the image of a matrix `Φ` over a commutative ring `A` acting
through `ψ : A →+* S(T)` on the sections over a terminal object. If `Φ` has an invertible minor
`B = Φ_{ρκ}` (with `ρ = e ∘ Sum.inl`) and `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`, then `M` is free of rank `d`. -/
theorem nonempty_free_iso_of_eq_mul_inv_mul {T : Cᵒᵖ} (hT : IsInitial T) {A : Type} [CommRing A]
    (ψ : A →+* S.obj.obj T) {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] {r d : ℕ} (e : Fin r ⊕ Fin d ≃ I) (κ : Fin r → K) (Φ : Matrix I K A)
    (hB : IsUnit (Φ.submatrix (e ∘ Sum.inl) κ).det)
    (hΦ : Φ = Φ.submatrix id κ * (Φ.submatrix (e ∘ Sum.inl) κ)⁻¹ *
      Φ.submatrix (e ∘ Sum.inl) id)
    {M : SheafOfModules.{0} S} (q : free I ⟶ M)
    (hq : freeMat ((Φ.map ψ).map (scalarEnd hT)) ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hq)) : Nonempty (free (Fin d) ≅ M) := by
  have hθ : (Φ.map ψ).map (scalarEnd hT) = Φ.map (scalarRingHom hT ψ) := by
    rw [Matrix.map_map]
    rfl
  revert hq
  rw [hθ]
  intro hq hc
  obtain ⟨P, Sg, Tm, h1, h2, h3⟩ := exists_splitting_of_eq_mul_inv_mul e κ Φ hB hΦ
  set θ := scalarRingHom hT ψ
  have hfπ : freeMat (Φ.map θ) ≫ freeMat (P.map θ) = 0 := by
    rw [freeMat_comp, ← Matrix.map_mul, h1, Matrix.map_zero _ θ.map_zero, freeMat_zero]
  have hσπ : freeMat (Sg.map θ) ≫ freeMat (P.map θ) = 𝟙 _ := by
    rw [freeMat_comp, ← Matrix.map_mul, h2, Matrix.map_one _ θ.map_zero θ.map_one, freeMat_one]
  have h : freeMat (P.map θ) ≫ freeMat (Sg.map θ) + freeMat (Tm.map θ) ≫ freeMat (Φ.map θ) =
      𝟙 _ := by
    rw [freeMat_comp, freeMat_comp, ← Matrix.map_mul, ← Matrix.map_mul, ← freeMat_add,
      ← Matrix.map_add _ θ.map_add, h3, Matrix.map_one _ θ.map_zero θ.map_one, freeMat_one]
  exact ⟨IsColimit.coconePointUniqueUpToIso
    (isColimitCokernelCoforkOfSplitting hfπ _ _ hσπ h) hc⟩

/-- A cokernel presentation by a morphism of finite free modules can be rewritten with a matrix
of multiplications by sections over a terminal object. -/
theorem exists_scalarEnd_matrix_of_isColimit {T : Cᵒᵖ} (hT : IsInitial T) {I K : Type}
    [Fintype I] {N : SheafOfModules.{0} S} {f : free K ⟶ free I} {π : free I ⟶ N}
    {hfπ : f ≫ π = 0} (hc : IsColimit (CokernelCofork.ofπ π hfπ)) :
    ∃ (Φ : Matrix I K (S.obj.obj T)) (hq : freeMat (Φ.map (scalarEnd hT)) ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π hq)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix I K (S.obj.obj T), Φ.map (scalarEnd hT) = freeMatOf f :=
    ⟨_, map_scalarEnd_map_app_one hT (freeMatOf f)⟩
  have h2 : freeMat (Φ.map (scalarEnd hT)) = f := by rw [hΦ, freeMat_freeMatOf]
  have hq : freeMat (Φ.map (scalarEnd hT)) ≫ π = 0 := by rw [h2, hfπ]
  exact ⟨Φ, hq, ⟨isColimitCokernelCoforkOfIsos hc (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [h2]; simp) (by simp) hq⟩⟩

end Splitting

section Presentation

variable {X : TopCat.{0}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
  {M : SheafOfModules.{0} S}

/-- A finite presentation of `M.over U` gives a cokernel presentation by a matrix of
multiplications by sections over `U`. -/
theorem exists_scalarEnd_presentation_of_presentation {U : Opens X}
    (P : (M.over U).Presentation) [P.IsFinite] :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K)
      (Φ : Matrix I K ((S.over U).obj.obj (op (Over.mk (𝟙 U))))) (q : free I ⟶ M.over U)
      (hq : freeMat (Φ.map (scalarEnd (Over.mkIdTerminal (X := U)).op)) ≫ q = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ q hq)) := by
  let : Fintype P.generators.I := Fintype.ofFinite _
  let : Fintype P.relations.I := Fintype.ofFinite _
  obtain ⟨Φ, hq, hc⟩ :=
    exists_scalarEnd_matrix_of_isColimit (Over.mkIdTerminal (X := U)).op P.isColimit
  exact ⟨P.generators.I, P.relations.I, inferInstance, inferInstance, Φ, P.generators.π, hq, hc⟩

/-- A sheaf of modules of finite presentation on a space is, near each point, the cokernel of a
morphism of finite free modules whose matrix entries are multiplications by sections. -/
theorem exists_scalarEnd_presentation [M.IsFinitePresentation] (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (I K : Type) (_ : Fintype I) (_ : Fintype K)
      (Φ : Matrix I K ((S.over U).obj.obj (op (Over.mk (𝟙 U))))) (q : free I ⟶ M.over U)
      (hq : freeMat (Φ.map (scalarEnd (Over.mkIdTerminal (X := U)).op)) ≫ q = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ q hq)) := by
  obtain ⟨σ, hσ⟩ := IsFinitePresentation.exists_quasicoherentData M
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ σ.X).mp σ.coversTop).exists_mem x
  have : (σ.presentation i).IsFinite := hσ.isFinite_presentation i
  obtain ⟨I, K, hI, hK, Φ, q, hq, hc⟩ := exists_scalarEnd_presentation_of_presentation
    (σ.presentation i)
  exact ⟨σ.X i, hi, I, K, hI, hK, Φ, q, hq, hc⟩

end Presentation

section OverMap

variable {D : Type u₂} [Category.{v₂} D] [HasPullbacks D] {K : GrothendieckTopology D}
  (R : Sheaf K RingCat.{0})
  [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{0}]
  [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- **Restriction of a scalar presentation.** Restricting along `f : X ⟶ Y` a presentation of
`M.over Y` whose matrix consists of multiplications by sections `Φ` over `Y` gives a
presentation of `M.over X` whose matrix consists of multiplications by sections `Φ'` over `X`
that agree with `Φ` on every object over `X`. -/
theorem exists_isColimit_overMap_scalarEnd {X Y : D} (f : X ⟶ Y) {I L : Type} [Fintype I]
    (Φ : Matrix I L ((R.over Y).obj.obj (op (Over.mk (𝟙 Y)))))
    (Φ' : Matrix I L ((R.over X).obj.obj (op (Over.mk (𝟙 X)))))
    (hΦ : ∀ i l (W : (Over X)ᵒᵖ),
      (R.over X).obj.map ((Over.mkIdTerminal (X := X)).op.to W) (Φ' i l) =
        (R.over Y).obj.map ((Over.mkIdTerminal (X := Y)).op.to (op ((Over.map f).obj W.unop)))
          (Φ i l))
    {M : SheafOfModules.{0} R} (q : free I ⟶ M.over Y)
    (hq : freeMat (Φ.map (scalarEnd (Over.mkIdTerminal (X := Y)).op)) ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hq)) :
    ∃ (q' : free I ⟶ M.over X)
      (hq' : freeMat (Φ'.map (scalarEnd (Over.mkIdTerminal (X := X)).op)) ≫ q' = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ q' hq')) := by
  have : (overMap R f).Additive := additive_pushforward _
  obtain ⟨q', hq', ⟨hc'⟩⟩ := exists_isColimit_freeMat_map (overMap R f)
    (overMapUnitIso f).symm _ q hq hc ((overFunctorMap R f).app M).symm
  have hmat : (Φ.map (scalarEnd (Over.mkIdTerminal (X := Y)).op)).map
      (transportEnd (overMap R f) (overMapUnitIso f).symm) =
      Φ'.map (scalarEnd (Over.mkIdTerminal (X := X)).op) := by
    exact Matrix.ext fun i l => transportEnd_overMap_scalarEnd R f _ _ _ _ (hΦ i l)
  revert hq'
  rw [hmat]
  intro hq' hc'
  exact ⟨q', hq', ⟨hc'⟩⟩

end OverMap

end Langlands.Cohomology.ArtinComparison
