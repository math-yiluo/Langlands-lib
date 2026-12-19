import Langlands.Endoscopy.Weighted.LeviFaceCocharacters
import Langlands.LinearAlgebra.GMFamilyFaceRefinement
import Langlands.GroupScheme.IntegralModel.DynamicLimitIntegrality
import Langlands.GroupScheme.Dynamic.DominantCombinationInclusions

/-! # Actual heights on the Levi subgroups of the faces of the connected centralizer -/

noncomputable section

universe u v w w'

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.GroupScheme

/-- The cocharacter `ν ≫ f` of `B`, sent into `G` by `j`, is the cocharacter `ν` of `A` sent into
`G` by `f` followed by `j`. -/
theorem groupHom_comp_comp {S : Scheme.{u}} {A B : CommGroupScheme S} {G : GroupScheme S}
    (ν : cocharacterLattice A) (f : A ⟶ B) (j : B.toGrp ⟶ G) :
    CommGroupScheme.groupHom (ν ≫ f) ≫ j =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f ≫ j := by
  apply hom_ext_points
  intro U t
  simp only [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_comp]

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology
open Classical

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RootRealization

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

theorem vector_add (ν ν' : cocharacterLattice A₀) :
    Rr.vector (ν + ν') = Rr.vector ν + Rr.vector ν' := by
  simp only [vector, TensorProduct.tmul_add, map_add, Submodule.coe_add]

theorem vector_zsmul (n : ℤ) (ν : cocharacterLattice A₀) :
    Rr.vector (n • ν) = (n : ℝ) • Rr.vector ν := by
  rw [vector, vector, TensorProduct.tmul_smul, map_zsmul, Submodule.coe_smul_of_tower,
    Int.cast_smul_eq_zsmul]

/-- The vectors of the cocharacters of `A` through `f : A → A₀`, as an additive map. -/
def vectorHom (f : A ⟶ A₀) : cocharacterLattice A →+ E :=
  AddMonoidHom.mk' (fun ν => Rr.vector (ν ≫ f)) fun ν ν' => by
    rw [Preadditive.add_comp, vector_add]

theorem vector_comp_zsmul_add (f : A ⟶ A₀) (n : ℤ) (ν ν' : cocharacterLattice A) :
    Rr.vector ((n • ν + ν') ≫ f) = (n : ℝ) • Rr.vector (ν ≫ f) + Rr.vector (ν' ≫ f) := by
  rw [Preadditive.add_comp, Preadditive.zsmul_comp, vector_add, vector_zsmul]

variable [FiniteDimensional ℝ E]

/-- Every chamber of a root set `R'` in the subtorus space of `f` is cut out by a regular
cocharacter of `A`. -/
theorem exists_regular_of_mem_parabolics (f : A ⟶ A₀) {R' S : Finset E}
    (hS : S ∈ parabolics R' (Rr.subtorusSpace f)) :
    ∃ ν : cocharacterLattice A, IsRegular R' (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧
      posSet R' (Rr.vector (ν ≫ f)) = S := by
  obtain ⟨x, hx, hreg, hpos⟩ := exists_mem_addSubgroup_of_mem_parabolics
    (Λ := (Rr.vectorHom f).range)
    (fun x hx => by
      obtain ⟨ν, rfl⟩ := hx
      exact Rr.vector_mem_subtorusSpace f ν)
    (by rw [AddMonoidHom.coe_range]; exact le_rfl) hS
  obtain ⟨ν, rfl⟩ := hx
  exact ⟨ν, hreg, hpos⟩

end RootRealization

section Face

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E}

/-- **Refinement of the face by a chamber of its Levi.** For a regular cocharacter `ν'` of the
roots `R_Q` of `L_Q`, the set `Q ∪ S` with `S` the chamber of `ν'` is a chamber of `R`, cut out
by `n ν + ν'` for large `n`; the subgroup `N (Q ∪ S)` is then the unipotent radical of the
combination `χ_ν^n τ` (with `τ` the cocharacter of `ν'`), and this combination refines `χ_ν`. -/
theorem FaceLevi.exists_refinement (FLv : FaceLevi Rr V Q) (hneg : ∀ α ∈ R, -α ∈ R)
    {N : Finset E → Subgroup (rationalPoints P.D)} (hN : Rr.RealizesUnipotent V.f N)
    (ν' : cocharacterLattice V.torus)
    (hreg : IsRegular (leviRoots R Q) (Rr.subtorusSpace V.f) (Rr.vector (ν' ≫ V.f))) :
    ∃ n : ℤ,
      Q ∪ posSet (leviRoots R Q) (Rr.vector (ν' ≫ V.f)) ∈
        parabolics R (Rr.subtorusSpace V.f) ∧
      N (Q ∪ posSet (leviRoots R Q) (Rr.vector (ν' ≫ V.f))) =
        (Dynamic.unipotent (Dynamic.cocharacterCombination
          (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (range_groupHom_comp_le_centralizer _ FLv.ν ν') n)).rationalPoints ∧
      Dynamic.parabolic (Dynamic.cocharacterCombination
          (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (range_groupHom_comp_le_centralizer _ FLv.ν ν') n) ≤
        Dynamic.parabolic (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀) ∧
      Dynamic.unipotent (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀) ≤
        Dynamic.unipotent (Dynamic.cocharacterCombination
          (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
          (range_groupHom_comp_le_centralizer _ FLv.ν ν') n) := by
  have hD := C.isConnectedReductive
  have : Smooth P.D.X.hom := hD.smooth
  have hq : Rr.vector (FLv.ν ≫ V.f) ∈ Rr.subtorusSpace V.f :=
    Rr.vector_mem_subtorusSpace V.f FLv.ν
  have hreg' := hreg
  rw [← FLv.face] at hreg'
  obtain ⟨N₁, hN₁⟩ := exists_regular_add_nsmul hneg hq hreg'
  obtain ⟨N₂, hN₂⟩ := Dynamic.exists_dominant_inclusions
    (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
    (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
    (range_groupHom_comp_le_centralizer _ FLv.ν ν')
  obtain ⟨hr, hpos⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hvec : Rr.vector ((((max N₁ N₂ : ℕ) : ℤ) • FLv.ν + ν') ≫ V.f) =
      Rr.vector (ν' ≫ V.f) + ((max N₁ N₂ : ℕ) : ℝ) • Rr.vector (FLv.ν ≫ V.f) := by
    rw [Rr.vector_comp_zsmul_add, add_comm, Int.cast_natCast]
  rw [← hvec, FLv.face] at hpos
  rw [← hvec] at hr
  have hcomb := groupHom_zsmul_add_comp (CommGroupScheme.groupHom V.f ≫ i₀) FLv.ν ν'
    ((max N₁ N₂ : ℕ) : ℤ)
  obtain ⟨hP, hU, -⟩ := hN₂ ((max N₁ N₂ : ℕ) : ℤ) (by exact_mod_cast le_max_right N₁ N₂) _
    (fun _ t => Dynamic.comp_cocharacterCombination _ _ _ _ t)
  refine ⟨(max N₁ N₂ : ℕ), ?_, ?_, hP, hU⟩
  · rw [← hpos]
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), _, hr, rfl⟩
  · rw [← hpos, hN _ hr, ← hcomb]
    rfl

end Face

/-- In the twisted space of the identity automorphism, conjugation by the origin `1` is the
identity. -/
theorem ofAut_refl_ad_one {Γ : Type*} [Group Γ] (g : Γ) :
    (TwistedSpace.ofAut (MulEquiv.refl Γ)).ad 1 g = g := by
  change ((TwistedSpace.ofAut (MulEquiv.refl Γ)).chart 1).symm
    ((TwistedSpace.ofAut (MulEquiv.refl Γ)).rightChart 1 g) = g
  rw [Equiv.symm_apply_eq]
  change 1 * g = g * 1
  rw [one_mul, mul_one]

set_option maxHeartbeats 1000000 in
/-- **Actual heights on the Levi subgroups of the faces**, from the existence of integral models
of the cocharacters of a maximal torus of a reductive model and the closedness under negation of
the roots of a split torus. -/
theorem leviFaceHeight_of (h1 : IntegralModel.TorusModelCocharacterStatement.{u})
    (h2 : SplitTorusRootNegationStatement.{u}) : LeviFaceHeightStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L UD hK ho E _ _ _ A₀ i₀ R Rr V HD hamb hemb hθ
    hpair hN Q FLv UL hKL hoL
  have hD := C.isConnectedReductive
  have : Smooth P.D.X.hom := hD.smooth
  have hneg : ∀ α ∈ R, -α ∈ R := Rr.neg_mem (h2 F P.D hD A₀ Rr.split i₀)
  obtain ⟨χ, hχ⟩ := L.exists_integral_cocharacter h1 V FLv.ν
  obtain ⟨Z, hZred, hZK⟩ := FLv.exists_model χ hχ
  have hcl : IsClosedSubgroup FLv.incl :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ FLv.represents
  have hinj : Function.Injective (rationalPoints.map FLv.incl) := by
    have := FLv.represents.1
    intro x y hxy
    exact (cancel_mono FLv.incl.hom.hom).1 hxy
  have hχν : CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀ =
      CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀ :=
    groupHom_comp_comp FLv.ν V.f i₀
  have hmemZ : ∀ x : rationalPoints FLv.group, rationalPoints.map FLv.incl x ∈
      (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫
        i₀)).rationalPoints := by
    intro x
    rw [← hχν, ← FLv.represents.2]
    exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
  have hrangeZ : ∀ y ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
      CommGroupScheme.groupHom V.f ≫ i₀)).rationalPoints,
      ∃ x, rationalPoints.map FLv.incl x = y := by
    intro y hy
    rw [← hχν, ← FLv.represents.2] at hy
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.1 hy
    exact ⟨x, rfl⟩
  have hemb' : ∀ r, rationalPoints.map FLv.incl (rationalPoints.map FLv.rL r) = HD.embedM r := by
    intro r
    rw [hemb, ← FLv.inLevi]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hmemQ : ∀ S ∈ parabolics (leviRoots R Q) (Rr.subtorusSpace V.f),
      Q ∪ S ∈ parabolics R (Rr.subtorusSpace V.f) := by
    intro S hS
    obtain ⟨ν', hreg, rfl⟩ := Rr.exists_regular_of_mem_parabolics V.f hS
    exact (FLv.exists_refinement hneg hN ν' hreg).choose_spec.1
  let levi : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))) UL
      L.R (leviRoots R Q) (Rr.subtorusSpace V.f) :=
    { ambient := Z
      levi := HD.levi
      redG := hZred
      redM := HD.redM
      level := by rw [hKL, hK, hZK]
      embedM := rationalPoints.map FLv.rL
      injective := fun x y hxy => HD.injective (by rw [← hemb', ← hemb', hxy])
      θ := HD.θ
      twist := fun r => by
        rw [hθ, hoL, ofAut_refl_ad_one]
        rfl
      levelM := by
        rw [← HD.levelM, hKL]
        ext r
        simp only [Subgroup.mem_comap, hemb']
      project := HD.project
      pair := HD.pair
      separates := HD.separates
      evaluate := HD.evaluate
      N := fun S => (HD.N (Q ∪ S)).comap (rationalPoints.map FLv.incl)
      normalizes := fun S hS r u hu => by
        show rationalPoints.map FLv.incl _ ∈ HD.N _
        rw [map_mul, map_mul, map_inv, hemb']
        exact HD.normalizes _ (hmemQ S hS) r _ hu
      integral := fun S hS u hu r hk => by
        rw [hKL, Subgroup.mem_comap, map_mul, hemb'] at hk
        exact HD.integral _ (hmemQ S hS) _ hu r hk
      factor := fun S hS g => by
        obtain ⟨ν', hreg, rfl⟩ := Rr.exists_regular_of_mem_parabolics V.f hS
        obtain ⟨n, hmem, hNeq, hP, hU⟩ := FLv.exists_refinement hneg hN ν' hreg
        obtain ⟨r, u, hu, k, hk, hx⟩ := HD.factor _ hmem (rationalPoints.map FLv.incl g)
        rw [hNeq] at hu
        have hu' : u ∈ ((Dynamic.unipotent (Dynamic.cocharacterCombination
            (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
            (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
            (range_groupHom_comp_le_centralizer _ FLv.ν ν') n)).carrier (Over.mk (𝟙 _)) :
              Set (rationalPoints P.D)) := hu
        rw [Dynamic.unipotent_combination_eq_inter_mul _ _ _ n hP hU] at hu'
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Set.mem_mul.1 hu'
        have he : HD.embedM r ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
            CommGroupScheme.groupHom V.f ≫ i₀)).rationalPoints := by
          rw [← hemb']
          exact hmemZ _
        have hw : (HD.embedM r)⁻¹ * u₂ * (HD.embedM r)⁻¹⁻¹ ∈ (Dynamic.unipotent
            (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)).rationalPoints :=
          Dynamic.conj_mem_unipotent _
            (Dynamic.centralizer_le_parabolic _ _ (Subgroup.inv_mem _ he)) hu₂
        obtain ⟨y, hy⟩ : ∃ y, y = (u₁ * HD.embedM r)⁻¹ * rationalPoints.map FLv.incl g :=
          ⟨_, rfl⟩
        have hyZ : y ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
            CommGroupScheme.groupHom V.f ≫ i₀)).rationalPoints := by
          rw [hy]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hu₁.1 he)) (hmemZ g)
        have hky : ((HD.embedM r)⁻¹ * u₂ * (HD.embedM r)⁻¹⁻¹)⁻¹ * y = k := by
          rw [hy, hx]
          group
        have hyK : y ∈ UD.K := by
          rw [hK]
          refine IntegralModel.mem_integralPoints_of_unipotent_mul C.model χ
            (w := ((HD.embedM r)⁻¹ * u₂ * (HD.embedM r)⁻¹⁻¹)⁻¹) ?_ ?_ ?_
          · rw [hχ, hχν]
            exact Subgroup.inv_mem _ hw
          · rw [hχ, hχν]
            exact hyZ
          · rw [hky]
            rw [hK] at hk
            exact hk
        obtain ⟨u₁', hu₁'⟩ := hrangeZ u₁ hu₁.1
        obtain ⟨y', hy'⟩ := hrangeZ y hyZ
        refine ⟨r, u₁', ?_, y', ?_, ?_⟩
        · show rationalPoints.map FLv.incl u₁' ∈ HD.N _
          rw [hu₁', hNeq]
          have h : u₁ ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
              CommGroupScheme.groupHom V.f ≫ i₀) ⊓ Dynamic.unipotent
                (Dynamic.cocharacterCombination
                  (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
                  (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
                  (range_groupHom_comp_le_centralizer _ FLv.ν ν') n)).carrier
                    (Over.mk (𝟙 _)) := by
            rw [Dynamic.centralizer_inf_unipotent_combination]
            exact hu₁
          exact h.2
        · rw [hKL, Subgroup.mem_comap, hy']
          exact hyK
        · apply hinj
          rw [map_mul, map_mul, hemb', hu₁', hy', hy]
          group }
  refine ⟨{ levi := levi
            j := rationalPoints.map FLv.incl
            level := fun k hk => by
              rw [hKL] at hk
              exact hk
            embed := hemb'
            leviHeight_eq := fun r => rfl
            N := (Dynamic.unipotent (CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀)).rationalPoints
            normalizes := fun l u hu => Dynamic.conj_mem_unipotent _
              (Dynamic.centralizer_le_parabolic _ _ (by rw [hχν]; exact hmemZ l)) hu
            unipotent := fun S hS v hv u hu => by
              obtain ⟨ν', hreg, rfl⟩ := Rr.exists_regular_of_mem_parabolics V.f hS
              obtain ⟨n, hmem, hNeq, hP, hU⟩ := FLv.exists_refinement hneg hN ν' hreg
              refine Subgroup.mul_mem _ hv ?_
              rw [hNeq]
              exact hU _ hu }, ?_⟩
  refine ⟨rfl, rfl, rfl, hθ, hpair, fun ν' hreg => ?_⟩
  obtain ⟨n, hmem, hNeq, hP, hU⟩ := FLv.exists_refinement hneg hN ν' hreg
  show (HD.N _).comap (rationalPoints.map FLv.incl) = _
  have hτ : (CommGroupScheme.groupHom ν' ≫ V.fM ≫ FLv.rL) ≫ FLv.incl =
      CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀ := by
    rw [Category.assoc, Category.assoc, FLv.inLevi, V.inLevi]
  rw [hNeq, Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ _ hcl,
    SubgroupFunctor.rationalPoints_comap, hτ]
  ext x
  simp only [Subgroup.mem_comap]
  have hx := hmemZ x
  constructor
  · intro h
    have h' : rationalPoints.map FLv.incl x ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
        CommGroupScheme.groupHom V.f ≫ i₀) ⊓ Dynamic.unipotent
          (Dynamic.cocharacterCombination
            (CommGroupScheme.groupHom FLv.ν ≫ CommGroupScheme.groupHom V.f ≫ i₀)
            (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)
            (range_groupHom_comp_le_centralizer _ FLv.ν ν') n)).carrier (Over.mk (𝟙 _)) :=
      ⟨hx, h⟩
    rw [Dynamic.centralizer_inf_unipotent_combination] at h'
    exact h'.2
  · intro h
    have h' : rationalPoints.map FLv.incl x ∈ (Dynamic.centralizer (CommGroupScheme.groupHom FLv.ν ≫
        CommGroupScheme.groupHom V.f ≫ i₀) ⊓ Dynamic.unipotent
          (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom V.f ≫ i₀)).carrier
            (Over.mk (𝟙 _)) :=
      ⟨hx, h⟩
    rw [← Dynamic.centralizer_inf_unipotent_combination _ _
      (range_groupHom_comp_le_centralizer _ FLv.ν ν') n] at h'
    exact h'.2

end Langlands.Endoscopy.Weighted
