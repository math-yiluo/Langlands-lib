import Langlands.Endoscopy.Weighted.LeviTorusUnipotent
import Langlands.Endoscopy.Weighted.LatticeFace
import Langlands.Endoscopy.LocalHeight
import Langlands.GroupScheme.Dynamic.CommonTorusIntersections
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.Representation.Plancherel.ParabolicLeviLogarithmBounds

/-! # Splitting the unipotent subgroups of a centralizer along a twisted chamber -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u w'

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RootRealization

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R)

/-- Every vector of `R` has integral inner products with the vectors of the cocharacters of
`A₀`. -/
theorem exists_int_inner {α : E} (hα : α ∈ R) :
    ∃ φ : cocharacterLattice A₀ →+ ℤ, ∀ ν, ⟪α, Rr.vector ν⟫ = φ ν := by
  rcases (Rr.roots α).mp hα with hpad | ⟨-, χ, -, hχ⟩
  · refine ⟨0, fun ν => ?_⟩
    have hα' : α ∈ Rr.spaceᗮ := by
      rw [← Rr.padSpan]
      exact Submodule.subset_span hpad
    rw [AddMonoidHom.zero_apply, Int.cast_zero]
    exact Submodule.inner_left_of_mem_orthogonal (Rr.equiv (1 ⊗ₜ ν)).property hα'
  · exact ⟨(latticePairing A₀ χ).toAddMonoidHom, fun ν => hχ ν⟩

end RootRealization

section Split

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E]
  {G M D MR : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom D.X.hom]
  {m : M ⟶ G} {incl : D ⟶ G} {r : MR ⟶ D} {rM : MR ⟶ M}
  {A₀' : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G} {R' : Finset E}
  {Rr' : RootRealization i' R'} {δ' : G ⟶ G} {θ' : rationalPoints M ≃* rationalPoints M}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ D} {R : Finset E}
  {Rr : RootRealization i₀ R} {δ : D ⟶ D} {θ : rationalPoints MR ≃* rationalPoints MR}

/-- **The splitting `u = u₁ u₂`** (Waldspurger §4.3, p. 144). Let `D → G` be a subgroup with
Levi subgroups `MR` of `D` and `M` of `G`, `MR → M` compatible with the inclusions, and Levi
tori `V'` of `M` and `V` of `MR` with a map `g : V' → V` compatible with the realizations. Let
`h` be a regular point of the space of `V'` and `S` a chamber of the space of `V` whose positive
roots contain those of `h`. Every `u` in the unipotent subgroup of `S` in `D(F)` is a product
`u₁ u₂` with `u₂` mapping into the unipotent subgroup of the chamber of `h` in `G(F)` and `u₁`
mapping to a point of `M(F)` with local height `0`.

The hypotheses are: negation stability of the relative roots of `A₀` in `D` (`hneg`), and
that for regular cocharacters `ν` of the torus of `V'`, `M` represents the dynamic centralizer
of `ν` in `G` (`hreg`). -/
theorem exists_unipotent_split [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [LocallyOfFiniteType D.X.hom] [Smooth D.X.hom] [ConnectedSpace D.X.left]
    [IsSeparated D.X.hom]
    (V' : LeviTorus Rr' m δ' θ') (V : LeviTorus Rr r δ θ) (hr : r ≫ incl = rM ≫ m)
    (hneg : ∀ χ ∈ relativeRoots i₀, -χ ∈ relativeRoots i₀)
    (hreg : ∀ ν : cocharacterLattice V'.torus,
      IsRegular R' (Rr'.subtorusSpace V'.f) (Rr'.vector (ν ≫ V'.f)) →
      (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).IsRepresentedBy m)
    (g : V'.torus ⟶ V.torus) (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    {h : E} (hh : IsRegular R' (Rr'.subtorusSpace V'.f) h)
    {S : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f)) (hsub : posSet R h ⊆ S)
    {u : rationalPoints D} (hu : u ∈ Rr.chamberUnipotent V.f S) :
    ∃ u₁ u₂ : rationalPoints D, u = u₁ * u₂ ∧
      rationalPoints.map incl u₂ ∈ Rr'.chamberUnipotent V'.f (posSet R' h) ∧
      ∃ x : rationalPoints M, rationalPoints.map incl u₁ = rationalPoints.map m x ∧
        localHeight M x = 1 := by
  classical
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  -- the cocharacter `mu` of the chamber `S`
  obtain ⟨mu, hμreg, hμS, hN⟩ := Rr.exists_chamberUnipotent_eq V.f hS
  rw [hN] at hu
  -- a cocharacter `ν` of the torus of `V'` with the signs of `h` on `R` and `R'`
  set w := Rr'.subtorusCocharacterVectorHom V'.f with hw
  have hZ : ∀ α ∈ R.filter (fun α => ⟪α, h⟫ = 0),
      ∃ φ : cocharacterLattice V'.torus →+ ℤ, ∀ ν, ⟪α, w ν⟫ = φ ν := by
    intro α hα
    obtain ⟨φ, hφ⟩ := Rr.exists_int_inner (Finset.mem_filter.mp hα).1
    refine ⟨φ.comp (AddMonoidHom.mk' (fun ν : cocharacterLattice V'.torus => ν ≫ g ≫ V.f)
      (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)), fun ν => ?_⟩
    rw [hw, RootRealization.subtorusCocharacterVectorHom_apply, hκ, hφ]
    rfl
  obtain ⟨ν, hν0, hνs⟩ := exists_sign_of_inner_eq_zero w hZ hh.1
    (fun α hα => (Finset.mem_filter.mp hα).2) (R ∪ R')
  set y := Rr'.vector (ν ≫ V'.f) with hy
  have hyw : w ν = y := rfl
  have hyreg := isRegular_and_posSet_eq_of_sign hh (Rr'.vector_mem_subtorusSpace V'.f ν)
    (fun α hα => hνs α (Finset.mem_union_right _ hα))
  have hNG : Rr'.chamberUnipotent V'.f (posSet R' h) =
      (Dynamic.unipotent (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).rationalPoints := by
    rw [← hyreg.2]
    exact Rr'.chamberUnipotent_eq V'.f hyreg.1
  have hRpos : ∀ α ∈ R, 0 < ⟪α, y⟫ → 0 < ⟪α, h⟫ := by
    intro α hα hpos
    rcases lt_trichotomy ⟪α, h⟫ 0 with hl | he | hgt
    · have := (hνs α (Finset.mem_union_left _ hα)).2 hl
      rw [hyw] at this
      linarith
    · have := hν0 α (Finset.mem_filter.mpr ⟨hα, he⟩)
      rw [hyw] at this
      linarith
    · exact hgt
  have hyD : Rr.vector (ν ≫ g ≫ V.f) = y := (hκ ν).symm
  have hyS : y ∈ Rr.subtorusSpace V.f := by
    rw [← hyD, ← Category.assoc]
    exact Rr.vector_mem_subtorusSpace V.f (ν ≫ g)
  -- the parabolic subgroup of `mu` lies in that of `ν`
  have hP : Dynamic.parabolic (CommGroupScheme.groupHom (mu ≫ V.f) ≫ i₀) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom (ν ≫ g ≫ V.f) ≫ i₀) := by
    rw [RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected Rr.split]
    intro χ hχ h0
    obtain ⟨α, hα, hαν⟩ := Rr.exists_root_vector_of_mem_relativeRoots hχ
    have hx : ⟪α, Rr.vector (mu ≫ V.f)⟫ = latticePairing A₀ χ (mu ≫ V.f) := hαν _
    have hy' : ⟪α, y⟫ = latticePairing A₀ χ (ν ≫ g ≫ V.f) := by
      rw [← hyD]
      exact hαν _
    have h0' : (0 : ℝ) ≤ latticePairing A₀ χ (mu ≫ V.f) := by exact_mod_cast h0
    suffices (0 : ℝ) ≤ latticePairing A₀ χ (ν ≫ g ≫ V.f) by exact_mod_cast this
    rw [← hy']
    rcases h0'.lt_or_eq with hpos | hzero
    · refine le_of_not_gt fun hneg' => ?_
      obtain ⟨α', hα', hα'ν⟩ := Rr.exists_root_vector_of_mem_relativeRoots (hneg χ hχ)
      have h1 : ⟪α', y⟫ = -⟪α, y⟫ := by
        rw [← hyD, hα'ν, hαν]
        simp
      have h2 : ⟪α', Rr.vector (mu ≫ V.f)⟫ = -⟪α, Rr.vector (mu ≫ V.f)⟫ := by
        rw [hα'ν, hαν]
        simp
      have h3 : α' ∈ posSet R h :=
        Finset.mem_filter.mpr ⟨hα', hRpos α' hα' (by rw [h1]; linarith)⟩
      have h4 := hsub h3
      rw [← hμS] at h4
      have h5 := (Finset.mem_filter.mp h4).2
      rw [h2] at h5
      linarith
    · have hr : restrictedRoot (Rr.subtorusSpace V.f) α = 0 := by
        by_contra hne
        exact hμreg.2 α hα hne (by rw [hx]; exact_mod_cast hzero.symm)
      rw [restrictedRoot, Submodule.orthogonalProjectionOnto_eq_zero_iff] at hr
      rw [Submodule.inner_left_of_mem_orthogonal hyS hr]
  -- `u = u₁ u₂` with `u₁` centralizing `ν` and `u₂` in the unipotent subgroup of `ν`
  have hu' : u ∈ (↑((Dynamic.unipotent (CommGroupScheme.groupHom (mu ≫ V.f) ≫ i₀) ⊓
      Dynamic.parabolic (CommGroupScheme.groupHom (ν ≫ g ≫ V.f) ≫ i₀)).carrier
        (Over.mk (𝟙 _))) : Set (rationalPoints D)) := by
    rw [SetLike.mem_coe, SubgroupFunctor.inf_carrier, Subgroup.mem_inf]
    exact ⟨hu, hP _ (Dynamic.unipotent_le_parabolic _ _ hu)⟩
  rw [Dynamic.unipotent_inf_parabolic_eq_mul] at hu'
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Set.mem_mul.mp hu'
  rw [SetLike.mem_coe, SubgroupFunctor.inf_carrier, Subgroup.mem_inf] at hu₁ hu₂
  -- the cocharacters of `D` composed with `incl`
  have hcomp : (CommGroupScheme.groupHom (ν ≫ g ≫ V.f) ≫ i₀) ≫ incl =
      CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i' := by
    change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom g ≫
      CommGroupScheme.groupHom V.f ≫ i₀) ≫ incl =
        CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V'.f ≫ i'
    simp only [Category.assoc]
    rw [← reassoc_of% V.inLevi, hr, reassoc_of% hg, V'.inLevi]
  have hcompμ : (CommGroupScheme.groupHom (mu ≫ V.f) ≫ i₀) ≫ incl =
      (CommGroupScheme.groupHom mu ≫ V.fM ≫ rM) ≫ m := by
    change (CommGroupScheme.groupHom mu ≫ CommGroupScheme.groupHom V.f ≫ i₀) ≫ incl = _
    simp only [Category.assoc]
    rw [← reassoc_of% V.inLevi, hr]
  refine ⟨u₁, u₂, rfl, ?_, ?_⟩
  · rw [hNG, rationalPoints.map_apply, ← hcomp]
    exact Dynamic.unipotent_le_comap _ incl _ hu₂.2
  · have hreg' := hreg ν hyreg.1
    have hz : rationalPoints.map incl u₁ ∈
        (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).rationalPoints := by
      rw [rationalPoints.map_apply, ← hcomp]
      exact Dynamic.centralizer_le_comap _ incl _ hu₁.2
    rw [SubgroupFunctor.rationalPoints_eq_range hreg'] at hz
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, hx.symm, ?_⟩
    have hmc := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hreg'
    have hxU : x ∈ (Dynamic.unipotent (CommGroupScheme.groupHom mu ≫ V.fM ≫ rM)).rationalPoints := by
      rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ m hmc]
      change x ≫ m.hom.hom ∈ (Dynamic.unipotent
        ((CommGroupScheme.groupHom mu ≫ V.fM ≫ rM) ≫ m)).carrier (Over.mk (𝟙 _))
      rw [← rationalPoints.map_apply, hx, rationalPoints.map_apply, ← hcompμ]
      exact Dynamic.unipotent_le_comap _ incl _ hu₁.1
    have hk : x ∈ Plancherel.rationalCommonNormKernel M := by
      rw [Plancherel.mem_rationalCommonNormKernel]
      intro χ
      rw [Plancherel.rationalCharacterEval_eq_one_of_mem_unipotent χ _ hxU, map_one]
    rw [← Plancherel.rationalNormLogarithm_ker M, MonoidHom.mem_ker] at hk
    simp [localHeight, hk]

end Split

end Langlands.Endoscopy.Weighted
