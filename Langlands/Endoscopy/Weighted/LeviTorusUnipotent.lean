import Langlands.Endoscopy.Weighted.LeviTorusPairing
import Langlands.GroupScheme.Rational.RootSignUnipotentLie
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Dynamic.Decomposition

/-! # The unipotent subgroups of the chambers of a Levi torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Filter Topology
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u w'

section Chambers

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E}

/-- A point `y` of `a` with the signs of a regular point `h` on the roots that do not vanish at
`h` is regular, with the same positive roots. -/
theorem isRegular_and_posSet_eq_of_sign {a : Submodule ℝ E} {h y : E}
    (hh : IsRegular R a h) (hy : y ∈ a)
    (hs : ∀ α ∈ R, (0 < ⟪α, h⟫ → 0 < ⟪α, y⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, y⟫ < 0)) :
    IsRegular R a y ∧ posSet R y = posSet R h := by
  have hzero : ∀ α ∈ R, ⟪α, h⟫ = 0 → ⟪α, y⟫ = 0 := by
    intro α hα h0
    have hr : restrictedRoot a α = 0 := by
      by_contra hne
      exact hh.2 α hα hne h0
    rw [restrictedRoot, Submodule.orthogonalProjectionOnto_eq_zero_iff] at hr
    exact Submodule.inner_left_of_mem_orthogonal hy hr
  refine ⟨⟨hy, fun α hα hne => ?_⟩, ?_⟩
  · have hne' := hh.2 α hα hne
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact ((hs α hα).2 hlt).ne
    · exact ((hs α hα).1 hlt).ne'
  · ext α
    simp only [posSet, Finset.mem_filter]
    refine and_congr_right fun hα => ⟨fun hpos => ?_, (hs α hα).1⟩
    rcases lt_trichotomy ⟪α, h⟫ 0 with hlt | heq | hgt
    · exact absurd hpos (not_lt.mpr ((hs α hα).2 hlt).le)
    · exact absurd hpos (by rw [hzero α hα heq]; exact lt_irrefl 0)
    · exact hgt

end Chambers

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}

namespace RootRealization

variable (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The vector of a cocharacter of `A₀`, as an additive map. -/
def cocharacterVectorHom : cocharacterLattice A₀ →+ E where
  toFun := Rr.vector
  map_zero' := by simp [vector]
  map_add' ν ν' := by simp [vector, TensorProduct.tmul_add]

@[simp] theorem cocharacterVectorHom_apply (ν : cocharacterLattice A₀) : Rr.cocharacterVectorHom ν = Rr.vector ν :=
  rfl

/-- The vector of the composite `ν ∘ f` of a cocharacter of `A`, as an additive map. -/
def subtorusCocharacterVectorHom (f : A ⟶ A₀) : cocharacterLattice A →+ E :=
  Rr.cocharacterVectorHom.comp (AddMonoidHom.mk' (fun ν : cocharacterLattice A => ν ≫ f)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _))

@[simp] theorem subtorusCocharacterVectorHom_apply (f : A ⟶ A₀) (ν : cocharacterLattice A) :
    Rr.subtorusCocharacterVectorHom f ν = Rr.vector (ν ≫ f) := rfl

variable [FiniteDimensional ℝ E]

/-- Every regular point of the subtorus space of `f : A → A₀` has a cocharacter `ν` of `A`
in its chamber: `ν ∘ f` is regular, with the same positive roots. -/
theorem exists_regular_cocharacter_posSet_eq (f : A ⟶ A₀) {h : E}
    (hh : IsRegular R (Rr.subtorusSpace f) h) :
    ∃ ν : cocharacterLattice A, IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧
      posSet R (Rr.vector (ν ≫ f)) = posSet R h := by
  classical
  set w : cocharacterLattice A → E := fun ν => Rr.vector (ν ≫ f) with hw
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hh.1
  set s := c.support
  let Φ : (s → ℝ) → E := fun t => ∑ k : s, t k • w k
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
  let c' : s → ℝ := fun k => c k
  have hΦc : Φ c' = h := by
    rw [← hc, Finsupp.sum]
    exact (Finset.sum_coe_sort s (fun k => c k • w k))
  have hev : ∀ᶠ t in 𝓝 c', ∀ α ∈ R,
      (0 < ⟪α, h⟫ → 0 < ⟪α, Φ t⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, Φ t⟫ < 0) := by
    rw [Filter.eventually_all_finset]
    intro α _
    have ht : Tendsto (fun t => ⟪α, Φ t⟫) (𝓝 c') (𝓝 ⟪α, h⟫) := by
      rw [← hΦc]
      exact (continuous_const.inner hΦ).tendsto c'
    refine Filter.Eventually.and ?_ ?_
    · by_cases hp : 0 < ⟪α, h⟫
      · filter_upwards [ht.eventually (lt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : ⟪α, h⟫ < 0
      · filter_upwards [ht.eventually (gt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
  have hDpos : (0 : ℝ) < D := lt_trans (one_div_pos.mpr hε) hD
  let n : s → ℤ := fun k => ⌊(D : ℝ) * c k⌋
  let t : s → ℝ := fun k => (n k : ℝ) / D
  have hdist : dist t c' < ε := by
    rw [dist_pi_lt_iff hε]
    intro k
    have h1 : (n k : ℝ) ≤ D * c k := Int.floor_le _
    have h2 : (D : ℝ) * c k < n k + 1 := Int.lt_floor_add_one _
    have h3 : 1 / (D : ℝ) < ε := by
      rw [div_lt_iff₀ hDpos]
      rw [div_lt_iff₀ hε] at hD
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : (n k : ℝ) / D ≤ c k := by rw [div_le_iff₀ hDpos]; linarith
      show (n k : ℝ) / D - c k < ε
      linarith
    · have : c k - (n k : ℝ) / D < 1 / D := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hDpos]
        linarith
      show c k - (n k : ℝ) / D < ε
      linarith
  have hsign := hball hdist
  let ν : cocharacterLattice A := ∑ k : s, n k • (k : cocharacterLattice A)
  have hν : Rr.vector (ν ≫ f) = (D : ℝ) • Φ t := by
    rw [← subtorusCocharacterVectorHom_apply, map_sum]
    simp only [map_zsmul, subtorusCocharacterVectorHom_apply, Φ, t, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, mul_div_cancel₀ _ hDpos.ne']
  refine ⟨ν, isRegular_and_posSet_eq_of_sign hh (Rr.vector_mem_subtorusSpace f ν) ?_⟩
  intro α hα
  rw [hν, real_inner_smul_right]
  exact ⟨fun hp => mul_pos hDpos ((hsign α hα).1 hp),
    fun hp => mul_neg_of_pos_of_neg hDpos ((hsign α hα).2 hp)⟩

/-- Every chamber of the subtorus space of `f` is the chamber of a cocharacter of `A`. -/
theorem exists_cocharacter_of_mem_parabolics (f : A ⟶ A₀) {S : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) :
    ∃ ν : cocharacterLattice A, IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧
      posSet R (Rr.vector (ν ≫ f)) = S := by
  classical
  obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.mp hS
  exact Rr.exists_regular_cocharacter_posSet_eq f hh

/-- Every relative root of `i` is represented by a vector of `R` in `space`, through the pairing
of characters with cocharacters. -/
theorem exists_root_vector_of_mem_relativeRoots {χ : characterLattice A₀} (hχ : χ ∈ relativeRoots i) :
    ∃ α ∈ R, ∀ ν : cocharacterLattice A₀, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  let φ : Rr.space →ₗ[ℝ] ℝ := charFunctional A₀ χ ∘ₗ Rr.equiv.symm.toLinearMap
  let α' : Rr.space := (InnerProductSpace.toDual ℝ Rr.space).symm (LinearMap.toContinuousLinearMap φ)
  have hα' : ∀ ν : cocharacterLattice A₀, ⟪(α' : E), Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
    intro ν
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Rr.space)
      (x := Rr.equiv (1 ⊗ₜ ν)) (y := LinearMap.toContinuousLinearMap φ)
    rw [Submodule.coe_inner] at h
    rw [vector, h]
    simp [φ, charFunctional_tmul]
  refine ⟨α', (Rr.roots _).mpr (Or.inr ⟨α'.property, χ, hχ, hα'⟩), hα'⟩

variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

/-- Two cocharacters of `A₀` with the same positive roots have the same dynamic unipotent
subgroup. -/
theorem unipotent_eq_of_posSet_eq {ζ₁ ζ₂ : cocharacterLattice A₀}
    (h : posSet R (Rr.vector ζ₁) = posSet R (Rr.vector ζ₂)) :
    Dynamic.unipotent (CommGroupScheme.groupHom ζ₁ ≫ i) =
      Dynamic.unipotent (CommGroupScheme.groupHom ζ₂ ≫ i) := by
  have key : ∀ ζ ζ' : cocharacterLattice A₀,
      posSet R (Rr.vector ζ) = posSet R (Rr.vector ζ') →
      Dynamic.unipotent (CommGroupScheme.groupHom ζ ≫ i) ≤
        Dynamic.unipotent (CommGroupScheme.groupHom ζ' ≫ i) := by
    intro ζ ζ' h
    rw [RelativeRoot.unipotent_le_iff_positive_rootSupport_of_smooth Rr.split]
    intro χ hχ hpos
    obtain ⟨α, hα, hαν⟩ := Rr.exists_root_vector_of_mem_relativeRoots hχ
    have hmem : α ∈ posSet R (Rr.vector ζ) := by
      rw [posSet, Finset.mem_filter, hαν]
      exact ⟨hα, by exact_mod_cast hpos⟩
    rw [h, posSet, Finset.mem_filter, hαν] at hmem
    exact_mod_cast hmem.2
  exact le_antisymm (key ζ₁ ζ₂ h) (key ζ₂ ζ₁ h.symm)

/-- The subgroups `N` of the chambers of the subtorus space of `f`: at a set `S` of roots that
is the set of positive roots of a regular cocharacter `ν ∘ f`, the rational points of
`U_G(ν ∘ f)`; at other sets, the trivial subgroup. -/
def chamberUnipotent (f : A ⟶ A₀) (S : Finset E) : Subgroup (rationalPoints G) := by
  classical
  exact if hS : ∃ ν : cocharacterLattice A,
      IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧ posSet R (Rr.vector (ν ≫ f)) = S
    then (Dynamic.unipotent (CommGroupScheme.groupHom (hS.choose ≫ f) ≫ i)).rationalPoints
    else ⊥

theorem chamberUnipotent_eq (f : A ⟶ A₀) {ν : cocharacterLattice A}
    (hν : IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f))) :
    Rr.chamberUnipotent f (posSet R (Rr.vector (ν ≫ f))) =
      (Dynamic.unipotent (CommGroupScheme.groupHom (ν ≫ f) ≫ i)).rationalPoints := by
  classical
  have hS : ∃ ν' : cocharacterLattice A,
      IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν' ≫ f)) ∧
        posSet R (Rr.vector (ν' ≫ f)) = posSet R (Rr.vector (ν ≫ f)) := ⟨ν, hν, rfl⟩
  rw [chamberUnipotent, dite_eq_left hS, Rr.unipotent_eq_of_posSet_eq hS.choose_spec.2]

/-- The subgroups `chamberUnipotent f` are the ones `RealizesUnipotent` asks for. -/
theorem realizesUnipotent_chamberUnipotent (f : A ⟶ A₀) :
    Rr.RealizesUnipotent f (Rr.chamberUnipotent f) :=
  fun _ hν => Rr.chamberUnipotent_eq f hν

/-- At every chamber `S` of the subtorus space of `f`, `chamberUnipotent f S` is the rational
points of `U_G(ν ∘ f)` for a cocharacter `ν` of `A` with positive roots `S`. -/
theorem exists_chamberUnipotent_eq (f : A ⟶ A₀) {S : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) :
    ∃ ν : cocharacterLattice A, IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧
      posSet R (Rr.vector (ν ≫ f)) = S ∧
      Rr.chamberUnipotent f S =
        (Dynamic.unipotent (CommGroupScheme.groupHom (ν ≫ f) ≫ i)).rationalPoints := by
  obtain ⟨ν, hν, rfl⟩ := Rr.exists_cocharacter_of_mem_parabolics f hS
  exact ⟨ν, hν, rfl, Rr.chamberUnipotent_eq f hν⟩

end RootRealization

namespace LeviTorus

variable {Rr : RootRealization i R} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ θ)

/-- The rational points of `M` lie in the dynamic parabolic of every cocharacter of the torus:
`M` is the centralizer of the torus. -/
theorem map_mem_parabolic (ν : cocharacterLattice V.torus) (x : rationalPoints M) :
    rationalPoints.map m x ∈
      (Dynamic.parabolic (CommGroupScheme.groupHom (ν ≫ V.f) ≫ i)).rationalPoints := by
  have hx : rationalPoints.map m x ∈
      (torusCentralizer (CommGroupScheme.groupHom V.f ≫ i)).rationalPoints := by
    rw [SubgroupFunctor.rationalPoints_eq_range V.centralizer]
    exact ⟨x, rfl⟩
  have h1 := torusCentralizer_le_dynamicCentralizer (CommGroupScheme.groupHom V.f ≫ i)
    (CommGroupScheme.groupHom ν) _ hx
  exact Dynamic.centralizer_le_parabolic _ _ h1

variable [FiniteDimensional ℝ E] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

/-- Conjugation by the rational points of `M` preserves the subgroups `chamberUnipotent` of
the chambers. -/
theorem conj_mem_chamberUnipotent {S : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (x : rationalPoints M) {u : rationalPoints G} (hu : u ∈ Rr.chamberUnipotent V.f S) :
    rationalPoints.map m x * u * (rationalPoints.map m x)⁻¹ ∈ Rr.chamberUnipotent V.f S := by
  obtain ⟨ν, -, -, hN⟩ := Rr.exists_chamberUnipotent_eq V.f hS
  rw [hN] at hu ⊢
  exact Dynamic.conj_mem_unipotent _ (V.map_mem_parabolic ν x) hu

end LeviTorus

end Langlands.Endoscopy.Weighted
