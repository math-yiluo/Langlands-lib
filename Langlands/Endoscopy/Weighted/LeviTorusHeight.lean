import Langlands.Endoscopy.Weighted.LeviTorusUnipotent
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa
import Langlands.GroupScheme.Reductive.BaseChange

/-! # Height data built on a Levi torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u v w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A character of a split torus that pairs to zero with every cocharacter is zero. -/
theorem eq_zero_of_latticePairing_eq_zero {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (hA : IsSplitTorus A.toGrp) {ψ : characterLattice A}
    (h : ∀ ν : cocharacterLattice A, latticePairing A ψ ν = 0) : ψ = 0 := by
  apply hA.isPerfPair_latticePairing.bijective_left.1
  ext ν
  simp [h ν]

/-- A group over a nonarchimedean local field with a reductive integral model is connected: its
generic fibre is a connected reductive group. -/
theorem connectedSpace_of_isReductive_model {H : GroupScheme (Spec (CommRingCat.of F))}
    (𝒢 : LocalFieldIntegralModel F H) (h : IsReductive 𝒢.group) : ConnectedSpace H.X.left := by
  have hc : ConnectedSpace 𝒢.genericFibre.X.left :=
    (h.isConnectedReductive_baseChange _).connectedSpace
  have : IsIso 𝒢.genericIso.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Mon.forget _).map
      ((Grp.forget₂Mon _).map 𝒢.genericIso.hom))))
  exact (Scheme.Hom.homeomorph 𝒢.genericIso.hom.hom.hom.left).connectedSpace_iff.mp hc

namespace LeviTorus

variable (V : LeviTorus Rr m δ θ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A cocharacter `ν` of the Levi torus whose vector is regular in the subtorus space pairs
nontrivially with every relative root of the Levi torus in `G`. -/
theorem isGenericCocharacter_of_isRegular [LocallyOfFiniteType G.X.hom] {ν : cocharacterLattice V.torus}
    (hν : IsRegular R (Rr.subtorusSpace V.f) (Rr.vector (ν ≫ V.f))) :
    IsGenericCocharacter (CommGroupScheme.groupHom V.f ≫ i) ν := by
  intro α hα h0
  obtain ⟨hα0, hαw⟩ := mem_relativeRoots.mp hα
  rw [weightSpace_comp_eq_iSup Rr.split V.split V.f i α] at hαw
  obtain ⟨⟨χ, hχ⟩, hχw⟩ : ∃ χ : {χ : characterLattice A₀ // V.f ≫ χ = α},
      weightSpace i χ.val ≠ ⊥ := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hαw (iSup_eq_bot.mpr hc)
  have hχ0 : χ ≠ 0 := by
    rintro rfl
    exact hα0 (hχ.symm.trans Limits.comp_zero)
  obtain ⟨β, hβ, hβν⟩ := Rr.exists_root_vector_of_mem_relativeRoots (mem_relativeRoots.mpr ⟨hχ0, hχw⟩)
  have hpair : ∀ ζ : cocharacterLattice V.torus,
      latticePairing V.torus α ζ = latticePairing A₀ χ (ζ ≫ V.f) := by
    intro ζ
    rw [← hχ, latticePairing_apply, latticePairing_apply, Category.assoc]
  have hzero : ⟪β, Rr.vector (ν ≫ V.f)⟫ = 0 := by
    rw [hβν, ← hpair, h0, Int.cast_zero]
  have hres : restrictedRoot (Rr.subtorusSpace V.f) β = 0 := by
    by_contra hne
    exact hν.2 β hβ hne hzero
  have hperp : β ∈ (Rr.subtorusSpace V.f)ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hres
  apply hα0
  refine eq_zero_of_latticePairing_eq_zero V.split fun ζ => ?_
  have h1 : ⟪β, Rr.vector (ζ ≫ V.f)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Rr.vector_mem_subtorusSpace V.f ζ) hperp
  rw [hβν, ← hpair] at h1
  exact_mod_cast h1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- At a regular cocharacter `ν` of the Levi torus, the centralizer of `ν` in `G` is the Levi
subgroup `M`. -/
theorem dynamicCentralizer_isRepresentedBy [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {ν : cocharacterLattice V.torus}
    (hν : IsRegular R (Rr.subtorusSpace V.f) (Rr.vector (ν ≫ V.f))) :
    (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V.f) ≫ i)).IsRepresentedBy m := by
  have h := V.split.dynamicCentralizer_eq_torusCentralizer (CommGroupScheme.groupHom V.f ≫ i) ν
    (V.isGenericCocharacter_of_isRegular hν)
  have hc : CommGroupScheme.groupHom (ν ≫ V.f) ≫ i =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f ≫ i := rfl
  rw [hc, h]
  exact V.centralizer

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional ℝ E] in
/-- The cocharacter `ν ∘ fM` of `M` composed with `m` is the cocharacter `ν ∘ f` of `G`. -/
theorem groupHom_comp_fM_comp (ν : cocharacterLattice V.torus) :
    (CommGroupScheme.groupHom ν ≫ V.fM) ≫ m = CommGroupScheme.groupHom (ν ≫ V.f) ≫ i := by
  rw [Category.assoc, V.inLevi]
  rfl

variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- The Iwasawa decomposition at every chamber of the subtorus space, with the unipotent
subgroups `chamberUnipotent`, from `LeviCocharacterIwasawaStatement`. -/
theorem factor_and_integral (hI : GroupScheme.LeviCocharacterIwasawaStatement.{u})
    (𝒢 : LocalFieldIntegralModel F G) (ℳ : LocalFieldIntegralModel F M)
    (hG : IsReductive 𝒢.group) (hM : IsReductive ℳ.group) (hom : Nonempty (ℳ.Hom 𝒢 m))
    (hlev : 𝒢.integralPoints.comap (rationalPoints.map m) = ℳ.integralPoints)
    {S : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f)) :
    (∀ g : rationalPoints G, ∃ x : rationalPoints M, ∃ u ∈ Rr.chamberUnipotent V.f S,
      ∃ k ∈ 𝒢.integralPoints, g = u * rationalPoints.map m x * k) ∧
    ∀ u ∈ Rr.chamberUnipotent V.f S, ∀ x : rationalPoints M,
      u * rationalPoints.map m x ∈ 𝒢.integralPoints → x ∈ ℳ.integralPoints := by
  obtain ⟨ν, hν, -, hN⟩ := Rr.exists_chamberUnipotent_eq V.f hS
  have hrep : (Dynamic.centralizer ((CommGroupScheme.groupHom ν ≫ V.fM) ≫ m)).IsRepresentedBy m := by
    rw [V.groupHom_comp_fM_comp ν]
    exact V.dynamicCentralizer_isRepresentedBy hν
  have h := hI 𝒢 ℳ m hG hM hom hlev (CommGroupScheme.groupHom ν ≫ V.fM) hrep
  rw [V.groupHom_comp_fM_comp ν, ← hN] at h
  exact h

variable [IsAffine G.X.left] [IsAffine M.X.left]

/-- **Height data on a Levi torus.** Given reductive models `𝒢` of `G` and `ℳ` of `M` with
`ℳ(𝒪) = M(F) ∩ 𝒢(𝒪)`, a unit `U` whose level is `𝒢(𝒪)` and whose origin acts on `M` by `θ`,
the height data with ambient model `𝒢`, Levi model `ℳ`, embedding `m`, automorphism `θ`, the
pairing and projection of the Levi torus, and the unipotent subgroups `chamberUnipotent`. -/
def heightData (hI : GroupScheme.LeviCocharacterIwasawaStatement.{u}) {X : Type v}
    {B : TwistedSpace (rationalPoints G) X} (U : TwistedUnit B)
    (𝒢 : LocalFieldIntegralModel F G) (ℳ : LocalFieldIntegralModel F M)
    (hG : IsReductive 𝒢.group) (hM : IsReductive ℳ.group) (hom : Nonempty (ℳ.Hom 𝒢 m))
    (hK : U.K = 𝒢.integralPoints)
    (hlev : 𝒢.integralPoints.comap (rationalPoints.map m) = ℳ.integralPoints)
    (htwist : ∀ x, rationalPoints.map m (θ x) = B.ad U.origin (rationalPoints.map m x)) :
    TwistedHeightData B U M R (Rr.subtorusSpace V.f) where
  ambient := 𝒢
  levi := ℳ
  redG := hG
  redM := hM
  level := hK
  embedM := rationalPoints.map m
  injective := by
    have := V.centralizer.1
    intro x y h
    exact (cancel_mono m.hom.hom).mp h
  θ := θ
  twist := htwist
  levelM := by rw [hK]; exact hlev
  project := V.project
  pair := V.pair
  separates := V.pair_separates
  evaluate := V.pair_project
  N := Rr.chamberUnipotent V.f
  normalizes := fun _ hP x _ hu => V.conj_mem_chamberUnipotent hP x hu
  integral := fun _ hP u hu x hx =>
    (V.factor_and_integral hI 𝒢 ℳ hG hM hom hlev hP).2 u hu x (hK ▸ hx)
  factor := fun _ hP g => by
    obtain ⟨x, u, hu, k, hk, he⟩ := (V.factor_and_integral hI 𝒢 ℳ hG hM hom hlev hP).1 g
    exact ⟨x, u, hu, k, hK ▸ hk, he⟩

end LeviTorus

end Langlands.Endoscopy.Weighted
