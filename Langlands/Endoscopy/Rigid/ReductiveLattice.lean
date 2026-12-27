import Langlands.Endoscopy.Rigid.AbelianizedStatement
import Langlands.Endoscopy.Rigid.YbarPlusTorNormProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof

/-! # Maps on Kaletha's reductive norm kernels and comparison for tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

namespace ReductiveObject

variable {X Y : ReductiveObject F} (hX : X.IsValid K) (hY : Y.IsValid K)
  (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (sq : X.q ≫ b = f ≫ Y.q)

local notation "A" => fundamentalGroupMap F K X.G Y.G hX.reductive hY.reductive f
local notation "B" => fundamentalGroupMap F K X.Gbar Y.Gbar hX.reductive_bar hY.reductive_bar b
local notation "Q" => fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q
local notation "R" => fundamentalGroupMap F K Y.G Y.Gbar hY.reductive hY.reductive_bar Y.q
local notation "ρ" => fundamentalGroupGalois F X.Gbar K hX.reductive_bar
local notation "τ" => fundamentalGroupGalois F Y.Gbar K hY.reductive_bar

theorem equivariant (σ : K ≃ₐ[F] K) (x : fundamentalGroup F X.Gbar K hX.reductive_bar) :
    B (ρ σ x) = τ σ (B x) :=
  (algebraicFundamentalGroupMap F K _ _ hX.reductive_bar hY.reductive_bar
    (chosenChoice F _ hX.reductive_bar) (chosenChoice F _ hY.reductive_bar) b).2.2.1 σ x

include sq in
theorem square (x : fundamentalGroup F X.G K hX.reductive) : B (Q x) = R (A x) := by
  have hc := (algebraicFundamentalGroupFunctor F K).2
  have he : (B).comp Q = (R).comp A := by
    unfold fundamentalGroupMap
    rw [hc _ _ _ hX.reductive hX.reductive_bar hY.reductive_bar,
        hc _ _ _ hX.reductive hY.reductive hY.reductive_bar, sq]
  exact DFunLike.congr_fun he x

include sq in
theorem map_augmentation : augmentationImageRed hX ≤ (augmentationImageRed hY).comap B := by
  rw [augmentationImageRed, Submodule.span_le]
  rintro _ ⟨σ, m, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, equivariant hX hY b, square hX hY f b sq]
  exact Submodule.subset_span ⟨σ, A m, rfl⟩

include sq in
theorem augmentation_map_eq (ha : Function.Surjective A) :
    (augmentationImageRed hX).map B = augmentationImageRed hY := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (map_augmentation hX hY f b sq)) ?_
  rw [augmentationImageRed, Submodule.span_le]
  rintro _ ⟨σ, m, rfl⟩
  obtain ⟨x, rfl⟩ := ha m
  refine ⟨ρ σ (Q x) - Q x, Submodule.subset_span ⟨σ, x, rfl⟩, ?_⟩
  rw [map_sub, equivariant hX hY b, square hX hY f b sq]

/-- The map on the augmentation quotients for a commuting square. -/
def mapPlus (sq : X.q ≫ b = f ≫ Y.q) : YbarPlusRed hX →ₗ[ℤ] YbarPlusRed hY :=
  (augmentationImageRed hX).mapQ (augmentationImageRed hY) B (map_augmentation hX hY f b sq)

@[simp] theorem mapPlus_mk (x : fundamentalGroup F X.Gbar K hX.reductive_bar) :
    mapPlus hX hY f b sq (Submodule.Quotient.mk x) = Submodule.Quotient.mk (B x) := rfl

theorem mapPlus_injective (ha : Function.Surjective A) (hb : Function.Injective B) :
    Function.Injective (mapPlus hX hY f b sq) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mapPlus_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    ← augmentation_map_eq hX hY f b sq ha]
  rintro ⟨y, hy, he⟩
  exact hb he ▸ hy

/-- Surjectivity on the upper lattices allows the very same norm level to be used. -/
theorem normZero_map (hb : Function.Surjective B)
    {x : fundamentalGroup F X.Gbar K hX.reductive_bar} (hx : IsNormZero hX x) :
    IsNormZero hY (B x) := by
  obtain ⟨i, hi, hx⟩ := hx
  refine ⟨i, ?_, ?_⟩
  · intro σ hσ m
    obtain ⟨n, rfl⟩ := hb m
    rw [← equivariant hX hY b, hi σ hσ]
  · simp_rw [← equivariant hX hY b]
    rw [← map_sum, hx, map_zero]

theorem mapPlus_mem (hb : Function.Surjective B) :
    YbarPlusTorRed hX ≤ (YbarPlusTorRed hY).comap (mapPlus hX hY f b sq) := by
  rw [YbarPlusTorRed, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨B x, normZero_map hX hY b hb hx, rfl⟩

/-- Pushforward of norm-kernel classes when the map on the quotient groups induces a
surjection on fundamental groups. -/
def mapTor (hb : Function.Surjective B) : YbarPlusTorRed hX →ₗ[ℤ] YbarPlusTorRed hY :=
  (mapPlus hX hY f b sq).restrict (mapPlus_mem hX hY f b sq hb)

theorem mapTor_injective (ha : Function.Surjective A) (hb : Function.Bijective B) :
    Function.Injective (mapTor hX hY f b sq hb.2) := fun _ _ he =>
  Subtype.ext (mapPlus_injective hX hY f b sq ha hb.1 (congrArg Subtype.val he))

theorem mapTor_surjective (hb : Function.Bijective B) :
    Function.Surjective (mapTor hX hY f b sq hb.2) := by
  have hr : YbarPlusTorRed hY ≤ (YbarPlusTorRed hX).map (mapPlus hX hY f b sq) := by
    rw [YbarPlusTorRed, Submodule.span_le]
    rintro _ ⟨y, ⟨i, hi, hy⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hb.2 y
    refine ⟨Submodule.Quotient.mk x, Submodule.subset_span ⟨x, ⟨i, ?_, ?_⟩, rfl⟩, rfl⟩
    · intro σ hσ m
      apply hb.1
      rw [equivariant hX hY b, hi σ hσ]
    · apply hb.1
      simp only [map_sum, equivariant hX hY b, map_zero]
      exact hy
  intro y
  obtain ⟨x, hx, he⟩ := hr y.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

end ReductiveObject

namespace TorusObject

variable {T : TorusObject F} (hT : T.IsValid K)

/-- Regard a torus as a reductive group with the chosen simply connected cover. -/
abbrev IsValid.reductiveObject (hT : T.IsValid K) : ReductiveObject F :=
  let a := chosenChoice F T.S.toGrp hT.isTorus.isConnectedReductive_of_fieldSplitting
  ⟨T.Z, T.S.toGrp, T.Sbar.toGrp, a.derived, a.cover, T.z, CommGroupScheme.groupHom T.q,
    a.derivedInclusion, a.covering⟩

omit [IsSepClosure F K] in
theorem IsValid.reductiveObject_valid : hT.reductiveObject.IsValid K :=
  ⟨hT.isTorus.isConnectedReductive_of_fieldSplitting,
    hT.isTorus_bar.isConnectedReductive_of_fieldSplitting, hT.mono,
    fun _ _ _ _ _ => Commute.all _ _, hT.finite,
    (chosenChoice F T.S.toGrp hT.isTorus.isConnectedReductive_of_fieldSplitting).isCover,
    hT.surjective, hT.ker⟩

local notation "c" => torusToFundamental F K T.Sbar hT.isTorus_bar
local notation "ν" => torusAction F K T.Sbar
local notation "ρ" => fundamentalGroupGalois F T.Sbar.toGrp K
  hT.isTorus_bar.isConnectedReductive_of_fieldSplitting

theorem IsValid.exists_torus_representative (y : YbarPlusTorRed hT.reductiveObject_valid) :
    ∃ x : Ylat F K T.Sbar, YbarPlus.mk T.q x ∈ Submodule.torsion ℤ (YbarPlus (K := K) T.q) ∧
      Submodule.Quotient.mk (c x) = y.val := by
  have h := y.property
  generalize y.val = v at h ⊢
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m, ⟨i, hi, hz⟩, rfl⟩ := hv
    have hc := (torusFundamental F K T.Sbar hT.isTorus_bar).1
    obtain ⟨x, rfl⟩ := hc.2 m
    have he (σ : K ≃ₐ[F] K) (a : Ylat F K T.Sbar) : c (ν σ a) = ρ σ (c a) :=
      DFunLike.congr_fun ((c).isIntertwining' σ) a
    have ht (σ : K ≃ₐ[F] K) (hσ : σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)))
        (a : Ylat F K T.Sbar) : ν σ a = a :=
      hc.1 ((he σ a).trans (hi σ hσ _))
    refine ⟨x, (ybarPlusTorNorm F K T hT i ht).2 x ?_, rfl⟩
    apply hc.1
    simp only [map_sum, he, map_zero]
    exact hz
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨x + y, Submodule.add_mem _ hx hy, by rw [map_add]; rfl⟩
  | smul n a _ ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨n • x, Submodule.smul_mem _ _ hx, by rw [map_smul]; rfl⟩

theorem IsValid.family_eq {W : UExtension F K} {t : TorusFamily W}
    {i j : ReductiveFamily W} (hi : IsKalethaReductiveFamily W t i)
    (hj : IsKalethaReductiveFamily W t j) (y : YbarPlusTorRed hT.reductiveObject_valid) :
    i _ hT.reductiveObject_valid y = j _ hT.reductiveObject_valid y := by
  obtain ⟨x, hx, hy⟩ := hT.exists_torus_representative y
  have he : fundamentalGroupMap F K T.Sbar.toGrp T.Sbar.toGrp
      hT.isTorus_bar.isConnectedReductive_of_fieldSplitting
      hT.isTorus_bar.isConnectedReductive_of_fieldSplitting (𝟙 _) (c x) = c x := by
    unfold fundamentalGroupMap
    rw [(algebraicFundamentalGroupFunctor F K).1 _
      hT.isTorus_bar.isConnectedReductive_of_fieldSplitting,
      (algebraicFundamentalGroupComparison F K _
        hT.isTorus_bar.isConnectedReductive_of_fieldSplitting).2.1]
    rfl
  rw [← he] at hy
  have hz : T.z ≫ 𝟙 _ = 𝟙 _ ≫ T.z := by simp
  have hq : CommGroupScheme.groupHom T.q ≫ 𝟙 _ = 𝟙 _ ≫ CommGroupScheme.groupHom T.q := by simp
  exact (hi.extends_torus T hT _ hT.reductiveObject_valid (𝟙 _) (𝟙 _) (𝟙 _) hz hq
    ⟨_, hx⟩ y x rfl hy).symm.trans (hj.extends_torus T hT _ hT.reductiveObject_valid
    (𝟙 _) (𝟙 _) (𝟙 _) hz hq ⟨_, hx⟩ y x rfl hy)

end TorusObject

end Langlands.Endoscopy.Rigid
