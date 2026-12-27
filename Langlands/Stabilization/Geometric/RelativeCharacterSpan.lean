import Langlands.Stabilization.Geometric.RelativeHeightSurjectivityProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # The character obstruction to a change of relative rank -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

private theorem real_separator {X : Type*} [AddCommGroup X] (S : AddSubgroup X) (x : X)
    (h : ∀ n : ℤ, n ≠ 0 → n • x ∉ S) :
    ∃ f : X →+ ℝ, (∀ y ∈ S, f y = 0) ∧ f x = 1 := by
  let q := QuotientAddGroup.mk' S
  have hi : Function.Injective (zmultiplesHom _ (q x)) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    by_contra hne
    apply h n hne
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (n • x) = 0
    rw [map_zsmul]
    exact hn
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (zmultiplesHom _ (q x)) hi (zmultiplesHom ℝ 1)
  refine ⟨g.comp q, ?_, ?_⟩
  · intro y hy
    have he : q y = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [AddMonoidHom.comp_apply, he, map_zero]
  · simpa only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_zsmul] using
      DFunLike.congr_fun hg (1 : ℤ)

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))} (m : M ⟶ G)

local notation "b" => algebraBaseMap F K
local notation "L" => GroupScheme.baseChange b

/-- Characters inherited from the ground field, together with the
restrictions of all ambient characters over the larger field. -/
def relativeCharacters (K : Type u) [Field K] [Algebra F K] (m : M ⟶ G) :
    AddSubgroup (rationalCharacters ((GroupScheme.baseChange (algebraBaseMap F K)).obj M)) :=
  (rationalCharacters.baseChange (G := M) (algebraBaseMap F K)).range ⊔
    (characterRestrict ((GroupScheme.baseChange (algebraBaseMap F K)).map m)).range

/-- An extra relative direction is precisely a nontorsion class of
characters modulo the two inherited subgroups. -/
theorem projectRelative_injective_iff :
    Function.Injective (projectRelative b m) ↔
      ∀ χ, ∃ n : ℤ, n ≠ 0 ∧ n • χ ∈ relativeCharacters K m := by
  constructor
  · intro hi χ
    by_contra! h
    obtain ⟨f, hf, hχ⟩ := real_separator (relativeCharacters K m) χ h
    have hm : f ∈ relativeHeight ((L).map m) := by
      apply LinearMap.mem_ker.mpr
      apply AddMonoidHom.ext
      intro ψ
      exact hf _ ((le_sup_right : (characterRestrict ((L).map m)).range ≤
        relativeCharacters K m) ⟨ψ, rfl⟩)
    let x : relativeHeight ((L).map m) := ⟨f, hm⟩
    have hz : projectRelative b m x = 0 := by
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro ψ
      exact hf _ ((le_sup_left : (rationalCharacters.baseChange (G := M) b).range ≤
        relativeCharacters K m) ⟨ψ, rfl⟩)
    have he := hi (hz.trans (map_zero _).symm)
    have hzero : f χ = 0 := congrArg (fun y : relativeHeight ((L).map m) => y.val χ) he
    exact one_ne_zero (hχ.symm.trans hzero)
  · intro h
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hs : relativeCharacters K m ≤ x.val.ker := by
      apply sup_le
      · rintro _ ⟨ψ, rfl⟩
        exact congrArg (fun y : relativeHeight m => y.val ψ) hx
      · rintro _ ⟨ψ, rfl⟩
        have hz : ambientHeight ((L).map m) x.val = 0 := LinearMap.mem_ker.mp x.property
        exact congrArg (fun y : HeightSpace ((L).obj G) => y ψ) hz
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro χ
    obtain ⟨n, hn, hχ⟩ := h χ
    have hz : x.val (n • χ) = 0 := hs hχ
    rw [map_zsmul, zsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr hn)

theorem projectRelative_bijective_of_split_maximal
    (hM : IsConnectedReductive M) (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ M)
    (ht : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) :
    Function.Bijective (projectRelative b m) := by
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : Smooth M.X.hom := hM.smooth
  have hiK := (maximalTorusBaseChange F K M T i hi.1 hi.2.1).mp hi
  have hinj := characterRestrict_injective_of_characterRestriction characterRestriction
    (connectedReductiveFieldExtensionStatement F K M hM)
    (hiK.isMaximalSplitTorus (ht.baseChange b))
  refine ⟨(projectRelative_injective_iff m).mpr ?_, projectRelative_surjective m hM hG⟩
  intro χ
  obtain ⟨n, hn, ψ, hψ⟩ := exists_multiple_on_split_torus (K := K) hM i ht χ
  refine ⟨n, Int.natCast_ne_zero.mpr hn, ?_⟩
  apply (le_sup_left : (rationalCharacters.baseChange (G := M) b).range ≤
    relativeCharacters K m)
  refine ⟨ψ, hinj ?_⟩
  rw [natCast_zsmul, map_nsmul]
  rw [rationalCharacters.baseChange_characterRestrict] at hψ
  exact hψ

variable [NumberField F]

theorem mem_geometricPlaces_iff_characters
    (hM : IsConnectedReductive M) (hG : IsConnectedReductive G)
    (V : Finset (Place F)) (v : Place F) :
    v ∈ geometricPlaces V m ↔ v ∈ V ∧ v.isRight ∧
      ∀ χ, ∃ n : ℤ, n ≠ 0 ∧ n • χ ∈ relativeCharacters (AtPlace F v) m := by
  rw [mem_geometricPlaces, ← projectRelative_injective_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.1, fun h => ⟨h, projectRelative_surjective m hM hG⟩⟩

theorem geometricPlaces_of_split_maximal
    (hM : IsConnectedReductive M) (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ M)
    (ht : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) (V : Finset (Place F)) :
    geometricPlaces V m = V.filter fun v => v.isRight := by
  ext v
  rw [mem_geometricPlaces, Finset.mem_filter]
  exact and_congr_right fun _ => and_iff_left
    (projectRelative_bijective_of_split_maximal m hM hG i ht hi)

end Langlands.Stabilization.Geometric
