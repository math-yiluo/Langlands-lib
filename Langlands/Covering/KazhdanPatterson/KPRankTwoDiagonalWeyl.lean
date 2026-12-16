import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalLevi
import Langlands.Covering.KazhdanPatterson.KPRankTwoIntertwiningCharacter
import Langlands.Global.AdelicEisensteinPositiveParametersProof
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
  Langlands.Global.GeneralLinearGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.GeneralLinear.BlockShape

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin 2) 𝕜
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := smoothStatement (Fin 2) 𝕜
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
set_option quotPrecheck false
local notation "W" => (Over.mk (𝟙 (Spec 𝕜)) ⟶ (G).X)
local notation "D" => AdelicGroupPoints F M
local notation "Pair" => Fin 2 → Ideles F
local notation "ι" => diagonalLevi F
local notation "Line" => (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p

/-- A coordinate character of the adelic Borel Levi, obtained by varying one idèle. -/
def diagonalComponent (χ : D →* ℂˣ) (j : Fin 2) : Ideles F →* ℂˣ :=
  (χ.comp (diagonalLevi F)).comp (MonoidHom.mulSingle (fun _ : Fin 2 => Ideles F) j)

theorem diagonalComponent_mul (χ : D →* ℂˣ) (x : Pair) :
    χ (ι x) = diagonalComponent F χ 0 (x 0) * diagonalComponent F χ 1 (x 1) := by
  have he := congrArg (χ.comp (diagonalLevi F)) (Finset.univ_prod_mulSingle x)
  rw [map_prod, Fin.prod_univ_two] at he
  exact he.symm

omit [NumberField F] in
private theorem nonzero_entries (w : RationalGL F 2) :
    (w 0 0 ≠ 0 ∧ w 1 1 ≠ 0) ∨ (w 0 1 ≠ 0 ∧ w 1 0 ≠ 0) := by
  have hd := w.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  by_cases h : w 0 0 * w 1 1 = 0
  · right
    have h' : w 0 1 * w 1 0 ≠ 0 := by
      intro he
      exact hd (by rw [h, he, sub_zero])
    exact ⟨left_ne_zero_of_mul h', right_ne_zero_of_mul h'⟩
  · exact Or.inl ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

private theorem entry_eq {w : RationalGL F 2} (x y : Pair)
    (he : (AdelicGL.rational F 2 w).val * Matrix.diagonal (fun i => (y i : Adeles F)) =
      Matrix.diagonal (fun i => (x i : Adeles F)) * (AdelicGL.rational F 2 w).val)
    (i j : Fin 2) (hn : w i j ≠ 0) : y j = x i := by
  have h := congrArg (fun A => A i j) he
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (x i : Adeles F)] at h
  apply Units.ext
  exact ((isUnit_iff_ne_zero.mpr hn).map (algebraMap F (Adeles F))).mul_left_cancel h

/-- On the adelic diagonal a rational Weyl conjugation acts either identically
or by exchanging the two coordinates, uniformly over the places. -/
theorem diagonalLevi_weyl_cases {w : W} {c : M ⟶ M} (hw : IsWeylConjugation p l p l w c) :
    (∀ x : Pair, map F M M c (ι x) = ι x) ∨
    (∀ x : Pair, map F M M c (ι x) = ι ![x 1, x 0]) := by
  obtain ⟨u,hu⟩ : ∃ u : RationalGL F 2,
      adelicHomeomorph F 2 (innerAdelicPoint F G w) = AdelicGL.rational F 2 u := by
    rw [innerAdelicPoint_eq_rational, adelicHomeomorph_rational]
    exact ⟨_,rfl⟩
  have h (x y : Pair) (hy : ι y = map F M M c (ι x)) (i j : Fin 2) (hn : u i j ≠ 0) : y j = x i := by
    have ha := hw.adelic_comp_eq (ι x)
    rw [← hy, mul_assoc, eq_inv_mul_iff_mul_eq] at ha
    have he := congrArg (fun a => (adelicHomeomorph F 2 a).val) ha
    simp only [map_mul, hu, Units.val_mul, diagonalLevi_matrix] at he
    exact entry_eq F x y he i j hn
  rcases nonzero_entries F u with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · left
    intro x
    obtain ⟨y,hy⟩ := diagonalLevi_surjective F (map F M M c (ι x))
    rw [← hy]
    apply congrArg (ι)
    funext j
    fin_cases j
    · exact h x y hy 0 0 h₀
    · exact h x y hy 1 1 h₁
  · right
    intro x
    obtain ⟨y,hy⟩ := diagonalLevi_surjective F (map F M M c (ι x))
    rw [← hy]
    apply congrArg (ι)
    funext j
    fin_cases j
    · exact h x y hy 1 0 h₁
    · exact h x y hy 0 1 h₀

/-- The Weyl parameter action is detected by the action on diagonal idèles. -/
theorem weylParameter_eq_of_diagonalLevi {c c' : M ⟶ M} (pr : P ⟶ M)
    (he : ∀ x : Pair, map F M M c (ι x) = map F M M c' (ι x)) :
    weylParameter l c pr = weylParameter l c' pr := by
  have hm (m : D) : map F M M c m = map F M M c' m := by
    obtain ⟨x,rfl⟩ := diagonalLevi_surjective F m
    exact he x
  apply LinearMap.ext
  intro lam
  apply (eisensteinPositiveParameters F G P M _ p l ((family F 2).a J)
    ((family F 2).standardPresentation J)).2
  funext x
  dsimp only
  rw [weylParameter_power, weylParameter_power]
  simp only [map_comp_eq_map_map, hm]

/-- Opposite signs on the relative line imply distinct parameter actions. -/
theorem weylParameter_ne_of_opposite {c c' : M ⟶ M} (pr : P ⟶ M) (er : Line)
    (he : ∀ y, realWeylParameter l c pr (er y) = (er y).val)
    (he' : ∀ y, realWeylParameter l c' pr (er y) = (er (-y)).val) :
    weylParameter l c pr ≠ weylParameter l c' pr := by
  intro h
  have hh : (er 1).val = (er (-1)).val := by
    rw [← he, ← he' 1, realWeylParameter_eq_of_weylParameter_eq h]
  have hx := congrFun (er.injective (Subtype.ext hh)) 0
  norm_num at hx

/-- If the two component characters are different, two distinct Weyl parameter
actions carry the inducing character to distinct characters even after restriction
to the norm-one subgroup. -/
theorem exists_distinct_weylCharacter {w w' : W} {c c' : M ⟶ M} (pr : P ⟶ M)
    (hw : IsWeylConjugation p l p l w c) (hw' : IsWeylConjugation p l p l w' c')
    (hne : weylParameter l c pr ≠ weylParameter l c' pr) {χ : D →* ℂˣ}
    (hs : ∀ a ∈ canonicalSubgroup F M, χ a = 1)
    (hχ : diagonalComponent F χ 0 ≠ diagonalComponent F χ 1) :
    ∃ m : normOneSubgroup F M, weylCharacter c χ m ≠ weylCharacter c' χ m := by
  by_contra! hh
  have hM := ((family F 2).isCompatible J).levi.isConnectedReductive
  have hcomp {u : W} {d : M ⟶ M} (hu : IsWeylConjugation p l p l u d)
      (m : D) : χ (map F M M d m) = weylCharacter d χ (canonicalNormOneProjection hM m) := by
    obtain ⟨a,ha⟩ := exists_canonicalSubgroup_mul_projection hM m
    have := hu.isIso
    have hd : map F M M d a ∈ canonicalSubgroup F M := map_mem_canonicalSubgroup (asIso d) a.property
    conv_lhs => rw [ha, map_mul, map_mul, hs _ hd, one_mul]
    rfl
  have he (x : Pair) : χ (map F M M c (ι x)) = χ (map F M M c' (ι x)) :=
    (hcomp hw _).trans ((hh _).trans (hcomp hw' _).symm)
  have hswa (x : Pair) : χ (ι x) = χ (ι ![x 1, x 0]) := by
    rcases diagonalLevi_weyl_cases F hw with h | h <;>
      rcases diagonalLevi_weyl_cases F hw' with h' | h'
    · exact (hne (weylParameter_eq_of_diagonalLevi F pr (fun z => (h z).trans (h' z).symm))).elim
    · simpa only [h, h'] using he x
    · simpa only [h, h'] using (he x).symm
    · exact (hne (weylParameter_eq_of_diagonalLevi F pr (fun z => (h z).trans (h' z).symm))).elim
  apply hχ
  ext1 a
  simpa [diagonalComponent_mul] using hswa ![a,1]

/-- Equal coordinate characters give a common determinant twist on the Levi. -/
theorem diagonalComponent_det {χ : D →* ℂˣ} (he : diagonalComponent F χ 0 = diagonalComponent F χ 1)
    (m : D) : χ m = diagonalComponent F χ 0 (AdelicGL.determinant F 2
      (adelicHomeomorph F 2 (map F P G p (map F M P l m)))) := by
  obtain ⟨x,rfl⟩ := diagonalLevi_surjective F m
  rw [diagonalComponent_mul, ← he, ← map_mul]
  apply congrArg (diagonalComponent F χ 0)
  apply Units.ext
  change (x 0 : Adeles F) * (x 1 : Adeles F) =
    (adelicHomeomorph F 2 (map F P G p (map F M P l (ι x)))).val.det
  rw [diagonalLevi_matrix, Matrix.det_diagonal, Fin.prod_univ_two]

end Langlands.KazhdanPatterson.RankTwoMoments
