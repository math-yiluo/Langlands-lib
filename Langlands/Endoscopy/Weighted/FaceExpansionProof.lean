import Langlands.Endoscopy.Weighted.FaceExpansion
import Langlands.Endoscopy.Weighted.WeightVariationProof
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.Endoscopy.Weighted.HeightBlockRestriction
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Langlands.Endoscopy.Weighted.IwasawaChangeProof
import Langlands.Endoscopy.Weighted.HeightSplitting

/-! # Separation of signed heights by faces -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Faces

variable {R : Finset E} {a : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem faceDegree_empty (R : Finset E) (a : Submodule ℝ E) : faceDegree R a ∅ = 0 := by
  rw [faceDegree, leviRoots_empty, Nat.sub_self]

theorem onFace_empty (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a) :
    onFace R a H ∅ = twistedWeight R a H := by
  simp [onFace, leviRoots_empty]

theorem onFace_union (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a) (B T : Finset E) :
    onFace (leviRoots R B) a (fun S => H (B ∪ S)) T = onFace R a H (B ∪ T) := by
  simp only [onFace, HeightBlock.leviRoots_union, Finset.union_assoc]

/-- Fewer roots have a larger common kernel, hence a smaller relative space. -/
theorem finrank_relativeSpace_mono {R' : Finset E} (h : R' ⊆ R) (a : Submodule ℝ E) :
    finrank ℝ (relativeSpace R' a) ≤ finrank ℝ (relativeSpace R a) := by
  apply Submodule.finrank_mono
  unfold relativeSpace
  refine inf_le_inf_left _ (Submodule.orthogonal_le ?_)
  unfold centralSpace
  exact le_iInf₂ fun α hα => iInf₂_le α (h hα)

/-- Passing from a ray `B` to a face of its Levi root system raises the degree by one. -/
theorem faceDegree_union {B : Finset E} (hB : B ∈ rayFaces R a) (T : Finset E) :
    faceDegree (leviRoots R B) a T + 1 = faceDegree R a (B ∪ T) := by
  have hrank := (Finset.mem_filter.mp hB).2
  have hle : finrank ℝ (relativeSpace (leviRoots (leviRoots R B) T) a) ≤
      finrank ℝ (relativeSpace (leviRoots R B) a) :=
    finrank_relativeSpace_mono (Finset.filter_subset _ _) a
  unfold faceDegree
  rw [HeightBlock.leviRoots_union]
  omega

/-- Signed heights restrict to signed heights of the Levi root system of a face. -/
theorem SignedHeight.face (hR : IsRootSet R) {B : Finset E} (hB : B ∈ faces R a)
    {H : Finset E → a} (hH : SignedHeight R a H) :
    SignedHeight (leviRoots R B) a (fun S => H (B ∪ S)) := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hH
  exact ⟨fun S => U (B ∪ S), fun S => V (B ∪ S), isPositiveOrthogonalSet_face hR hB hU,
    isPositiveOrthogonalSet_face hR hB hV, rfl⟩

/-- Projected values restrict to the Levi root system of a face. -/
theorem ProjectsOnFaces.face (hR : IsRootSet R) {B : Finset E} (hB : B ∈ faces R a)
    {K : Finset E → a} {k : Finset E → E} (hk : ProjectsOnFaces R a K k) :
    ProjectsOnFaces (leviRoots R B) a (fun S => K (B ∪ S)) (fun T => k (B ∪ T)) := by
  intro T hT P hP hTP
  have h := hk _ (HeightBlock.union_mem_faces hR hB hT) _ (union_mem_parabolics hR hB hP)
    (Finset.union_subset_union (Finset.Subset.refl B) hTP)
  simp only [HeightBlock.faceSpace_union] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The unit vector of a ray lies in the face space of that ray. -/
theorem unitRay_mem_faceSpace (hR : IsRootSet R) {N : Finset E → E} (hN : UnitRays R a N)
    {B : Finset E} (hB : B ∈ rayFaces R a) : N B ∈ faceSpace R a B := by
  obtain ⟨hNa, -, hpos⟩ := hN B hB
  have h : N B ∈ faceSpace R a (posSet R (N B)) :=
    (mem_faceSpace_posSet hR a).mpr ⟨(Submodule.mem_inf.mp hNa).1, fun _ _ h => h⟩
  rwa [hpos] at h

/-- The pairing of a ray vector with the projected change is the same at the ray and at
every face `B ∪ T` above it. -/
theorem inner_unitRay_eq (hR : IsRootSet R) {N : Finset E → E} (hN : UnitRays R a N)
    {K : Finset E → a} {k : Finset E → E} (hk : ProjectsOnFaces R a K k)
    {B : Finset E} (hB : B ∈ rayFaces R a) {T : Finset E} (hT : T ∈ faces (leviRoots R B) a) :
    ⟪N B, k B⟫ = ⟪N B, k (B ∪ T)⟫ := by
  have hBf : B ∈ faces R a := (Finset.mem_filter.mp hB).1
  obtain ⟨P, hP, hTP⟩ := exists_parabolics_superset_of_face (isRootSet_leviRoots hR hBf) hT
  have hP' := union_mem_parabolics hR hBf hP
  have hNB := unitRay_mem_faceSpace hR hN hB
  have hNQ : N B ∈ faceSpace R a (B ∪ T) := faceSpace_mono Finset.subset_union_left hNB
  rw [hk B hBf _ hP' Finset.subset_union_left,
    hk _ (HeightBlock.union_mem_faces hR hBf hT) _ hP'
      (Finset.union_subset_union (Finset.Subset.refl B) hTP),
    ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hNB, Submodule.starProjection_eq_self_iff.mpr hNQ]

end Faces

/-- **The projected values.** For a signed height `K = U - V`, the vertices of `-U` and
of `-V` at the chambers above a face differ by vectors orthogonal to the face space. -/
theorem faceValues : FaceValuesStatement.{u} := by
  intro E _ _ _ R a hR ha K hK
  refine ⟨fun Q => if h : ∃ P ∈ parabolics R a, Q ⊆ P then
    (faceSpace R a Q).starProjection (K h.choose : E) else 0, ?_⟩
  intro Q hQ P hP hQP
  have h : ∃ P ∈ parabolics R a, Q ⊆ P := ⟨P, hP, hQP⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  obtain ⟨U, V, hU, hV, rfl⟩ := hK
  have h1 := (Submodule.mem_inf.mp (WeightProjection.sub_mem_faceOrthogonal hR ha hU hq
    h.choose_spec.1 hP h.choose_spec.2 hQP)).2
  have h2 := (Submodule.mem_inf.mp (WeightProjection.sub_mem_faceOrthogonal hR ha hV hq
    h.choose_spec.1 hP h.choose_spec.2 hQP)).2
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  have he : ((U - V) h.choose : E) - ((U - V) P : E) =
      -(((-U) h.choose : E) - ((-U) P : E)) + (((-V) h.choose : E) - ((-V) P : E)) := by
    simp only [Pi.sub_apply, Pi.neg_apply, Submodule.coe_sub, Submodule.coe_neg]
    abel
  rw [he]
  exact Submodule.add_mem _ (Submodule.neg_mem _ h1) h2

section Separation

variable {R : Finset E} {a : Submodule ℝ E}

/-- The coefficients obtained by integrating the first variation once. A ray `B` and a
face `T` of the Levi root system of `B` contribute to the face `B ∪ T`; the functions
`cB B` are coefficients for that Levi root system. -/
def rayCoeff (R : Finset E) (a : Submodule ℝ E) (N : Finset E → E)
    (cB : Finset E → Finset E → E → ℂ) (Q : Finset E) (x : E) : ℂ :=
  (if Q = ∅ then 1 else 0) + ((faceDegree R a Q : ℂ))⁻¹ *
    ∑ B ∈ rayFaces R a, ∑ T ∈ (faces (leviRoots R B) a).filter (fun T => B ∪ T = Q),
      -((⟪N B, x⟫ : ℂ) * cB B T x)

theorem faceDegree_mul_rayCoeff {N : Finset E → E} {cB : Finset E → Finset E → E → ℂ}
    (Q : Finset E) (x : E) :
    (faceDegree R a Q : ℂ) * rayCoeff R a N cB Q x =
      ∑ B ∈ rayFaces R a, ∑ T ∈ (faces (leviRoots R B) a).filter (fun T => B ∪ T = Q),
        -((⟪N B, x⟫ : ℂ) * cB B T x) := by
  by_cases hd : faceDegree R a Q = 0
  · rw [hd, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun T hT => ?_
    have h1 := faceDegree_union hB T
    rw [(Finset.mem_filter.mp hT).2, hd] at h1
    exact absurd h1 (Nat.succ_ne_zero _)
  · have hQ : Q ≠ ∅ := by
      rintro rfl
      exact hd (faceDegree_empty R a)
    have hd' : (faceDegree R a Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    simp only [rayCoeff, hQ, ↓reduceIte, zero_add]
    rw [mul_inv_cancel_left₀ hd']

omit [FiniteDimensional ℝ E] in
theorem continuous_rayCoeff {N : Finset E → E} {cB : Finset E → Finset E → E → ℂ}
    (hc : ∀ B ∈ rayFaces R a, ∀ T, Continuous (cB B T)) (Q : Finset E) :
    Continuous (rayCoeff R a N cB Q) := by
  unfold rayCoeff
  refine continuous_const.add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun B hB => continuous_finsetSum _ fun T _ => ?_
  exact ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
    (hc B hB T)).neg

omit [FiniteDimensional ℝ E] in
theorem rayCoeff_empty {N : Finset E → E} {cB : Finset E → Finset E → E → ℂ} :
    rayCoeff R a N cB ∅ = fun _ => 1 := by
  funext x
  simp [rayCoeff, faceDegree_empty]

/-- The first variation, expanded by the coefficients of the rays, is the derivative of
the expansion by `rayCoeff`. -/
theorem neg_sum_rays_eq (hR : IsRootSet R) {N : Finset E → E} (hN : UnitRays R a N)
    {cB : Finset E → Finset E → E → ℂ}
    (hcB : ∀ B ∈ rayFaces R a, SeparateHeights (leviRoots R B) a (cB B))
    {H K : Finset E → a} (hH : SignedHeight R a H) (hK : SignedHeight R a K)
    {k : Finset E → E} (hk : ProjectsOnFaces R a K k) (s : ℝ) :
    -(∑ B ∈ rayFaces R a, (⟪N B, k B⟫ : ℂ) * onFace R a (H + s • K) B) =
      ∑ Q ∈ faces R a, ((faceDegree R a Q : ℂ) * (s : ℂ) ^ (faceDegree R a Q - 1)) *
        rayCoeff R a N cB Q (k Q) * onFace R a H Q := by
  have hexp : ∀ B ∈ rayFaces R a, onFace R a (H + s • K) B =
      ∑ T ∈ faces (leviRoots R B) a, (s : ℂ) ^ faceDegree (leviRoots R B) a T *
        cB B T (k (B ∪ T)) * onFace R a H (B ∪ T) := by
    intro B hB
    have hBf : B ∈ faces R a := (Finset.mem_filter.mp hB).1
    have h := (hcB B hB).2.2 (fun S => H (B ∪ S)) (fun S => K (B ∪ S))
      (hH.face hR hBf) (hK.face hR hBf) (fun T => k (B ∪ T)) (hk.face hR hBf) s
    rw [show onFace R a (H + s • K) B = twistedWeight (leviRoots R B) a
      ((fun S => H (B ∪ S)) + s • fun S => K (B ∪ S)) from rfl, h]
    exact Finset.sum_congr rfl fun T _ => by rw [onFace_union]
  calc -(∑ B ∈ rayFaces R a, (⟪N B, k B⟫ : ℂ) * onFace R a (H + s • K) B)
      = ∑ B ∈ rayFaces R a, ∑ T ∈ faces (leviRoots R B) a,
          -((⟪N B, k (B ∪ T)⟫ : ℂ) * cB B T (k (B ∪ T))) *
            ((s : ℂ) ^ (faceDegree R a (B ∪ T) - 1) * onFace R a H (B ∪ T)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [hexp B hB, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [← inner_unitRay_eq hR hN hk hB hT, ← faceDegree_union hB T, Nat.add_sub_cancel]
        ring
    _ = ∑ Q ∈ faces R a, ∑ B ∈ rayFaces R a,
          ∑ T ∈ (faces (leviRoots R B) a).filter (fun T => B ∪ T = Q),
            -((⟪N B, k (B ∪ T)⟫ : ℂ) * cB B T (k (B ∪ T))) *
              ((s : ℂ) ^ (faceDegree R a (B ∪ T) - 1) * onFace R a H (B ∪ T)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B hB => ?_
        exact (Finset.sum_fiberwise_of_maps_to
          (fun T hT => HeightBlock.union_mem_faces hR (Finset.mem_filter.mp hB).1 hT) _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun Q _ => ?_
        have hQ : ∀ B ∈ rayFaces R a,
            ∑ T ∈ (faces (leviRoots R B) a).filter (fun T => B ∪ T = Q),
              -((⟪N B, k (B ∪ T)⟫ : ℂ) * cB B T (k (B ∪ T))) *
                ((s : ℂ) ^ (faceDegree R a (B ∪ T) - 1) * onFace R a H (B ∪ T)) =
            (∑ T ∈ (faces (leviRoots R B) a).filter (fun T => B ∪ T = Q),
              -((⟪N B, k Q⟫ : ℂ) * cB B T (k Q))) *
              ((s : ℂ) ^ (faceDegree R a Q - 1) * onFace R a H Q) := by
          intro B _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [(Finset.mem_filter.mp hT).2]
        rw [Finset.sum_congr rfl hQ, ← Finset.sum_mul, ← faceDegree_mul_rayCoeff]
        ring

/-- **The induction step.** The first variation and separating coefficients for the Levi
root systems of the rays give separating coefficients for `R`. -/
theorem separateHeights_rayCoeff (hW : FirstVariationStatement.{u}) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {N : Finset E → E} (hN : UnitRays R a N)
    {cB : Finset E → Finset E → E → ℂ}
    (hcB : ∀ B ∈ rayFaces R a, SeparateHeights (leviRoots R B) a (cB B)) :
    SeparateHeights R a (rayCoeff R a N cB) := by
  refine ⟨continuous_rayCoeff (fun B hB => (hcB B hB).1), rayCoeff_empty, ?_⟩
  intro H K hH hK k hk t
  let F : ℝ → ℂ := fun s => ∑ Q ∈ faces R a,
    (s : ℂ) ^ faceDegree R a Q * rayCoeff R a N cB Q (k Q) * onFace R a H Q
  let G : ℝ → ℂ := fun s => twistedWeight R a (H + s • K)
  let D : ℝ → ℂ := fun s => ∑ Q ∈ faces R a,
    ((faceDegree R a Q : ℂ) * (s : ℂ) ^ (faceDegree R a Q - 1)) *
      rayCoeff R a N cB Q (k Q) * onFace R a H Q
  have hF : ∀ s, HasDerivAt F (D s) s := by
    intro s
    apply HasDerivAt.fun_sum
    intro Q _
    exact (((hasDerivAt_pow (faceDegree R a Q) (s : ℂ)).comp_ofReal).mul_const _).mul_const _
  have hG : ∀ s, HasDerivAt G (D s) s := by
    intro s
    have h := hW E R a hR ha H K hH hK N hN k
      (fun Q hQ P hP hQP => hk Q (Finset.mem_filter.mp hQ).1 P hP hQP) s
    rwa [neg_sum_rays_eq hR hN hcB hH hK hk s] at h
  have hD : ∀ s, HasDerivAt (F - G) 0 s := fun s => by
    simpa using (hF s).sub (hG s)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  have hF0 : F 0 = twistedWeight R a H := by
    simp only [F]
    rw [Finset.sum_eq_single_of_mem ∅ (Langlands.Endoscopy.Weighted.empty_mem_faces R a)]
    · simp [faceDegree_empty, rayCoeff_empty, onFace_empty]
    · intro Q _ hQ
      by_cases hd : faceDegree R a Q = 0
      · simp [rayCoeff, hd, hQ]
      · simp [zero_pow hd]
  have hG0 : G 0 = twistedWeight R a H := by simp [G]
  simp only [Pi.sub_apply, hF0, hG0, sub_self] at hconst
  exact (sub_eq_zero.mp hconst).symm

end Separation

/-- Separating coefficients exist at every relative rank, assuming the first variation
formula: strong induction on the relative rank, with `separateHeights_rayCoeff`. -/
theorem exists_separateHeights (hW : WeightVariationStatement.{u}) (n : ℕ) :
    ∀ (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
      finrank ℝ (relativeSpace R a) = n → ∃ c, SeparateHeights R a c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R a hR ha hn
  obtain ⟨⟨N, hN⟩, -⟩ := hW.1 E R a hR ha
  have hex : ∀ B, ∃ c : Finset E → E → ℂ,
      B ∈ rayFaces R a → SeparateHeights (leviRoots R B) a c := by
    intro B
    by_cases hB : B ∈ rayFaces R a
    · obtain ⟨hBf, hrank⟩ := Finset.mem_filter.mp hB
      obtain ⟨c, hc⟩ := ih _ (by omega) (leviRoots R B) a (isRootSet_leviRoots hR hBf)
        (isLeviSpace_leviRoots_of_mem_faces hR ha hBf) rfl
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hB⟩
  choose cB hcB using hex
  exact ⟨_, separateHeights_rayCoeff hW.2 hR ha hN hcB⟩

/-- The face expansion follows from the first variation formula. -/
theorem faceExpansion_of_weightVariation (hW : WeightVariationStatement.{u}) :
    FaceExpansionStatement.{u} :=
  ⟨faceValues, fun _ _ _ _ R a hR ha => exists_separateHeights hW _ R a hR ha rfl⟩

/-- **The face expansion** (Mœglin–Waldspurger, II.1.5; Arthur, §6): projected values
exist, and continuous coefficients separate every signed height by faces. -/
theorem faceExpansion : FaceExpansionStatement.{u} :=
  faceExpansion_of_weightVariation weightVariation

end Langlands.Endoscopy.Weighted.ChamberWeight
