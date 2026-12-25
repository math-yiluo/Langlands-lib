import Langlands.Endoscopy.Weighted.IwasawaChange
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.Endoscopy.Weighted.FaceDescentProof

/-! # Proof of the outer Iwasawa variable in centralizer descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Classical

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u r v w

attribute [local instance] twistedHeightTopology

namespace TwistedHeightData

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)

/-- Left multiplication by an element of the radical of a chamber preserves the height of
that chamber. -/
theorem height_radical_left {P : Finset E} (hP : P ∈ parabolics R a) {u : rationalPoints G}
    (hu : u ∈ D.N P) (g : rationalPoints G) : D.height (u * g) P = D.height g P := by
  obtain ⟨m, u', hu', k, hk, rfl⟩ := D.factor P hP g
  rw [show u * (u' * D.embedM m * k) = (u * u') * D.embedM m * k by group,
    D.height_eq hP ((D.N P).mul_mem hu hu') m hk, D.height_eq hP hu' m hk]

/-- Left multiplication by a Levi element adds its Levi height. -/
theorem height_embed_left {P : Finset E} (hP : P ∈ parabolics R a) (m : rationalPoints M)
    (g : rationalPoints G) : D.height (D.embedM m * g) P = D.leviHeight m + D.height g P := by
  simpa using D.height_mul hP m g U.K.one_mem

/-- The chamber heights of an element of the compact level vanish. -/
theorem height_level {P : Finset E} (hP : P ∈ parabolics R a) {k : rationalPoints G}
    (hk : k ∈ U.K) : D.height k P = 0 := by
  have h := D.height_eq hP (D.N P).one_mem 1 hk
  rw [map_one, mul_one, one_mul] at h
  rw [h]
  simpa using D.leviHeight_mul 1 1

end TwistedHeightData

namespace ChamberWeight

section Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every face lies in a chamber. -/
theorem exists_parabolics_superset_of_face {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {Q : Finset E} (hQ : Q ∈ faces R a) : ∃ P ∈ parabolics R a, Q ⊆ P := by
  obtain ⟨p, hp⟩ := exists_isRegular (leviRoots R Q) a
  exact ⟨_, union_mem_parabolics hR hQ (mem_parabolics_iff.mpr ⟨p, hp, rfl⟩),
    Finset.subset_union_left⟩

/-- The difference of two heights whose negatives are positive orthogonal sets has common
projections onto the face spaces. -/
theorem exists_projectsOnFaces_sub {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {H K : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H))
    (hK : IsPositiveOrthogonalSet R a (-K)) : ∃ p, ProjectsOnFaces R a (H - K) p := by
  classical
  refine ⟨fun Q => if h : ∃ P ∈ parabolics R a, Q ⊆ P then
      (faceSpace R a Q).starProjection (((H - K) h.choose : a) : E) else 0, ?_⟩
  intro Q hQ P hP hQP
  have h : ∃ P ∈ parabolics R a, Q ⊆ P := ⟨P, hP, hQP⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hP₀, hQP₀⟩ := h.choose_spec
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  have e1 := (Submodule.mem_inf.mp
    (WeightProjection.sub_mem_faceOrthogonal hR ha hH hq hP₀ hP hQP₀ hQP)).2
  have e2 := (Submodule.mem_inf.mp
    (WeightProjection.sub_mem_faceOrthogonal hR ha hK hq hP₀ hP hQP₀ hQP)).2
  have hmem : (((H - K) h.choose : a) : E) - (((H - K) P : a) : E) ∈
      (faceSpace R a (posSet R q))ᗮ := by
    convert Submodule.add_mem _ (Submodule.neg_mem _ e1) e2 using 1
    simp only [Pi.sub_apply, Pi.neg_apply, Submodule.coe_sub, Submodule.coe_neg]
    abel
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr hmem

end Euclidean

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine L.X.left] {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' : Finset E} {b : Submodule ℝ E}

/-- Coarse Iwasawa data compute the projection of a fine chamber height onto the face space. -/
theorem CoarseIwasawa.height_eq {A : TwistedHeightData B U M R' b} {Q : Finset E}
    {T : TwistedHeightData B U L R' (faceSpace R' b Q)} (hT : CoarseIwasawa A Q T)
    {P : Finset E} (hP : P ∈ parabolics R' b) (hQP : Q ⊆ P) (g : rationalPoints G) :
    (T.height g Q : E) = (faceSpace R' b Q).starProjection (A.height g P : E) := by
  obtain ⟨m, u, hu, k, hk, rfl⟩ := A.factor P hP g
  rw [A.height_eq hP hu m hk]
  obtain ⟨z, hz, l₁, rfl, hl₁⟩ := hT.radical P hP hQP u hu
  obtain ⟨l₂, he, hl₂⟩ := hT.levi m
  rw [he, mul_assoc z, ← map_mul, T.height_eq hT.chamber hz (l₁ * l₂) hk, T.leviHeight_mul,
    Submodule.coe_add, hl₁, hl₂, Submodule.coe_zero, zero_add]

/-- `IwasawaChangeStatement`, given the expansion `DescendModificationStatement`. -/
theorem iwasawaChange_of_descendModification (hD : DescendModificationStatement.{u}) :
    IwasawaChangeStatement.{u, r, v, w} := by
  intro F _ _ _ _ G M D MD _ _ _ _ X Y B U BD UD E _ _ _ R' R b a C hR' hb hR ha hba A f hf Ω _
    β α c hc t x y hK hH' hH
  dsimp only
  refine ⟨exists_projectsOnFaces_sub hR' hb hK hH', fun p hp => ⟨?_, ?_⟩⟩
  · exact hD E R' R b a hR' hb hR ha hba A f hf _ _ _ hK hH' hH (C.heightsUnder x) p hp Ω β α c
      hc t
  · intro Q hQ J _ L _ T hT m n k hx hk hmn hrad
    obtain ⟨z, hz, l, hzl⟩ := hmn
    refine ⟨?_, ?_⟩
    · obtain ⟨P, hP, hQP⟩ := exists_parabolics_superset_of_face hR' hQ
      have hjx : C.j x = z * T.embedM l * C.j k := by rw [hx, map_mul, hzl]
      rw [hp Q hQ P hP hQP, Pi.sub_apply, Submodule.coe_sub, map_sub,
        ← hT.height_eq hP hQP, ← hT.height_eq hP hQP, hjx, mul_assoc (z * T.embedM l),
        mul_assoc z, mul_assoc z, T.height_radical_left hT.chamber hz,
        T.height_radical_left hT.chamber hz, T.height_embed_left hT.chamber,
        T.height_embed_left hT.chamber, T.height_level hT.chamber (C.level k hk)]
      simp
    · have hxm : ∀ S, C.centralizer.height x (A.selected Q J ∪ S) =
          C.centralizer.height m (A.selected Q J ∪ S) := by
        intro S
        by_cases hS : A.selected Q J ∪ S ∈ parabolics R a
        · rw [show x = (m * n * m⁻¹) * (m * k) by rw [hx]; group,
            C.centralizer.height_radical_left hS (hrad _ hS Finset.subset_union_left),
            C.centralizer.height_right m hk]
        · simp [TwistedHeightData.height, hS]
      simp only [retainedWeight, hxm]

/-- MW II.1.5: separation of the outer Iwasawa variable in centralizer descent. -/
theorem iwasawaChange : IwasawaChangeStatement.{u, r, v, w} :=
  iwasawaChange_of_descendModification faceDescent.2

end ChamberWeight

end Langlands.Endoscopy.Weighted
