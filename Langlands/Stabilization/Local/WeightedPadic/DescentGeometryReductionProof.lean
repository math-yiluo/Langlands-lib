import Langlands.Stabilization.Local.WeightedPadic.DescentGeometryReduction
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.GroupScheme.Rational.ParabolicLeviTorusConjugation
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Endoscopy.Weighted.RaoTerminalProof
import Langlands.Global.GMFamilyFieldDescentRoots
import Langlands.LinearAlgebra.GMFamilySliceVertices
import Langlands.LinearAlgebra.GMFamilyFaceRefinement
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement

/-! # Constructing descent geometry from chart data in one apartment -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj RealInnerProductSpace Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w r

namespace DescentGeometryReduction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P : SourceLevi X N} {R : Finset B} {a b : Submodule ℝ B}
  {C : RationalChambers L e R b} {A : RationalChambers P d R a}

/-! ## Choice of faces -/

private theorem genericFaces (hR : IsRootSet R) (hb : IsLeviSpace R b)
    (ha : IsLeviSpace R a) (le : b ≤ a) :
    ∃ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset R b (centralSpace R) a ξ ∧
      ∀ Z : ↥(leviSpaces R a), ∃ S ∈ faces R a, faceSpace R a S = Z.val ∧
        (dDescent b (centralSpace R) a Z.val ≠ 0 →
          S = descentSection R b (centralSpace R) ξ Z.val) := by
  obtain ⟨ξ, hξ, hg⟩ := FieldDescentRoots.exists_generic_offset ha le
  have hc : coarseCenter R b = centralSpace R := inf_eq_right.mpr (centralSpace_le_of_levi hb)
  rw [hc] at hg
  let D : DescentPosition R b a ξ := ⟨hR, hb, ha, le, hξ, hg⟩
  refine ⟨ξ, hξ, hg, fun Z => ?_⟩
  by_cases hd : dDescent b (centralSpace R) a Z.val ≠ 0
  · let T : transverseLevis R b a := ⟨Z.val, Finset.mem_filter.mpr ⟨Z.property, hd⟩⟩
    have hp := transversePoint_regular D T
    have hm := transverseLevi_le_fine D T hp.1
    exact ⟨posSet R (transversePoint D T), mem_faces_iff.mpr ⟨_, hm, rfl⟩,
      (faceSpace_posSet_eq hR ha hm).trans
        (leviSpaceOf_eq_of_isRegular (transverseLevi_isLevi D T) hp),
      fun _ => (transversePoint_section D T).symm⟩
  · obtain ⟨S, hS, hZ⟩ := Finset.mem_image.mp Z.property
    exact ⟨S, hS, hZ, fun h => (hd h).elim⟩

private theorem sameLeviRoots (hR : IsRootSet R) {T U : Finset B}
    (hT : T ∈ parabolics R b) (hU : U ∈ parabolics R b) :
    leviRoots R T = leviRoots R U := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hT
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hU
  rw [leviRoots_posSet_eq_filter hR, leviRoots_posSet_eq_filter hR]
  apply Finset.filter_congr
  intro β hβ
  by_cases h : restrictedRoot b β = 0
  · exact iff_of_true (inner_eq_zero_of_restrictedRoot_eq_zero h hx.1)
      (inner_eq_zero_of_restrictedRoot_eq_zero h hy.1)
  · exact iff_of_false (hx.2 β hβ h) (hy.2 β hβ h)

private theorem coarseFace (le : b ≤ a) {T : Finset B} (hT : T ∈ parabolics R b) :
    T ∈ faces R a := by
  obtain ⟨x, hx, he⟩ := mem_parabolics_iff.mp hT
  exact mem_faces_iff.mpr ⟨x, le hx.1, he⟩

/-! ## Products of radicals -/

private theorem compositePoint (h : SameComposite P L Q) (n : rationalPoints N.G) :
    P.L.chart.i n = L.L.chart.i (Q.L.chart.i n) := by
  rw [P.L.points, L.L.points, Q.L.points, h.1]
  simp [rationalPoints.map_apply]

private theorem chamberPoint (C : RationalChambers L e R b) (T : ↥(parabolics R b)) :
    (C.chart T).L.chart.i = L.L.chart.i := by
  apply ContinuousMonoidHom.ext
  intro m
  change (C.A.parabolic T).chart.i m = L.L.chart.i m
  rw [(C.A.parabolic T).points, L.L.points, C.inclusions]

private theorem productOfSup
    (h : P.L.chart.U = L.L.chart.U ⊔ Q.L.chart.U.map L.L.chart.i.toMonoidHom) :
    RadicalProduct P L Q := by
  let H : Subgroup (rationalPoints X.G) :=
    { carrier := {x | ∃ u ∈ L.L.chart.U, ∃ v ∈ Q.L.chart.U, x = u * L.L.chart.i v}
      one_mem' := ⟨1, L.L.chart.U.one_mem, 1, Q.L.chart.U.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        exact ⟨_, L.L.chart.U.mul_mem ha (L.L.chart.levi_conj_mem b ⟨c, hc⟩),
          b * d, Q.L.chart.U.mul_mem hb hd, by rw [map_mul]; group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨_, L.L.chart.levi_conj_mem b⁻¹ ⟨a⁻¹, L.L.chart.U.inv_mem ha⟩,
          b⁻¹, Q.L.chart.U.inv_mem hb, by rw [map_inv]; group⟩ }
  have le : L.L.chart.U ⊔ Q.L.chart.U.map L.L.chart.i.toMonoidHom ≤ H := by
    refine sup_le (fun x hx => ⟨x, hx, 1, Q.L.chart.U.one_mem, by simp⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨1, L.L.chart.U.one_mem, v, hv, (one_mul _).symm⟩
  intro x
  rw [h]
  refine ⟨fun hx => le hx, ?_⟩
  rintro ⟨u, hu, v, hv, rfl⟩
  exact Subgroup.mul_mem_sup hu ⟨v, hv, rfl⟩

omit [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] in
private theorem productOfRoots {V : B → Subgroup (rationalPoints X.G)} {S T : Finset B}
    (hP : P.L.chart.U = rootRadical V (S ∪ T)) (hL : L.L.chart.U = rootRadical V S)
    (hQ : Q.L.chart.U.map L.L.chart.i.toMonoidHom = rootRadical V T) :
    RadicalProduct P L Q := by
  apply productOfSup
  rw [hP, hL, hQ]
  exact Finset.iSup_union

private theorem coarseProducts (W : RationalRefinement C Q d) :
    RadicalProduct (W.A.chart W.A.A.base) (C.chart C.A.base) Q ∧
    ∀ T : ↥(parabolics R b), ∃ U : ↥(parabolics R W.a), T.val ⊆ U.val ∧
      RadicalProduct (W.A.chart U) (C.chart T) Q := by
  let J := W.A.A.base.val ∩ leviRoots R C.A.base.val
  have hQ (T : ↥(parabolics R b)) :
      Q.L.chart.U.map (C.chart T).L.chart.i.toMonoidHom = rootRadical W.V J := by
    rw [chamberPoint]
    exact W.inducing
  constructor
  · obtain ⟨p, _, hp⟩ := mem_parabolics_iff.mp W.A.A.base.property
    have he : C.A.base.val ∪ J = W.A.A.base.val :=
      union_inter_leviRoots_of_subset ⟨p, hp⟩ W.extendsBase
    exact productOfRoots ((W.fine _).trans (congrArg _ he.symm)) (W.coarse _) (hQ _)
  · intro T
    have hJ : J ∈ parabolics (leviRoots R T.val) W.a := by
      rw [sameLeviRoots C.A.roots T.property C.A.base.property]
      exact inter_leviRoots_mem_parabolics W.A.A.base.property
    let U : ↥(parabolics R W.a) := ⟨T.val ∪ J,
      union_mem_parabolics C.A.roots (coarseFace W.le T.property) hJ⟩
    exact ⟨U, Finset.subset_union_left, productOfRoots (W.fine U) (W.coarse T) (hQ T)⟩

/-! ## Restriction of the height system to an intermediate Levi -/

variable {S : Finset B} {V : B → Subgroup (rationalPoints X.G)}

omit [FiniteDimensional ℝ B] in
private theorem central_le : centralSpace R ≤ centralSpace (leviRoots R S) := by
  intro x hx
  simp only [centralSpace, Submodule.mem_iInf] at hx ⊢
  exact fun β hβ => hx β (Finset.mem_filter.mp hβ).1

omit [FiniteDimensional ℝ B] in
private theorem faceCenter (hR : IsRootSet R) (ha : IsLeviSpace R a) (hS : S ∈ faces R a) :
    faceSpace R a S = centralSpace (leviRoots R S) :=
  inf_eq_right.mpr (centralSpace_le_of_levi (isLeviSpace_leviRoots_of_mem_faces hR ha hS))

private def projectFace (R : Finset B) (a : Submodule ℝ B) (S : Finset B) :
    relativeSpace R a →ₗ[ℝ] relativeSpace (leviRoots R S) a :=
  (relativeSpace (leviRoots R S) a).orthogonalProjectionOnto.toLinearMap.comp
    (relativeSpace R a).subtype

private theorem projectFace_onto : Function.Surjective (projectFace R a S) := by
  intro x
  refine ⟨⟨x.val, x.property.1, Submodule.orthogonal_le central_le x.property.2⟩, ?_⟩
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

private theorem projectFace_error (hR : IsRootSet R) (ha : IsLeviSpace R a) (hS : S ∈ faces R a)
    (p : relativeSpace R a) : p.val - (projectFace R a S p).val ∈ centralSpace (leviRoots R S) := by
  let Z := centralSpace (leviRoots R S)
  have hZ : Z ≤ a := centralSpace_le_of_levi (isLeviSpace_leviRoots_of_mem_faces hR ha hS)
  obtain ⟨y, hy, z, hz, he⟩ := Z.exists_add_mem_mem_orthogonal p.val
  have hza : z ∈ a := by simpa [he] using a.sub_mem p.property.1 (hZ hy)
  let W := relativeSpace (leviRoots R S) a
  have hy' : y ∈ Wᗮ := Submodule.orthogonal_le (show W ≤ Zᗮ from inf_le_right)
    (Submodule.le_orthogonal_orthogonal _ hy)
  have hz' : z ∈ W := ⟨hza, hz⟩
  change p.val - W.starProjection p.val ∈ Z
  have hy0 : W.starProjection y = 0 := by
    change (W.orthogonalProjectionOnto y).val = 0
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hy']
    rfl
  rwa [he, map_add, hy0, zero_add, Submodule.starProjection_eq_self_iff.mpr hz', add_sub_cancel_right]

private theorem adjacentFace (hR : IsRootSet R) (hS : S ∈ faces R a) {T U : Finset B}
    (hT : T ∈ parabolics (leviRoots R S) a) (hU : U ∈ parabolics (leviRoots R S) a)
    {v : a} (hadj : IsAdjacentAlong (leviRoots R S) a T U v) :
    IsAdjacentAlong R a (S ∪ T) (S ∪ U) v := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hS
  exact isAdjacentAlong_face_union hR ⟨q, hq⟩ hT hU hadj

private theorem wall_mem (hR : IsRootSet R) (ha : IsLeviSpace R a) (hS : S ∈ faces R a)
    {T : Finset B} (hT : T ∈ parabolics (leviRoots R S) a) {v : a} (hv : v ∈ simpleRoots a T) :
    v.val ∈ relativeSpace (leviRoots R S) a := by
  obtain ⟨β, hβ, he⟩ := exists_root_of_mem_simpleRoots (⟨v, hv⟩ : ↥(simpleRoots a T))
  have hr : β ∈ leviRoots R S := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hβ
  change restrictedRoot a β = v at he
  rw [← he]
  exact ⟨Subtype.coe_prop _, restrictedRoot_mem_orthogonal_centralSpace
    (centralSpace_le_of_levi (isLeviSpace_leviRoots_of_mem_faces hR ha hS)) hr⟩

private def extend (hR : IsRootSet R) (hS : S ∈ faces R a)
    (T : ↥(parabolics (leviRoots R S) a)) : ↥(parabolics R a) :=
  ⟨S ∪ T.val, union_mem_parabolics hR hS T.property⟩

private theorem innerPoint (J : RationalFaceCharts A V S) (T : ↥(parabolics (leviRoots R S) a)) :
    (J.chart T).L.chart.i = (J.chart J.base).L.chart.i := by
  apply ContinuousMonoidHom.ext
  intro m
  rw [(J.chart T).L.points, (J.chart J.base).L.points, J.inclusions T]

private theorem innerProduct (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val)
    (T : ↥(parabolics (leviRoots R S) a)) :
    RadicalProduct (A.chart (extend A.A.roots hS T)) J.outer (J.chart T) :=
  productOfRoots (fine _) J.outerRadical (J.radical T)

private theorem innerHeight_eq (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val)
    (T : ↥(parabolics (leviRoots R S) a)) (m : rationalPoints N.G)
    (n : (J.chart T).L.chart.U) (k : (J.chart T).L.chart.K) :
    A.A.height (extend A.A.roots hS T)
      (J.outer.L.chart.i ((J.chart T).L.chart.i m * n.val * k.val)) =
        A.A.project (localHeight N.G m).toAdd := by
  let U := extend A.A.roots hS T
  have hn : J.outer.L.chart.i n.val ∈ (A.chart U).L.chart.U :=
    (innerProduct hS J fine T _).mpr ⟨1, J.outer.L.chart.U.one_mem, n.val, n.property,
      (one_mul _).symm⟩
  have hk : J.outer.L.chart.i k.val ∈ (A.A.parabolic U).chart.K := by
    rw [A.A.sameCompact U]
    exact J.compact ▸ (J.restrict T _).mp k.property
  have hm : (A.A.parabolic U).chart.i m = J.outer.L.chart.i ((J.chart T).L.chart.i m) := by
    change (A.chart U).L.chart.i m = _
    rw [chamberPoint, innerPoint J, compositePoint J.composite]
  rw [map_mul, map_mul, ← hm]
  exact A.A.height_eq U m ⟨_, hn⟩ ⟨_, hk⟩

private theorem innerPositive (hS : S ∈ faces R a) (g : rationalPoints X.G)
    (T U : ↥(parabolics (leviRoots R S) a)) (v : a)
    (hv : IsAdjacentAlong (leviRoots R S) a T.val U.val v) :
    ∃ r : ℝ, 0 ≤ r ∧ Submodule.inclusion (show relativeSpace (leviRoots R S) a ≤ a from inf_le_left)
      (projectFace R a S (A.A.height (extend A.A.roots hS U) g) -
        projectFace R a S (A.A.height (extend A.A.roots hS T) g)) = r • v := by
  obtain ⟨r, hr, he⟩ := A.A.positive g (extend A.A.roots hS T) (extend A.A.roots hS U) v
    (adjacentFace A.A.roots hS T.property U.property hv)
  refine ⟨r, hr, ?_⟩
  rw [← map_sub]
  apply Subtype.ext
  let W := relativeSpace (leviRoots R S) a
  change W.starProjection ((A.A.height (extend A.A.roots hS U) g -
    A.A.height (extend A.A.roots hS T) g).val) = (r • v : a).val
  have h := congrArg (fun x : a => x.val) he
  exact (congrArg W.starProjection h).trans (Submodule.starProjection_eq_self_iff.mpr
    (W.smul_mem r (wall_mem A.A.roots A.A.flat hS T.property hv.1)))

set_option maxHeartbeats 600000 in
private def innerArthur (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val) :
    ArthurHeights J.Y.α N.α (leviRoots R S) a where
  base := J.base
  parabolic T := (J.chart T).L
  sameLevi := innerPoint J
  sameSpace := J.origins
  sameCompact T := by
    apply Subgroup.ext
    intro y
    exact (J.restrict T y).trans (J.restrict J.base y).symm
  openCompact := by
    have he : ((J.chart J.base).L.chart.K : Set (rationalPoints J.Y.G)) =
        J.outer.L.chart.i ⁻¹' (J.outer.L.chart.K : Set (rationalPoints X.G)) :=
      Set.ext (J.restrict J.base)
    rw [he, J.compact]
    exact A.A.openCompact.preimage J.outer.L.chart.i.continuous
  factor := J.factor
  project := (projectFace R a S).comp A.A.project
  height T g := projectFace R a S (A.A.height (extend A.A.roots hS T) (J.outer.L.chart.i g))
  height_eq T m n k := congrArg (projectFace R a S) (innerHeight_eq hS J fine T m n k)
  roots := isRootSet_leviRoots A.A.roots hS
  flat := isLeviSpace_leviRoots_of_mem_faces A.A.roots A.A.flat hS
  covers := J.covers
  maximal := J.maximal
  onto := by
    intro x
    obtain ⟨y, hy⟩ := projectFace_onto (R := R) (S := S) (a := a) x
    obtain ⟨z, hz⟩ := A.A.onto y
    exact ⟨z, (congrArg (projectFace R a S) hz).trans hy⟩
  invariant x y h := congrArg (projectFace R a S) (A.A.invariant x y h)
  positive g T U v hv := innerPositive (A := A) hS (J.outer.L.chart.i g) T U v hv

private theorem innerDistinct (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val) :
    Function.Injective fun T => (J.chart T).L.chart.U := by
  intro T U h
  change (J.chart T).L.chart.U = (J.chart U).L.chart.U at h
  have he : rootRadical V T.val = rootRadical V U.val := by
    rw [← J.radical T, ← J.radical U, h]
  have he' : extend A.A.roots hS T = extend A.A.roots hS U := by
    apply A.distinct
    change (A.chart _).L.chart.U = (A.chart _).L.chart.U
    rw [fine, fine]
    change rootRadical V (S ∪ T.val) = rootRadical V (S ∪ U.val)
    unfold rootRadical at he ⊢
    rw [Finset.iSup_union, Finset.iSup_union, he]
  have hu : S ∪ T.val = S ∪ U.val := congrArg Subtype.val he'
  apply Subtype.ext
  rw [← union_inter_leviRoots_left T.property, hu, union_inter_leviRoots_left U.property]

omit [Module ℝ D] in
private theorem pointSurj (N : SourceSpace F) (d : Weighted.HeightImage N.α ≃+ Γ) (x : Γ) :
    ∃ n, d ((Weighted.twistedHeight N.α).height n) = x :=
  (d.surjective.comp (Weighted.twistedHeightLaws.{0,0,0} N.α).2.1) x

private theorem innerRelative (hS : S ∈ faces R a) (J : RationalFaceCharts A V S) (x : Γ) :
    (A.realize x.val).val ∈ relativeSpace (leviRoots R S) a ↔
      Weighted.leviHeightLinear (J.chart J.base).L (d.symm x) = 0 := by
  obtain ⟨n, rfl⟩ := pointSurj N d x
  rw [AddEquiv.symm_apply_apply, Weighted.leviHeightLinear_point, ← J.kernel,
    faceCenter A.A.roots A.A.flat hS]
  exact and_iff_right (Subtype.coe_prop _)

private theorem innerAgrees (hS : S ∈ faces R a) (n : rationalPoints N.G) :
    (A.realize (d ((Weighted.twistedHeight N.α).height n)).val).val -
      (projectFace R a S (A.A.project (localHeight N.G n).toAdd)).val ∈
        centralSpace (leviRoots R S) := by
  have h := (centralSpace (leviRoots R S)).add_mem (central_le (A.agrees n))
    (projectFace_error A.A.roots A.A.flat hS (A.A.project (localHeight N.G n).toAdd))
  rwa [sub_add_sub_cancel] at h

private theorem innerChamber (hS : S ∈ faces R a) (T : ↥(parabolics (leviRoots R S) a)) :
    ∃ m ∈ Subgroup.center (rationalPoints N.G), rationalPoints.mapEquiv N.α m = m ∧
      let h := (A.realize (d ((Weighted.twistedHeight N.α).height m)).val).val
      IsRegular (leviRoots R S) a h ∧ posSet (leviRoots R S) h = T.val := by
  obtain ⟨m, hm, hf, hr, hp⟩ := A.chambers (extend A.A.roots hS T)
  refine ⟨m, hm, hf, ⟨hr.1, fun β hβ => hr.2 β (Finset.mem_filter.mp hβ).1⟩, ?_⟩
  let h := (A.realize (d ((Weighted.twistedHeight N.α).height m)).val).val
  have he : posSet (leviRoots R S) h = posSet R h ∩ leviRoots R S := by
    ext β
    simp only [mem_posSet, Finset.mem_inter]
    exact ⟨fun hb => ⟨⟨(Finset.mem_filter.mp hb.1).1, hb.2⟩, hb.1⟩, fun hb => ⟨hb.2, hb.1.2⟩⟩
  rw [he, hp]
  exact union_inter_leviRoots_left T.property

/-! ## Contraction in the intermediate Levi -/

private theorem radical_trivial (L : SourceLevi X M) {m : rationalPoints M.G}
    (hm : L.L.chart.i m ∈ L.L.chart.U) : m = 1 := by
  let u := (L.L.chart.adU 1).symm ⟨L.L.chart.i m, hm⟩
  have hu : (rationalTwist X.α).ad (L.L.chart.j 1) u.val = L.L.chart.i m := by
    rw [← L.L.chart.restrict]
    exact congrArg Subtype.val ((L.L.chart.adU 1).apply_symm_apply ⟨L.L.chart.i m, hm⟩)
  have he : (rationalTwist X.α).right (L.L.chart.j m) 1 =
      (rationalTwist X.α).right (L.L.chart.j 1) u.val := by
    rw [TwistedSpace.right_one, TwistedSpace.right_eq_left_ad, hu, ← L.L.chart.left]
    change L.L.chart.j m = L.L.chart.j (m * 1)
    rw [mul_one]
  have hp : (m, (1 : L.L.chart.U)) = (1, u) := L.L.chart.product.injective he
  exact congrArg Prod.fst hp

private theorem mem_inner (h : RadicalProduct P L Q) (y : rationalPoints M.G) :
    L.L.chart.i y ∈ P.L.chart.U ↔ y ∈ Q.L.chart.U := by
  rw [h]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    have hy : y * v⁻¹ = 1 := by
      apply radical_trivial L
      rwa [map_mul, map_inv, he, mul_inv_cancel_right]
    exact (mul_inv_eq_one.mp hy).symm ▸ hv
  · exact fun hy => ⟨1, L.L.chart.U.one_mem, y, hy, (one_mul _).symm⟩

private theorem tendsto_inner (L : SourceLevi X M) (f : ℕ → rationalPoints M.G) :
    Tendsto (fun n => L.L.chart.i (f n)) atTop (𝓝 1) ↔ Tendsto f atTop (𝓝 1) := by
  constructor
  · intro hf
    have hj : Topology.IsEmbedding L.L.chart.j := by
      have h := L.L.chart.product.isEmbedding.comp
        (isEmbedding_prodMkLeft (X := rationalPoints M.G) (1 : L.L.chart.U))
      convert h using 1
      funext y
      simp only [Function.comp_apply, OneMemClass.coe_one, TwistedSpace.right_one]
    apply hj.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, L.L.origin, map_one] using
      hf.mul (tendsto_const_nhds (x := L.L.z))
  · intro hf
    have hc : Continuous (fun m => L.L.chart.i m) := L.L.chart.i.continuous
    simpa only [Function.comp_def, map_one] using (hc.tendsto 1).comp hf

private theorem centralConj {G : Type*} [Group G] {c : G} (hc : c ∈ Subgroup.center G)
    (m y : G) (n : ℕ) : (m * c)⁻¹ ^ n * y * (m * c) ^ n = m⁻¹ ^ n * y * m ^ n := by
  have h : Commute m c := Subgroup.mem_center_iff.mp hc m
  have hc' := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n)
  rw [inv_pow, inv_pow, h.mul_pow, mul_inv_rev]
  calc
    _ = (c ^ n)⁻¹ * (((m ^ n)⁻¹ * y * m ^ n) * c ^ n) := by simp only [mul_assoc]
    _ = _ := by rw [hc', inv_mul_cancel_left]

private theorem tendsto_perturbed (h : SameComposite P L Q) {c : rationalPoints N.G}
    (hc : Q.L.chart.i c ∈ Subgroup.center (rationalPoints M.G))
    (m : rationalPoints N.G) (y : rationalPoints M.G) :
    Tendsto (fun n : ℕ => (P.L.chart.i (m * c))⁻¹ ^ n * L.L.chart.i y *
      (P.L.chart.i (m * c)) ^ n) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => (Q.L.chart.i m)⁻¹ ^ n * y * (Q.L.chart.i m) ^ n) atTop (𝓝 1) := by
  rw [← tendsto_inner L]
  have he (n : ℕ) := congrArg L.L.chart.i (centralConj hc (Q.L.chart.i m) y n)
  simp only [map_mul, map_inv, map_pow] at he
  simp only [compositePoint h, map_mul, map_inv, map_pow, he]

private def heightVector (A : RationalChambers P d R a) (m : rationalPoints N.G) : B :=
  (A.realize (d ((Weighted.twistedHeight N.α).height m)).val).val

private theorem heightVector_mul_pow (A : RationalChambers P d R a)
    (m c : rationalPoints N.G) (k : ℕ) :
    heightVector A (m * c ^ k) = heightVector A m + (k : ℝ) • heightVector A c := by
  have add (x y : rationalPoints N.G) :
      heightVector A (x * y) = heightVector A x + heightVector A y := by
    simp only [heightVector, Weighted.twistedHeight_mul, map_add, AddSubgroup.coe_add,
      Submodule.coe_add]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, add, ih, Nat.cast_succ, add_smul, one_smul, add_assoc]

private theorem innerContracts (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val)
    (m : rationalPoints N.G) (hm : m ∈ Subgroup.center (rationalPoints N.G))
    (hf : rationalPoints.mapEquiv N.α m = m) (hr : IsRegular (leviRoots R S) a (heightVector A m))
    (T : ↥(parabolics (leviRoots R S) a)) (hp : posSet (leviRoots R S) (heightVector A m) = T.val)
    (y : rationalPoints J.Y.G) : y ∈ (J.chart T).L.chart.U ↔
      Tendsto (fun n : ℕ => ((J.chart J.base).L.chart.i m)⁻¹ ^ n * y *
        ((J.chart J.base).L.chart.i m) ^ n) atTop (𝓝 1) := by
  obtain ⟨c, hc, hfc, hcy, hs⟩ := J.direction
  change posSet R (heightVector A c) = S at hs
  have hr' : IsRegular (leviRoots R (posSet R (heightVector A c))) a (heightVector A m) :=
    hs.symm ▸ hr
  have hca : heightVector A c ∈ a := Subtype.coe_prop _
  obtain ⟨k, hk⟩ := exists_regular_add_nsmul (fun _ => neg_mem_rootSet A.A.roots) hca hr'
  obtain ⟨hreg, hpos⟩ := hk k le_rfl
  rw [← heightVector_mul_pow] at hreg hpos
  rw [hs, hp] at hpos
  have hm' := (Subgroup.center _).mul_mem hm ((Subgroup.center _).pow_mem hc k)
  have hf' : rationalPoints.mapEquiv N.α (m * c ^ k) = m * c ^ k := by
    rw [map_mul, map_pow, hf, hfc]
  have hc' : (J.chart J.base).L.chart.i (c ^ k) ∈ Subgroup.center (rationalPoints J.Y.G) := by
    rw [map_pow]
    exact (Subgroup.center _).pow_mem hcy k
  exact ((mem_inner (innerProduct hS J fine T) y).symm.trans
    (A.contracts _ hm' hf' hreg (extend A.A.roots hS T) hpos _)).trans
      (tendsto_perturbed J.composite hc' m y)

/-! ## Assembly -/

private def innerSystem (hS : S ∈ faces R a) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val) :
    RationalChambers (J.chart J.base) d (leviRoots R S) a where
  A := innerArthur hS J fine
  measures T := (J.chart T).measures
  inclusions := J.inclusions
  origins := J.origins
  baseRadical := rfl
  distinct := innerDistinct hS J fine
  realize := A.realize
  relative := innerRelative hS J
  agrees := innerAgrees (A := A) hS
  chambers := innerChamber (A := A) hS
  contracts := innerContracts hS J fine

private def makeFace (hunit : ∀ g, ‖(X.D.ω g : ℂ)‖ = 1) (Z : ↥(leviSpaces R a))
    (hS : S ∈ faces R a) (hs : faceSpace R a S = Z.val) (J : RationalFaceCharts A V S)
    (fine : ∀ U, (A.chart U).L.chart.U = rootRadical V U.val) : DescentFace A Z where
  S := S
  face := hS
  space := hs
  Y := J.Y
  unitary := by
    intro y
    rw [J.outer.measures.character]
    exact hunit _
  outer := J.outer
  inner := J.chart J.base
  composite := J.composite
  system := innerSystem hS J fine
  realize := rfl
  compact := J.compact
  restrict := J.restrict J.base
  chambers T := ⟨extend A.A.roots hS T, rfl, innerProduct hS J fine T⟩

private theorem geometry (hunit : ∀ g, ‖(X.D.ω g : ℂ)‖ = 1) (W : RationalRefinement C Q d) :
    Nonempty (DescentGeometry C Q d) := by
  obtain ⟨ξ, hξ, hg, hfaces⟩ := genericFaces C.A.roots C.A.flat W.A.A.flat W.le
  choose S hS hs hselect using hfaces
  let J (Z : ↥(leviSpaces R W.a)) := Classical.choice (W.charts (S Z) (hS Z))
  obtain ⟨hbase, hch⟩ := coarseProducts W
  refine ⟨⟨W.a, W.le, W.P, W.composite, W.A, ?_, W.compact, hbase, hch, ξ, hξ, hg,
    fun Z => makeFace hunit Z (hS Z) (hs Z) (J Z) W.fine, hselect⟩⟩
  intro x
  obtain ⟨n, rfl⟩ := pointSurj N d x
  have he : projectLinear Q d e (d ((Weighted.twistedHeight N.α).height n)) =
      e ((Weighted.twistedHeight M.α).height (Q.L.chart.i n)) := by
    change e (Weighted.leviHeightLinear Q.L (d.symm (d _))) = _
    rw [AddEquiv.symm_apply_apply, Weighted.leviHeightLinear_point]
  rw [he]
  exact W.height n

end DescentGeometryReduction

open DescentGeometryReduction in
theorem descentGeometryReduction : DescentGeometryReductionStatement.{u,v,w} := by
  intro refineLarge refineSmall traces F _ _ _ _ _ X M L E _ _ Λ e he hu
  constructor
  · intro N Q D _ _ Γ d hd
    obtain ⟨T, i, hi, hf⟩ := ParabolicLeviTorus.exists_maximalSplitTorus_factor
      parabolicDynamic M.D.reductive Q.L.parabolic Q.L.rational
    let H : SourceApartment M := ⟨T, i, hi⟩
    obtain ⟨n, R, b, C, refineQ⟩ := refineLarge L e he hu H
    obtain ⟨W⟩ := refineQ Q hf d hd
    exact ⟨n, R, b, C, geometry hu W⟩
  · intro hM
    obtain ⟨H, O, hO⟩ := traces M e he hM
    obtain ⟨n, R, b, C, refineQ⟩ := refineSmall L e he hu H
    refine ⟨n, R, b, C, O, fun j => ?_⟩
    obtain ⟨W⟩ := refineQ (O.source j).Q (hO j) (O.source j).d (O.orbit j).full
    exact geometry hu W

end Langlands.Stabilization.Local.WeightedPadic
