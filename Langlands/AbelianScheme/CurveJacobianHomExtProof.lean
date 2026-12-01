import Langlands.AbelianScheme.CurveJacobianHomExtStatement
import WeilConjectures.AlgebraicGeometry.Curve.Picard
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Jacobian

/-!
# Homomorphisms out of the Jacobian of a curve are determined by `[P₁] - [P₂]`

This module proves `CurveJacobianHomExtStatement`, the uniqueness half of Milne,
*Jacobian varieties*, Proposition 6.4: for a Jacobian pair `(J, F)` of a smooth proper
geometrically connected curve `C` over a field `k`, two homomorphisms `f, g : J ⟶ B` to an
abelian scheme over `k` with `F ≫ f = F ≫ g` are equal.

A point of `J` with values in an algebraically closed field `K` is the class of a line bundle of
degree zero on `C_K`. Such a class is a product of classes `[P] - [Q]` of closed points of
`C_K`, which are the values of `F` at `K`-points of `C ×_k C`, so `f` and `g` agree on it.
Since `J` is reduced and `B` is separated, `f` and `g` agree once they agree on a geometric point
over every point of `J`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- The point of `J` classifying a class of fibrewise degree zero, as a group homomorphism
`Pic⁰(C_T) →* J(T)`, for a representation respecting the group laws. -/
def picardZeroPointHom [SmoothOfRelativeDimension 1 c] [IsProper c] {J : Over (Spec (.of k))}
    [GrpObj J] {r : (picardFunctorDegree c 0).obj.RepresentableBy J}
    (hr : IsPicardZeroMul c r) (T : Over (Spec (.of k))) :
    picardSubgroupDegreeZero c T →* (T ⟶ J) :=
  MonoidHom.mk' (fun L ↦ r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor).app (.op T) ⟨L.1, L.2⟩))
    (fun L M ↦ hr L.1 M.1 L.2 M.2 (L * M).2)

theorem picardZeroPointHom_apply [SmoothOfRelativeDimension 1 c] [IsProper c]
    {J : Over (Spec (.of k))} [GrpObj J] {r : (picardFunctorDegree c 0).obj.RepresentableBy J}
    (hr : IsPicardZeroMul c r) (T : Over (Spec (.of k))) (L : picardSubgroupDegreeZero c T) :
    picardZeroPointHom c hr T L = r.homEquiv.symm ((toSheafify
      (Scheme.fppfTopology.over (Spec (.of k))) (picardSubfunctorDegree c 0).toFunctor).app
        (.op T) ⟨L.1, L.2⟩) := rfl

/-- For a Jacobian pair `(J, F)`, the point of `J` classifying `[x] - [y]` is `(x, y)` followed
by `F`. -/
theorem IsCurveJacobianPair.homEquiv_symm_curvePointDifference [SmoothOfRelativeDimension 1 c]
    [IsProper c] {J : AbelianScheme (Spec (.of k))} {F : pullback c c ⟶ J.X.left}
    {r : (picardFunctorDegree c 0).obj.RepresentableBy J.X}
    (hF : F = (r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app _ (curveDiagonalDifference c))).left)
    {T : Over (Spec (.of k))} (x y : T.left ⟶ C) (hx : x ≫ c = T.hom) (hy : y ≫ c = T.hom) :
    (r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app (.op T)
          (curvePointDifference c x y hx hy))).left =
      pullback.lift x y (hx.trans hy.symm) ≫ F := by
  subst hF
  let w : T ⟶ Over.mk (pullback.fst c c ≫ c) :=
    Over.homMk (pullback.lift x y (hx.trans hy.symm)) (by simp [hx])
  have hw : (picardSubfunctorDegree c 0).toFunctor.map w.op (curveDiagonalDifference c) =
      curvePointDifference c x y hx hy := by
    simp only [curveDiagonalDifference, curvePointDifference_map]
    congr 1 <;> simp [w]
  have key : w ≫ r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor).app _ (curveDiagonalDifference c)) =
      r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app (.op T)
          (curvePointDifference c x y hx hy)) := by
    refine (r.comp_homEquiv_symm _ w).trans ?_
    refine congrArg r.homEquiv.symm ?_
    rw [← hw]
    exact (NatTrans.naturality_apply (toSheafify _ _) w.op _).symm
  exact (congrArg CommaMorphism.left key).symm

/-- If the ideal sheaf of a point `D` of `Hilb^1_{C/k}(T)` is the ideal sheaf of a closed point
`P` of `C_T`, then `𝒪(D)` is the class `𝒪_{C_T}(P)` of `P`, for any structure of `C_T` as a
smooth curve over a field `K`. -/
theorem abelClass_eq_picOfClosedPoint [SmoothOfRelativeDimension 1 c] {K : Type u} [Field K]
    {T : Over (Spec (.of k))} [(pullback c T.hom).Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (pullback c T.hom ↘ Spec (.of K))]
    (D : (hilbertPresheaf c 1).obj (.op T)) (P : closedPoints (pullback c T.hom : Scheme))
    (hD : D.1 = Scheme.IdealSheafData.vanishingIdeal ⟨{P.1}, P.2⟩) :
    abelClass c D = Scheme.Pic.ofClosedPoint K P := by
  obtain ⟨I, hI⟩ := D
  dsimp only at hD
  subst hD
  rfl

/-- Over an algebraically closed field `K`, a closed point `P` of `C_K` is a `K`-point of `C_K`;
its first projection is a `K`-point of `C`. -/
theorem pointOfClosedPoint_fst_comp [LocallyOfFiniteType c] (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K]
    (P : closedPoints (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    (pointOfClosedPoint (pullback.snd c _) P.1 P.2 ≫ pullback.fst c _) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  have h := pointOfClosedPoint_comp (pullback.snd c (Spec.map (CommRingCat.ofHom
    (algebraMap k K)))) P.1 P.2
  rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]

/-- Over an algebraically closed field `K`, the graph of the `K`-point of `C` through a closed
point `P` of `C_K` is the closed point `P`: its ideal sheaf is the ideal sheaf of `P`. -/
theorem curveGraphDivisor_pointOfClosedPoint [IsSeparated c] [LocallyOfFiniteType c] (K : Type u)
    [Field K] [Algebra k K] [IsAlgClosed K]
    (P : closedPoints (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    (curveGraphDivisor c (T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (pointOfClosedPoint (pullback.snd c _) P.1 P.2 ≫ pullback.fst c _)
      (pointOfClosedPoint_fst_comp c K P)).1 =
      Scheme.IdealSheafData.vanishingIdeal ⟨{P.1}, P.2⟩ := by
  let : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Over (Spec (.of K)) :=
    ⟨pullback.snd c _⟩
  have : LocallyOfFiniteType
      (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k K))) ↘ Spec (.of K)) :=
    (inferInstance : LocallyOfFiniteType (pullback.snd c _))
  have hc := pointOfClosedPoint_comp (pullback.snd c (Spec.map (CommRingCat.ofHom
    (algebraMap k K)))) P.1 P.2
  have h : pullback.lift (pointOfClosedPoint (pullback.snd c _) P.1 P.2 ≫ pullback.fst c _)
      (𝟙 (Spec (.of K))) (by rw [Category.id_comp]; exact pointOfClosedPoint_fst_comp c K P) =
      pointOfClosedPoint (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap k K)))) P.1
        P.2 :=
    pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd, hc])
  have hk : (pointOfClosedPoint (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      P.1 P.2).ker = Scheme.IdealSheafData.vanishingIdeal ⟨{P.1}, P.2⟩ :=
    Scheme.ker_pointOfClosedPoint (k := K) P
  rw [← h] at hk
  exact hk

/-- On a smooth proper integral curve `X` over an algebraically closed field `K`, a subgroup `H`
of `Pic(X)` containing the classes `[P] - [Q]` of all pairs of closed points contains every
class of degree zero: such a class is `𝒪_X(D)` for a divisor `D = ∑ n_P P` of degree zero, and
`𝒪_X(D) = ∏ (𝒪_X(P) ⊗ 𝒪_X(P₀)⁻¹)^{n_P}` for any closed point `P₀`. -/
theorem mem_of_picDegreeHom_eq_one {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [IsIntegral X] (H : Subgroup X.Pic)
    (hP : ∀ P Q : closedPoints X,
      Scheme.Pic.ofClosedPoint K P * (Scheme.Pic.ofClosedPoint K Q)⁻¹ ∈ H)
    (L : X.Pic) (hL : Scheme.picDegreeHom K X L = 1) : L ∈ H := by
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : IsNoetherian X := ⟨⟩
  obtain ⟨P₀, -, hP₀⟩ := isClosed_univ.exists_closed_singleton (X := X) Set.univ_nonempty
  let P₀' : closedPoints X := ⟨P₀, hP₀⟩
  have hind (D : X.Divisor) :
      (Scheme.Divisor.toPic K X D).toMul *
        Scheme.Pic.ofClosedPoint K P₀' ^ (-Scheme.Divisor.degree X D) ∈ H := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D D' hD hD' =>
      convert H.mul_mem hD hD' using 1
      simp only [map_add, toMul_add, neg_add, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
    | single P n =>
      rw [Scheme.Divisor.toPic_single, Scheme.Divisor.degree_single, toMul_zsmul, toMul_ofMul,
        zpow_neg, ← div_eq_mul_inv, ← div_zpow, div_eq_mul_inv]
      exact H.zpow_mem (hP P P₀') n
  obtain ⟨e, he⟩ := Scheme.exists_divisorClassGroup_addEquiv_pic (k := K) (C := X)
  obtain ⟨q, hq⟩ := e.surjective (Additive.ofMul L)
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [he] at hq
  have hdeg : Scheme.Divisor.degree X D = 0 := by
    have h1 := Scheme.picDegreeHom_toPic (k := K) (C := X) D
    rw [hq, toMul_ofMul, hL] at h1
    exact ofAdd_eq_one.1 h1.symm
  have := hind D
  rwa [hdeg, neg_zero, zpow_zero, mul_one, hq, toMul_ofMul] at this

/-- Two homomorphisms `f, g : J ⟶ B` out of the Jacobian of a Jacobian pair `(J, F)` with
`F ≫ f = F ≫ g` agree on every point of `J` with values in an algebraically closed field `K`.
Such a point is the class of a line bundle `ℒ` of degree zero on `C_K`, which lies in the
subgroup generated by the classes `[P] - [Q]` of closed points of `C_K`; these classes are
values of `F`. -/
theorem IsCurveJacobianPair.comp_eq_of_isAlgClosed [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] {J : AbelianScheme (Spec (.of k))} {F : pullback c c ⟶ J.X.left}
    (h : IsCurveJacobianPair c J F) {B : AbelianScheme (Spec (.of k))} {f g : J ⟶ B}
    (hfg : F ≫ hom f = F ≫ hom g) (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J.X) :
    x.left ≫ hom f = x.left ≫ hom g := by
  obtain ⟨r, hr, hF⟩ := h
  let T : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let ψ (φ : J ⟶ B) : picardSubgroupDegreeZero c T →* (T ⟶ B.X) :=
    (MonoidHom.mk' (fun a : T ⟶ J.X ↦ a ≫ (groupHom φ).hom.hom)
      (fun a b ↦ MonObj.mul_comp a b _)).comp (picardZeroPointHom c hr T)
  have hψ (φ : J ⟶ B) (L : picardSubgroupDegreeZero c T) :
      (ψ φ L).left = (picardZeroPointHom c hr T L).left ≫ hom φ := rfl
  let H : Subgroup (pullback c T.hom).Pic :=
    (MonoidHom.eqLocus (ψ f) (ψ g)).map (picardSubgroupDegreeZero c T).subtype
  have hgen (y z : T.left ⟶ C) (hy : y ≫ c = T.hom) (hz : z ≫ c = T.hom) :
      (show (pullback c T.hom).Pic from (curvePointDifference c y z hy hz).1) ∈ H := by
    refine Subgroup.mem_map.2
      ⟨⟨(show (pullback c T.hom).Pic from (curvePointDifference c y z hy hz).1),
        (curvePointDifference c y z hy hz).2⟩, ?_, rfl⟩
    have e : (picardZeroPointHom c hr T
        ⟨(show (pullback c T.hom).Pic from (curvePointDifference c y z hy hz).1),
          (curvePointDifference c y z hy hz).2⟩).left =
        pullback.lift y z (hy.trans hz.symm) ≫ F :=
      IsCurveJacobianPair.homEquiv_symm_curvePointDifference c hF y z hy hz
    change ψ f _ = ψ g _
    refine Over.OverMorphism.ext ?_
    rw [hψ, hψ, e, Category.assoc, Category.assoc, hfg]
  -- the curve `C_K` over `K`
  let : (pullback c T.hom).Over (Spec (.of K)) := ⟨pullback.snd c T.hom⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  obtain ⟨h₁, h₂, -, h₄⟩ :=
    smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_pullback_snd c K
  have : SmoothOfRelativeDimension 1 (pullback c T.hom ↘ Spec (.of K)) := h₁
  have : IsProper (pullback c T.hom ↘ Spec (.of K)) := h₂
  have : IsIntegral (pullback c T.hom) := h₄
  -- the classes `[P] - [Q]` of closed points lie in `H`
  have hpt (P : closedPoints (pullback c T.hom : Scheme)) :
      (pointOfClosedPoint (pullback.snd c T.hom) P.1 P.2 ≫ pullback.fst c T.hom) ≫ c =
        T.hom :=
    pointOfClosedPoint_fst_comp c K P
  have hcls (P : closedPoints (pullback c T.hom : Scheme)) :
      abelClass c (curveGraphDivisor c _ (hpt P)) = Scheme.Pic.ofClosedPoint K P :=
    abelClass_eq_picOfClosedPoint c _ P (curveGraphDivisor_pointOfClosedPoint c K P)
  have hP (P Q : closedPoints (pullback c T.hom : Scheme)) :
      Scheme.Pic.ofClosedPoint K P * (Scheme.Pic.ofClosedPoint K Q)⁻¹ ∈ H := by
    have e : (show (pullback c T.hom).Pic from
        (curvePointDifference c _ _ (hpt P) (hpt Q)).1) =
        Scheme.Pic.ofClosedPoint K P * (Scheme.Pic.ofClosedPoint K Q)⁻¹ := by
      change abelClass c _ * (abelClass c _)⁻¹ = _
      rw [hcls, hcls]
    rw [← e]
    exact hgen _ _ (hpt P) (hpt Q)
  -- the class of `x` has degree zero, so it lies in `H`
  obtain ⟨L, hL⟩ :=
    exists_toSheafify_app_eq_of_isAlgClosed (picardSubfunctorDegree c 0).toFunctor (r.homEquiv x)
  have hdeg (L₁ : (pullback c T.hom).Pic) (hL₁ : L₁ ∈ (picardSubfunctorDegree c 0).obj (.op T)) :
      Scheme.picDegreeHom K (pullback c T.hom) L₁ = 1 := by
    have h2 := hL₁ K (𝟙 T)
    have e : Scheme.Pic.map (baseChangeMap c (𝟙 T)) L₁ = L₁ := by
      rw [baseChangeMap_id, Scheme.Pic.map_id]
    change Scheme.Modules.degree K ((fromSkeleton _).obj
      (Scheme.Pic.map (baseChangeMap c (𝟙 T)) L₁).val) = 0 at h2
    rw [e] at h2
    rw [Scheme.picDegreeHom_apply, Scheme.Hom.picDegree_eq, ofAdd_eq_one]
    exact h2
  have hLH : (show (pullback c T.hom).Pic from L.1) ∈ H :=
    mem_of_picDegreeHom_eq_one H hP _ (hdeg _ L.2)
  obtain ⟨M, hM, hML⟩ := Subgroup.mem_map.1 hLH
  have hM' : ψ f M = ψ g M := hM
  have hx : x = picardZeroPointHom c hr T M := by
    have hML' : (⟨M.1, M.2⟩ : (picardSubfunctorDegree c 0).toFunctor.obj (.op T)) = L :=
      Subtype.ext hML
    refine (r.homEquiv.symm_apply_apply x).symm.trans ?_
    rw [← hL, ← hML']
    rfl
  have key : (ψ f M).left = (ψ g M).left := by rw [hM']
  rw [hψ, hψ, ← hx] at key
  exact key

/-- **Homomorphisms out of the Jacobian are determined by `[P₁] - [P₂]`** (Milne, *Jacobian
varieties*, Proposition 6.4, uniqueness). Two homomorphisms `f, g : J ⟶ B` agree on the points
of `J` with values in algebraic closures of its residue fields
(`IsCurveJacobianPair.comp_eq_of_isAlgClosed`); since `J` is reduced and `B` is separated over
`k`, their underlying morphisms are equal. -/
theorem curveJacobianHomExtStatement : CurveJacobianHomExtStatement.{u} := by
  intro k _ C c _ _ _ J F h B f g hfg
  have : IsReduced J.X.left := isReduced_of_smooth J.X.hom
  have hw (φ : J ⟶ B) : hom φ ≫ B.X.hom = J.X.hom := Over.w (groupHom φ).hom.hom
  have hfg' : hom f = hom g := by
    refine ext_of_fromSpecResidueField_eq (hom f) (hom g) B.X.hom Set.univ dense_univ
      (fun p _ ↦ ?_) ((hw f).trans (hw g).symm)
    let κ := J.X.left.residueField p
    let φ : CommRingCat.of k ⟶ κ := Spec.preimage (J.X.left.fromSpecResidueField p ≫ J.X.hom)
    let K := AlgebraicClosure κ
    let : Algebra k K := ((algebraMap κ K).comp φ.hom).toAlgebra
    have hK : Spec.map (CommRingCat.ofHom (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ J.X.left.fromSpecResidueField p ≫
          J.X.hom := by
      rw [← Spec.map_preimage (J.X.left.fromSpecResidueField p ≫ J.X.hom), ← Spec.map_comp]
      rfl
    let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J.X :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ J.X.left.fromSpecResidueField p)
        (by rw [Category.assoc]; exact hK.symm)
    have hx := h.comp_eq_of_isAlgClosed c hfg K x
    obtain ⟨pt⟩ : Nonempty (Spec (.of K)) := inferInstance
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ K))) :=
      ⟨fun y ↦ ⟨pt, Subsingleton.elim _ _⟩⟩
    refine ext_of_isDominant_of_isSeparated B.X.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap κ K))) ?_
    · rw [Category.assoc, Category.assoc, hw, hw]
    · simp only [x, Over.homMk_left, Category.assoc] at hx
      exact hx
  exact congrArg Additive.ofMul (Grp.hom_ext _ _ (Over.OverMorphism.ext hfg'))

end Langlands.AbelianScheme
