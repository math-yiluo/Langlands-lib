import Langlands.BaseChange.Unitary.SimilitudeDefiniteRealCoordinates
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.AffinePointPiProducts
import Langlands.GroupScheme.AffineWeilBaseChange
import Langlands.GroupScheme.AffineWeilRestrictionTopology

/-! # Real coordinates of the definite adelic groups -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.PositiveRealTorus Langlands.GroupScheme
  Langlands.Shimura Langlands.TraceFormula _root_.Algebra

private local instance coefficientTopology {R : CommRingCat} (A : Type) [CommRing A]
    [Algebra R A] [TopologicalSpace A] : TopologicalSpace (CommAlgCat.of R A) :=
  ‹TopologicalSpace A›

private local instance pointTopology {R : CommRingCat} (J : GroupScheme (Spec R))
    (A : CommAlgCat R) [TopologicalSpace A] : TopologicalSpace (J.affinePoints A) :=
  J.affinePointsTopologicalSpace A

private def pointCoefficientEquiv {R : CommRingCat} (J : GroupScheme (Spec R))
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₐ[R] B)
    (he : Continuous e) (he' : Continuous e.symm) :
    J.affinePoints (CommAlgCat.of R A) ≃ₜ* J.affinePoints (CommAlgCat.of R B) where
  toMulEquiv := (J.affinePointFunctor.mapIso (CommAlgCat.isoMk e)).groupIsoToMulEquiv
  continuous_toFun := J.continuous_affinePointMap (CommAlgCat.ofHom e.toAlgHom) he
  continuous_invFun := J.continuous_affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) he'

private def pointSchemeEquiv {R : CommRingCat} {J J' : GroupScheme (Spec R)}
    (e : J ≅ J') (A : CommAlgCat R) [TopologicalSpace A] :
    J.affinePoints A ≃ₜ* J'.affinePoints A where
  toHomeomorph := affinePointsIsoHomeomorph e A
  map_mul' := affinePointsIsoHomeomorph_map_mul e A

private def continuousPiEquiv {I : Type} {A B : I → Type}
    [∀ i, Mul (A i)] [∀ i, Mul (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ* B i) : (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := continuous_pi fun i => (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (e i).symm.continuous.comp (continuous_apply i)

private theorem continuousPiEquiv_apply {I : Type} {A B : I → Type}
    [∀ i, Mul (A i)] [∀ i, Mul (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, A i ≃ₜ* B i) (x : ∀ i, A i) (v : I) :
    continuousPiEquiv e x v = e v (x v) := rfl

private def continuousPiProd {I A B : Type} [Mul A] [Mul B]
    [TopologicalSpace A] [TopologicalSpace B] :
    (I → A × B) ≃ₜ* (I → A) × (I → B) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)

private theorem continuousPiProd_apply {I A B : Type} [Mul A] [Mul B]
    [TopologicalSpace A] [TopologicalSpace B] (x : I → A × B) :
    continuousPiProd x = (fun i => (x i).1, fun i => (x i).2) := rfl

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k
local notation "A∞" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "Aᵥ" => fun v : I => CommAlgCat.of k (NumberField.InfinitePlace.Completion v)
local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L

private def realCompletionEquiv (v : I) :
    letI : Algebra k ℝ := (v.embedding_of_isReal (IsTotallyReal.isReal v)).toAlgebra
    v.Completion ≃ₐ[k] ℝ := by
  let hv := IsTotallyReal.isReal v
  letI : Algebra k ℝ := (v.embedding_of_isReal hv).toAlgebra
  refine { NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv with
    commutes' := fun r => ?_ }
  exact NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hv
    ((WithAbs.equiv v.1).symm r)

private def baseRealFactor (v : I) :
    (G).affinePoints (Aᵥ v) ≃ₜ* ℝ≥0ˣ × Matrix.unitaryGroup (Fin n) ℂ := by
  let hv := IsTotallyReal.isReal v
  letI : Algebra k ℝ := (v.embedding_of_isReal hv).toAlgebra
  let e := realCompletionEquiv v
  let a := (D.definite (v.embedding_of_isReal hv)).2.choose
  have ha := (D.definite (v.embedding_of_isReal hv)).2.choose_spec
  have hf : Continuous e :=
    (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous
  have hb : Continuous e.symm :=
    (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous
  letI : TopologicalSpace ((G).affinePoints (CommAlgCat.of k ℝ)) :=
    (G).affinePointsTopologicalSpace (CommAlgCat.of k ℝ)
  exact (pointCoefficientEquiv G e hf hb).trans
    (definiteRealCoordinates D.basis D.involution.involution a D.rank_pos ha)

/-- Real points of the definite group in positive scalar and compact matrix
coordinates at each real place. -/
def similitudeBaseRealCoordinates : InfiniteAdelicGroupPoints k G ≃ₜ*
    SimilitudeArchScalars I × SimilitudeArchCompact I n := by
  letI : TopologicalSpace ((G).affinePoints (CommAlgCat.of k ((i : I) → (Aᵥ i : Type)))) :=
    (G).affinePointsTopologicalSpace (CommAlgCat.of k ((i : I) → (Aᵥ i : Type)))
  exact (((G).affinePointsPiHomeomorph Aᵥ).trans
    (continuousPiEquiv (baseRealFactor D))).trans continuousPiProd

section RestrictedPoints

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private local instance tensorTopology (C : Type) [CommRing C] [Algebra k C]
    [TopologicalSpace C] : TopologicalSpace (C ⊗[k] L) :=
  moduleTopology C (C ⊗[k] L)

private local instance tensorModuleTopology (C : Type) [CommRing C] [Algebra k C]
    [TopologicalSpace C] : IsModuleTopology C (C ⊗[k] L) :=
  ⟨rfl⟩

private local instance tensorPointTopology (C : Type) [CommRing C] [Algebra k C]
    [TopologicalSpace C] (J : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (J.affinePoints (CommAlgCat.of k (C ⊗[k] L))) :=
  J.affinePointsTopologicalSpace _

section WeilGroundPoints

variable (C : Type) [CommRing C] [baseAlgebra : Algebra k C]
  [TopologicalSpace C] [IsTopologicalRing C]
  (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

local notation "T" => C ⊗[k] L
local notation "Jₗ" => AffineWeil.unitBaseChange k L J
local notation "Jᵣ" => AffineWeil.groupScheme k L Jₗ

private local instance weilSourceTopology :
    TopologicalSpace ((Jᵣ).affinePoints (CommAlgCat.of k C)) :=
  (Jᵣ).affinePointsTopologicalSpace _

private def weilTensorPoints :
    (Jᵣ).affinePoints (CommAlgCat.of k C) ≃ₜ* J.affinePoints (CommAlgCat.of k T) := by
  let F := AffineWeil.BaseChange.factor k L C Jₗ
  let W := AffineWeil.BaseChange.target k L C Jₗ
  letI : IsTopologicalRing T := IsModuleTopology.isTopologicalRing C T
  letI : TopologicalSpace (F.affinePoints (CommAlgCat.of T T)) :=
    F.affinePointsTopologicalSpace _
  letI : TopologicalSpace (W.affinePoints (CommAlgCat.of C C)) :=
    W.affinePointsTopologicalSpace _
  let F' := AffineWeil.BaseChange.source k L C Jₗ
  letI : TopologicalSpace (F'.affinePoints (CommAlgCat.of C C)) :=
    F'.affinePointsTopologicalSpace _
  letI : TopologicalSpace ((Jₗ).affinePoints (CommAlgCat.of L T)) :=
    (Jₗ).affinePointsTopologicalSpace _
  refine (affinePointsBaseChangeContinuousMulEquiv k C C Jᵣ).trans ?_
  refine (pointSchemeEquiv (AffineWeil.BaseChange.iso k L C Jₗ) _).trans ?_
  refine (AffineWeil.basePointsContinuousEquiv C T F).trans ?_
  exact (affinePointsBaseChangeContinuousMulEquiv L T T Jₗ).symm.trans
    (affinePointsBaseChangeContinuousMulEquiv k L T J).symm

private theorem baseChangePoints_symm_map {R S A A' : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing A'] [Algebra R S] [Algebra R A] [Algebra R A']
    [Algebra S A] [Algebra S A'] [IsScalarTower R S A] [IsScalarTower R S A']
    (J : GroupScheme (Spec (CommRingCat.of R))) (a : A →ₐ[S] A')
    (p : ((GroupScheme.baseChange (Spec.algebraMap R S)).obj J).affinePoints
      (CommAlgCat.of S A)) :
    (affinePointsBaseChangeMulEquiv R S A' J).symm
      (((GroupScheme.baseChange (Spec.algebraMap R S)).obj J).affinePointMap
        (CommAlgCat.ofHom a) p) =
      J.affinePointMap (CommAlgCat.ofHom (a.restrictScalars R))
        ((affinePointsBaseChangeMulEquiv R S A J).symm p) := by
  apply (affinePointsBaseChangeMulEquiv R S A' J).injective
  rw [MulEquiv.apply_symm_apply, ← affinePointsBaseChangeMulEquiv_naturality,
    MulEquiv.apply_symm_apply]

omit [IsTotallyReal k] [NumberField L] in
private theorem weilTensorPoints_comm (q : (Jᵣ).affinePoints (CommAlgCat.of k C)) :
    J.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.comm k C L).toAlgHom)
      (weilTensorPoints (L := L) C J q) =
        AffineWeil.unitGroundPointsEquiv k L J (CommAlgCat.of k C) q := by
  have h : baseAlgebra = (algebraMap k C).toAlgebra := toAlgebra_algebraMap.symm
  generalize he : algebraMap k C = f at h
  cases h
  clear he
  let : Algebra k C := f.toAlgebra
  let R := CommAlgCat.of C C
  let F := AffineWeil.BaseChange.factor k L C Jₗ
  let ζ := Algebra.TensorProduct.rid C T T
  let β := AffineWeil.BaseChange.tensorEquiv k L C R
  let q₁ := affinePointsBaseChangeMulEquiv k C C Jᵣ q
  let p := AffineWeil.pointsEquiv C T F R
    (AffineWeil.BaseChange.pointEquiv k L C Jₗ R q₁)
  let z := (affinePointsBaseChangeMulEquiv L T (T ⊗[C] C) Jₗ).symm p
  have hζ : weilTensorPoints (L := L) C J q =
      (affinePointsBaseChangeMulEquiv k L T J).symm
        ((affinePointsBaseChangeMulEquiv L T T Jₗ).symm
          (F.affinePointMap (CommAlgCat.ofHom ζ.toAlgHom) p)) := by
    have h := AffineWeil.BaseChange.iso_hom_points k L C Jₗ R q₁
    unfold p
    rw [← h]
    rfl
  have hβ : AffineWeil.unitGroundPointsEquiv k L J (CommAlgCat.of k C) q =
      (affinePointsBaseChangeMulEquiv k L (L ⊗[k] C) J).symm
        ((Jₗ).affinePointMap (CommAlgCat.ofHom β.toAlgHom) z) := by
    have hq : AffineWeil.baseChangeTensorPointsEquiv k L C Jₗ R q₁ =
        AffineWeil.pointsEquiv k L Jₗ C q :=
      congrArg (AffineWeil.pointsEquiv k L Jₗ C)
        ((affinePointsBaseChangeMulEquiv k C C Jᵣ).symm_apply_apply q)
    have hp : p = AffineWeil.pointsEquiv C T F R
        ((AffineWeil.BaseChange.targetPointsEquiv k L C Jₗ R).symm
          (AffineWeil.pointsEquiv k L Jₗ C q)) := by
      simp only [p, AffineWeil.BaseChange.pointEquiv, MulEquiv.trans_apply, hq]
    have h := (AffineWeil.BaseChange.targetPointsEquiv k L C Jₗ R).apply_symm_apply
      (AffineWeil.pointsEquiv k L Jₗ C q)
    change AffineWeil.BaseChange.factorTensorPointsEquiv k L C Jₗ R
      (AffineWeil.pointsEquiv C T F R
        ((AffineWeil.BaseChange.targetPointsEquiv k L C Jₗ R).symm
          (AffineWeil.pointsEquiv k L Jₗ C q))) = _ at h
    rw [← hp] at h
    simp only [AffineWeil.BaseChange.factorTensorPointsEquiv, MulEquiv.trans_apply] at h
    change (Jₗ).affinePointMap (CommAlgCat.ofHom β.toAlgHom) z =
      AffineWeil.pointsEquiv k L Jₗ C q at h
    exact congrArg (affinePointsBaseChangeMulEquiv k L (L ⊗[k] C) J).symm h.symm
  have hcoeff : (Algebra.TensorProduct.comm k C L).toAlgHom.comp
      ((ζ.toAlgHom.restrictScalars L).restrictScalars k) =
      β.toAlgHom.restrictScalars k := by
    apply AlgHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul t a =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
      | tmul c b =>
        change Algebra.TensorProduct.comm k C L (ζ ((c ⊗ₜ[k] b) ⊗ₜ[C] a)) =
          AffineWeil.BaseChange.tensorEquiv k L C R ((c ⊗ₜ[k] b) ⊗ₜ[C] (a : R))
        rw [AffineWeil.BaseChange.tensorEquiv_tmul]
        simp [ζ, Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.smul_def, mul_comm]
        rfl
  rw [hζ, hβ, baseChangePoints_symm_map Jₗ ζ.toAlgHom p,
    baseChangePoints_symm_map J (ζ.toAlgHom.restrictScalars L) z,
    baseChangePoints_symm_map J β.toAlgHom z]
  change J.affinePointMap _
    (J.affinePointMap _ ((affinePointsBaseChangeMulEquiv k L _ J).symm z)) =
      J.affinePointMap _ ((affinePointsBaseChangeMulEquiv k L _ J).symm z)
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, hcoeff]

end WeilGroundPoints

local notation "C[" v "]" => NumberField.InfinitePlace.Completion v
local notation "T[" v "]" => C[v] ⊗[k] L

private def realSplit (v : I) : T[v] ≃ₐ[C[v]] (Fin l → C[v]) :=
  (D.realSplit v).choose

private def upperFactorPoints (v : I) :
    (H).affinePoints (Aᵥ v) ≃ₜ* (Fin l → (G).affinePoints (Aᵥ v)) := by
  letI : IsModuleTopology C[v] (Fin l → C[v]) := inferInstance
  letI : ContinuousAdd T[v] := IsModuleTopology.toContinuousAdd C[v] T[v]
  let e := realSplit D v
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  letI : TopologicalSpace ((G).affinePoints (CommAlgCat.of k (Fin l → C[v]))) :=
    (G).affinePointsTopologicalSpace _
  exact ((weilTensorPoints (L := L) C[v] G).trans
    (pointCoefficientEquiv G (e.restrictScalars k) hf hb)).trans
      ((G).affinePointsPiHomeomorph (fun _ : Fin l => Aᵥ v))

private def realSplitAt (v : I) (s : Fin l) : L ⊗[k] C[v] →ₐ[k] C[v] :=
  (Pi.evalAlgHom k (fun _ : Fin l => C[v]) s).comp
    (((realSplit D v).restrictScalars k).toAlgHom.comp
      (Algebra.TensorProduct.comm k L C[v]).toAlgHom)

private theorem upperFactorPoints_apply (v : I) (q : (H).affinePoints (Aᵥ v)) (s : Fin l) :
    upperFactorPoints D v q s =
      (G).affinePointMap (CommAlgCat.ofHom (realSplitAt D v s))
        (AffineWeil.unitGroundPointsEquiv k L G (Aᵥ v) q) := by
  let e := (Algebra.TensorProduct.comm k C[v] L)
  let P := ((G).affinePointFunctor.mapIso (CommAlgCat.isoMk e)).groupIsoToMulEquiv
  have h : weilTensorPoints (L := L) C[v] G q =
      (G).affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom)
        (AffineWeil.unitGroundPointsEquiv k L G (Aᵥ v) q) := by
    change _ = P.symm _
    apply P.injective
    rw [MulEquiv.apply_symm_apply]
    exact weilTensorPoints_comm C[v] G q
  change (G).affinePointMap (CommAlgCat.ofHom (Pi.evalAlgHom k (fun _ : Fin l => C[v]) s))
    ((G).affinePointMap (CommAlgCat.ofHom ((realSplit D v).restrictScalars k).toAlgHom)
      (weilTensorPoints (L := L) C[v] G q)) = _
  rw [h, ← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp,
    ← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp]
  rfl

private theorem upperFactorPoints_unit (v : I) (p : (G).affinePoints (Aᵥ v)) (s : Fin l) :
    upperFactorPoints D v ((G).affinePointsTarget (AffineWeil.unit k L G) (Aᵥ v) p) s = p := by
  rw [upperFactorPoints_apply, AffineWeil.unitGroundPointsEquiv_unit]
  let a : C[v] →ₐ[k] L ⊗[k] C[v] := Algebra.TensorProduct.includeRight
  change (G).affinePointMap _
    ((G).affinePointMap (CommAlgCat.ofHom a) p) = p
  have hc : (realSplitAt D v s).comp a =
      AlgHom.id k C[v] := by
    apply AlgHom.ext
    intro a
    change realSplit D v (algebraMap C[v] T[v] a) s = a
    rw [(realSplit D v).commutes]
    rfl
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, hc]
  change (G).affinePointMap (𝟙 (Aᵥ v)) p = p
  rw [affinePointMap_id, MonoidHom.id_apply]

private theorem upperFactorPoints_cyclic (v : I) (q : (H).affinePoints (Aᵥ v)) (s : Fin l) :
    upperFactorPoints D v
      ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G D.generator) (Aᵥ v) q) s =
        upperFactorPoints D v q (finRotate l s) := by
  rw [upperFactorPoints_apply, upperFactorPoints_apply, AffineWeil.unitGaloisAction_groundPoints]
  let σ := TensorGaloisPoint.coefficientConjugate k L C[v] D.generator
  let e := Algebra.TensorProduct.comm k L C[v]
  let ρ := Algebra.TensorProduct.congr (AlgEquiv.refl : C[v] ≃ₐ[C[v]] C[v]) D.generator
  have hswap : e.toAlgHom.comp σ = (ρ.restrictScalars k).toAlgHom.comp e.toAlgHom := by
    apply AlgHom.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b a => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h : (realSplitAt D v s).comp σ = realSplitAt D v (finRotate l s) := by
    apply AlgHom.ext
    intro y
    change realSplit D v (e (σ y)) s = realSplit D v (e y) (finRotate l s)
    rw [show e (σ y) = ρ (e y) from DFunLike.congr_fun hswap y]
    exact congrFun ((D.realSplit v).choose_spec (e y)) s
  change (G).affinePointMap _ ((G).affinePointMap (CommAlgCat.ofHom σ) _) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, h]

private def continuousUncurry {X Y A : Type} [Mul A] [TopologicalSpace A] :
    (X → Y → A) ≃ₜ* (X × Y → A) where
  toFun f v := f v.1 v.2
  invFun f v s := f (v, s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun v => (continuous_apply v.2).comp (continuous_apply v.1)
  continuous_invFun := continuous_pi fun v => continuous_pi fun s => continuous_apply (v, s)

private theorem continuousUncurry_apply {X Y A : Type} [Mul A] [TopologicalSpace A]
    (f : X → Y → A) (v : X × Y) : continuousUncurry f v = f v.1 v.2 := rfl

/-- Real points of the restricted group in the cyclically ordered scalar and
compact coordinates over each real place. -/
def similitudeRestrictedRealCoordinates : InfiniteAdelicGroupPoints k H ≃ₜ*
    SimilitudeArchScalars (I × Fin l) × SimilitudeArchCompact (I × Fin l) n := by
  letI : TopologicalSpace ((H).affinePoints (CommAlgCat.of k ((i : I) → (Aᵥ i : Type)))) :=
    (H).affinePointsTopologicalSpace (CommAlgCat.of k ((i : I) → (Aᵥ i : Type)))
  exact (((H).affinePointsPiHomeomorph Aᵥ).trans
    (continuousPiEquiv fun v =>
      (upperFactorPoints D v).trans (continuousPiEquiv fun _ => baseRealFactor D v))).trans
        (continuousUncurry.trans continuousPiProd)

private theorem baseCoordinates_apply (x : InfiniteAdelicGroupPoints k G) (v : I) :
    ((similitudeBaseRealCoordinates D x).1 v, (similitudeBaseRealCoordinates D x).2 v) =
      baseRealFactor D v ((G).affinePointsEval Aᵥ v x) := rfl

private theorem upperCoordinates_apply (x : InfiniteAdelicGroupPoints k H) (v : I) (s : Fin l) :
    ((similitudeRestrictedRealCoordinates D x).1 (v, s),
      (similitudeRestrictedRealCoordinates D x).2 (v, s)) =
        baseRealFactor D v (upperFactorPoints D v ((H).affinePointsEval Aᵥ v x) s) := by
  simp only [similitudeRestrictedRealCoordinates, ContinuousMulEquiv.trans_apply,
    continuousPiProd_apply, continuousUncurry_apply, continuousPiEquiv_apply, affinePointsPiHomeomorph,
    ContinuousMulEquiv.coe_mk]
  erw [(H).affinePointsPiEquiv_apply Aᵥ x v]

omit [NumberField k] [IsTotallyReal k] in
private theorem infiniteEval_target {J J' : GroupScheme (Spec (CommRingCat.of k))}
    (f : J ⟶ J') [IsAffine J.X.left] [IsAffine J'.X.left]
    (x : InfiniteAdelicGroupPoints k J) (v : I) :
    J'.affinePointsEval Aᵥ v (J.affinePointsTarget f A∞ x) =
      J.affinePointsTarget f (Aᵥ v) (J.affinePointsEval Aᵥ v x) := by
  simp only [affinePointsEval, affinePointMap_apply, affinePointsTarget_apply, Category.assoc]

private theorem productFunctions_ext {J A B : Type} {x y : (J → A) × (J → B)}
    (h : ∀ v : J, (x.1 v, x.2 v) = (y.1 v, y.2 v)) : x = y :=
  Prod.ext (funext fun v => (Prod.mk.inj (h v)).1) (funext fun v => (Prod.mk.inj (h v)).2)

/-- The unit of restriction repeats the base coordinates at every position of
the split real cycle. -/
theorem similitudeRestrictedRealCoordinates_unit (x : InfiniteAdelicGroupPoints k G) :
    similitudeRestrictedRealCoordinates D
      ((G).affinePointsTarget (AffineWeil.unit k L G) A∞ x) =
        (fun v => (similitudeBaseRealCoordinates D x).1 v.1,
          fun v => (similitudeBaseRealCoordinates D x).2 v.1) := by
  apply productFunctions_ext
  rintro ⟨v, s⟩
  rw [upperCoordinates_apply, baseCoordinates_apply, infiniteEval_target, upperFactorPoints_unit]

/-- The generator acts on both real factors by the prescribed cyclic shift. -/
theorem similitudeRestrictedRealCoordinates_cyclic (x : InfiniteAdelicGroupPoints k H) :
    similitudeRestrictedRealCoordinates D
      ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G D.generator) A∞ x) =
        (fun v => (similitudeRestrictedRealCoordinates D x).1 (v.1, finRotate l v.2),
          fun v => (similitudeRestrictedRealCoordinates D x).2 (v.1, finRotate l v.2)) := by
  apply productFunctions_ext
  rintro ⟨v, s⟩
  rw [upperCoordinates_apply, upperCoordinates_apply, infiniteEval_target,
    upperFactorPoints_cyclic]

local notation "T₀" => Gm (Spec (CommRingCat.of k))
local notation "iG" => AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L

private theorem baseRealFactor_scalar (v : I)
    (x : GroupScheme.affinePoints (T₀).toGrp (Aᵥ v)) (r : ℝ≥0ˣ)
    (hx : (NumberField.InfinitePlace.Completion.extensionEmbedding v
      (Gm.affineUnitsEquiv (CommRingCat.of k) (Aᵥ v) x).val).re = (r : ℝ≥0)) :
    baseRealFactor D v (GroupScheme.affinePointsTarget (T₀).toGrp iG (Aᵥ v) x) =
      (r, 1) := by
  let hv := IsTotallyReal.isReal v
  let : Algebra k ℝ := (v.embedding_of_isReal hv).toAlgebra
  let e := realCompletionEquiv v
  let α := CommAlgCat.ofHom e.toAlgHom
  let U := Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k ℝ)
  have hr : U (GroupScheme.affinePointMap (T₀).toGrp α x) = positiveUnitMap ℝ r := by
    change Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k ℝ)
      (GroupScheme.affinePointMap (T₀).toGrp α x) = _
    rw [Gm.affineUnitsEquiv_naturality]
    apply Units.ext
    change e (Gm.affineUnitsEquiv (CommRingCat.of k) (Aᵥ v) x).val = (r : ℝ≥0)
    rw [← NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv] at hx
    exact hx
  have hpoint : GroupScheme.affinePointMap (T₀).toGrp α x = U.symm (positiveUnitMap ℝ r) :=
    U.eq_symm_apply.mpr hr
  have hmap : (G).affinePointMap α (GroupScheme.affinePointsTarget (T₀).toGrp iG (Aᵥ v) x) =
      GroupScheme.affinePointMap (T₀).toGrp α x ≫ (iG).hom.hom := by
    simp only [affinePointMap_apply, affinePointsTarget_apply, Category.assoc]
  let a := (D.definite (v.embedding_of_isReal hv)).2.choose
  have ha := (D.definite (v.embedding_of_isReal hv)).2.choose_spec
  change definiteRealCoordinates D.basis D.involution.involution a D.rank_pos ha
    ((G).affinePointMap α (GroupScheme.affinePointsTarget (T₀).toGrp iG (Aᵥ v) x)) = _
  rw [hmap, hpoint]
  exact definiteRealCoordinates_scalar D.basis D.involution.involution a D.rank_pos ha r

/-- In the base chart, a scalar point that is positive at every real place
has those scalar coordinates and identity compact coordinates. -/
theorem similitudeBaseRealCoordinates_scalar (x : InfiniteAdelicGroupPoints k (T₀).toGrp)
    (r : SimilitudeArchScalars I)
    (hx : ∀ v : I, (NumberField.InfinitePlace.Completion.extensionEmbedding v
      ((Gm.affineUnitsEquiv (CommRingCat.of k) A∞ x).val v)).re = (r v : ℝ≥0)) :
    similitudeBaseRealCoordinates D (GroupScheme.affinePointsTarget (T₀).toGrp iG A∞ x) =
      (r, 1) := by
  apply productFunctions_ext
  intro v
  rw [baseCoordinates_apply, infiniteEval_target]
  apply baseRealFactor_scalar D
  have hm := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (CommAlgCat.ofHom (Pi.evalAlgHom k (fun v : I => C[v]) v)) x
  change Gm.affineUnitsEquiv (CommRingCat.of k) (Aᵥ v)
      (GroupScheme.affinePointsEval (T₀).toGrp Aᵥ v x) = _ at hm
  rw [hm]
  exact hx v

end RestrictedPoints

end Langlands.BaseChange.Unitary
