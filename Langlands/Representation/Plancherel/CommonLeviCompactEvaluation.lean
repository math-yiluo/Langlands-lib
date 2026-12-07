import Langlands.Representation.Plancherel.DynamicCommonLeviContinuationReindex
import Langlands.Representation.Plancherel.ActualCommonLeviV3GenericPreservation
import Langlands.Representation.Plancherel.ActualCommonLeviCompactTensor

/-! # Evaluation in the fixed compact coefficient picture -/

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096

universe u uV uI uJ

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.Plancherel

open Aubert.General Induction StandardIntertwining
open UnramifiedOperatorFamily

section Extension

variable {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {P M U : Subgroup H}
    (d : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set H))
    (hδ : IsUnimodularModulus U hU) (K : OpenSubgroup H)
    (hP : IsClosed (P : Set H)) (hK : IsCompact (K : Set H))
    (hPK : ∀ x : H, ∃ p : P, ∃ k : K, x = (p : H) * (k : H))
    {I : Type uI} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ j, Continuous (ν j))
    (hd : Continuous d.projection)
    (z : unramifiedCharacters ν) (A : SmoothRep.{0, u, uV} ℂ M)

/-- Evaluate the Levi-normalized extension of a compact section at an ambient point. -/
def compactExtensionEval (x : H) : CompactInductionPicture d K A →ₗ[ℂ] A where
  toFun f := eval _ _
    ((unramifiedLeviInductionCompactEquiv d hU hδ K hP hK hPK ν hν hd z A).symm f) x
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

private theorem compactExtensionEval_mul (f : CompactInductionPicture d K A)
    (p : P) (k : K) :
    compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A ((p : H) * (k : H)) f =
      (HaarModulus.closedHalfCharacter U hU P d.le_normalizer p : ℂ) •
        ((z.val.toMonoidHom (d.projection p) : ℂ) •
          A.representation (d.projection p) (compactEvalLinear d K A k f)) :=
  unramifiedLeviInductionCompactEquiv_symm_mul d hU hδ K hP hK hPK ν hν hd z A f p k

end Extension

private theorem tensorMap_preserves_coefficients
    {V W V' W' Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup Z] [Module ℂ Z]
    (R : V →ₗ[ℂ] V') (S : W →ₗ[ℂ] W')
    (C : V' ⊗[ℂ] W' →ₗ[ℂ] Z) (D : V ⊗[ℂ] W →ₗ[ℂ] Z)
    (w : V ⊗[ℂ] W) (h : ∀ f l, C (R f ⊗ₜ[ℂ] S l) = D (f ⊗ₜ[ℂ] l)) :
    C (TensorProduct.map R S w) = D w := by
  have hEq : C.comp (TensorProduct.map R S) = D := by
    apply TensorProduct.ext'
    intro f l
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul] using h f l
  exact LinearMap.congr_fun hEq w

private theorem integratedTensorMap_preserves_coefficients
    {H : Type*} [TopologicalSpace H] {K : Type*} [MeasurableSpace K]
    (dk : Measure K) (shift : K → H → H)
    {V W V' W' A D A' D' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    (R : V →ₗ[ℂ] V') (S : W →ₗ[ℂ] W')
    (C : V ⊗[ℂ] W →ₗ[ℂ] LocallyConstant H ℂ)
    (C' : V' ⊗[ℂ] W' →ₗ[ℂ] LocallyConstant H ℂ)
    (primal : H → V → A) (primal' : H → V' → A')
    (dual : K → W → D) (dual' : K → W' → D')
    (pair : D → A → ℂ) (pair' : D' → A' → ℂ)
    (evalPrimal : A → A') (evalDual : D → D')
    (hC : ∀ f l x, C (f ⊗ₜ[ℂ] l) x = ∫ k, pair (dual k l) (primal (shift k x) f) ∂dk)
    (hC' : ∀ f l x, C' (f ⊗ₜ[ℂ] l) x = ∫ k, pair' (dual' k l) (primal' (shift k x) f) ∂dk)
    (hPrimal : ∀ x f, primal' x (R f) = evalPrimal (primal x f))
    (hDual : ∀ k l, dual' k (S l) = evalDual (dual k l))
    (hPair : ∀ l v, pair' (evalDual l) (evalPrimal v) = pair l v)
    (w : V ⊗[ℂ] W) : C' (TensorProduct.map R S w) = C w := by
  refine tensorMap_preserves_coefficients R S C' C w ?_
  intro f l
  apply LocallyConstant.ext
  intro x
  refine (hC' (R f) (S l) x).trans ((integral_congr_ae ?_).trans (hC f l x).symm)
  filter_upwards [] with k
  rw [hPrimal, hDual]
  exact hPair _ _

/-- The inducing equivalences `E` of the representations and `L` of their smooth
duals, over a change `e` of the Levi subgroup, preserve the canonical pairing. -/
def PreservesPairing {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {M N : Subgroup H} (e : N ≃ₜ* M)
    (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uV} ℂ N)
    (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
    (L : (SmoothRep.pullback e A.contragredient).representation.Equiv
      B.contragredient.representation) : Prop :=
  ∀ (l : SmoothRep.pullback e A.contragredient) (v : SmoothRep.pullback e A),
    (L l).val (E v) = l.val v

/-- The linear maps `f` into `A` and `f'` into `B` are intertwined by the inducing
equivalence `E` along the linear equivalence `R` of their sources:
`f' (R v) = E (f v)` for every `v`. -/
def IntertwinesAlong {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {M N : Subgroup H} (e : N ≃ₜ* M)
    (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uV} ℂ N)
    (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
    {V V' : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    (R : V ≃ₗ[ℂ] V') (f : V →ₗ[ℂ] A) (f' : V' →ₗ[ℂ] B) : Prop :=
  ∀ v, f' (R v) = E (f v)

/-- Intertwining through a factorization: if `f' = g' ∘ T`, `T ∘ R = R₂ ∘ T₀`,
`g ∘ T₀ = f`, and `g, g'` are intertwined by `E` along `R₂`, then `f, f'` are
intertwined by `E` along `R`. -/
theorem IntertwinesAlong.of_factor {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {M N : Subgroup H} {e : N ≃ₜ* M}
    {A : SmoothRep.{0, u, uV} ℂ M} {B : SmoothRep.{0, u, uV} ℂ N}
    {E : (SmoothRep.pullback e A).representation.Equiv B.representation}
    {V V' Y Y' : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid Y'] [Module ℂ Y']
    {R₂ : Y ≃ₗ[ℂ] Y'} {g : Y →ₗ[ℂ] A} {g' : Y' →ₗ[ℂ] B}
    (h : IntertwinesAlong e A B E R₂ g g') (R : V ≃ₗ[ℂ] V') (T : V' →ₗ[ℂ] Y')
    (T₀ : V →ₗ[ℂ] Y) (f : V →ₗ[ℂ] A) (f' : V' →ₗ[ℂ] B)
    (hf' : ∀ v', f' v' = g' (T v')) (hT : ∀ v, T (R v) = R₂ (T₀ v))
    (hf : ∀ v, g (T₀ v) = f v) :
    IntertwinesAlong e A B E R f f' := fun v => by
  rw [hf' (R v), hT v, h (T₀ v), hf v]

/-- Coefficients are unchanged when the vector and dual factors are moved along
inducing equivalences that preserve the pairing, at Levi points matched by `e`. -/
theorem coefficientTensorMap_map_of_preservesPairing {H : Type u} [Group H]
    [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H] {M N : Subgroup H}
    (e : N ≃ₜ* M) (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uV} ℂ N)
    (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
    (L : (SmoothRep.pullback e A.contragredient).representation.Equiv
      B.contragredient.representation)
    (hL : PreservesPairing e A B E L)
    {V W V' W' : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    [AddCommMonoid V'] [Module ℂ V'] [AddCommMonoid W'] [Module ℂ W']
    (R : V ≃ₗ[ℂ] V') (S : W ≃ₗ[ℂ] W')
    (f : V →ₗ[ℂ] A) (g : W →ₗ[ℂ] A.contragredient)
    (f' : V' →ₗ[ℂ] B) (g' : W' →ₗ[ℂ] B.contragredient)
    (hf : IntertwinesAlong e A B E R f f')
    (hg : IntertwinesAlong e A.contragredient B.contragredient L S g g')
    (t : V ⊗[ℂ] W) (m : N) :
    coefficientTensorMap B (TensorProduct.map f' g'
        (TensorProduct.map R.toLinearMap S.toLinearMap t)) m =
      coefficientTensorMap A (TensorProduct.map f g t) (e m) := by
  refine TensorProduct.inductionOn (motive := fun t =>
      coefficientTensorMap B (TensorProduct.map f' g'
          (TensorProduct.map R.toLinearMap S.toLinearMap t)) m =
        coefficientTensorMap A (TensorProduct.map f g t) (e m))
    t (fun v l => ?_) (fun x y hx hy => ?_)
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hf v, hg l]
    have hE : B.representation m (E (f v)) =
        E ((SmoothRep.pullback e A).representation m (f v)) :=
      (LinearMap.congr_fun (E.isIntertwining' m) (f v)).symm
    change (L (g l)).val (B.representation m (E (f v))) =
      (g l).val (A.representation (e m) (f v))
    rw [hE]
    exact hL (g l) _
  · beta_reduce at hx hy ⊢
    simp only [map_add]
    erw [LinearMap.map_add, LinearMap.map_add, LocallyConstant.add_apply,
      LocallyConstant.add_apply, hx, hy]

section Reindex

open DynamicCommonLeviStructuralComparison

variable {H : Type u} [Group H] [tH : TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {P Q M N U V : Subgroup H}
    (eP : P = Q) (eU : U = V) (eM : N = M) (e : N ≃ₜ* M)
    (he : ∀ m, (e m : H) = (m : H))
    (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uV} ℂ N)
    (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
    (d : IsSemidirectDecomposition P M U) (b : IsSemidirectDecomposition Q M V)
    (d' : IsSemidirectDecomposition Q N V) (K : OpenSubgroup H)
    (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H))
    (hδ : IsUnimodularModulus U hU) (hδ' : IsUnimodularModulus V hV)
    (hP : IsClosed (P : Set H)) (hQ : IsClosed (Q : Set H)) (hK : IsCompact (K : Set H))
    (hPK : ∀ x : H, ∃ p : P, ∃ k : K, x = (p : H) * (k : H))
    (hQK : ∀ x : H, ∃ p : Q, ∃ k : K, x = (p : H) * (k : H))
    {I : Type uI} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ j, Continuous (ν j))
    {J : Type uJ} (ν' : J → (N →* ℝ≥0ˣ)) (hν' : ∀ j, Continuous (ν' j))
    (hd : Continuous d.projection) (hd' : Continuous d'.projection)

/-- The transport of compact sections along equal parabolic presentations
`P = Q`, `U = V` followed by the change of Levi coordinates along `E`, with its
domain and codomain stated as compact pictures. -/
abbrev compactEqualPairReindex :
    CompactInductionPicture d K A ≃ₗ[ℂ] CompactInductionPicture d' K B :=
  (compactPictureComparisonOfEq eP rfl eU d b K A).toLinearEquiv.trans
    (compactPictureReindex eM e he A B E b d' K)

local notation "compReindex" => compactEqualPairReindex eP eU eM e he A B E d b d' K

/-- The extension at a trivial twist commutes with the common-Levi change of coordinates. -/
theorem compactExtensionEval_equalPairReindex
    (z : unramifiedCharacters ν) (z' : unramifiedCharacters ν')
    (hz : z.val.toMonoidHom = 1) (hz' : z'.val.toMonoidHom = 1)
    (f : CompactInductionPicture d K A) (x : H) :
    compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B x (compReindex f) =
      E (compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A x f) := by
  let f' := compReindex f
  change compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B x f' = _
  have heval (k : K) := DynamicCommonLeviCompact.compactEvalLinear_equalPairReindex
    eP eU eM e he A B E d b d' K k f
  subst Q V N
  obtain rfl : e = ContinuousMulEquiv.refl M :=
    ContinuousMulEquiv.ext fun m => Subtype.ext (he m)
  obtain ⟨p, k, rfl⟩ := hPK x
  rw [compactExtensionEval_mul, compactExtensionEval_mul]
  rw [hz, hz']
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  have hfk : compactEvalLinear d' K B k f' =
      E (compactEvalLinear d K A k f) := heval k
  rw [hfk]
  let c : ℂ := HaarModulus.closedHalfCharacter U hU P d.le_normalizer p
  let v : SmoothRep.pullback (ContinuousMulEquiv.refl M) A :=
    compactEvalLinear d K A k f
  have hE : B.representation (d.projection p) (E v) =
      E (A.representation (d.projection p) v) :=
    (LinearMap.congr_fun (E.isIntertwining' (d.projection p)) v).symm
  exact (congrArg (fun w : B => c • w) hE).trans
    (E.toLinearEquiv.map_smul c (A.representation (d.projection p) v)).symm

/-- A coefficient map on compact tensors given by the compact Haar integral
of dual restriction against primal extension is invariant under the
common-Levi change of coordinates at trivial twists, when the inducing maps
preserve the canonical pairing. -/
theorem compactCoefficient_equalPairReindex {mK : MeasurableSpace K} (dk : Measure K)
    (z : unramifiedCharacters ν) (z' : unramifiedCharacters ν')
    (hz : z.val.toMonoidHom = 1) (hz' : z'.val.toMonoidHom = 1)
    (L : (SmoothRep.pullback e A.contragredient).representation.Equiv
      B.contragredient.representation)
    (hL : PreservesPairing e A B E L)
    (C : CompactInductionPicture d K A ⊗[ℂ] CompactInductionPicture d K A.contragredient →ₗ[ℂ]
      LocallyConstant H ℂ)
    (C' : CompactInductionPicture d' K B ⊗[ℂ] CompactInductionPicture d' K B.contragredient →ₗ[ℂ]
      LocallyConstant H ℂ)
    (hC : ∀ f l x, C (f ⊗ₜ[ℂ] l) x = ∫ k : K, (compactEvalLinear d K A.contragredient k l).val
      (compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A ((k : H) * x) f) ∂dk)
    (hC' : ∀ f l x, C' (f ⊗ₜ[ℂ] l) x = ∫ k : K, (compactEvalLinear d' K B.contragredient k l).val
      (compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B ((k : H) * x) f) ∂dk)
    (w : CompactInductionPicture d K A ⊗[ℂ] CompactInductionPicture d K A.contragredient) :
    C' (TensorProduct.map (compReindex).toLinearMap
      (compactEqualPairReindex eP eU eM e he A.contragredient B.contragredient L d b d'
        K).toLinearMap
        w) = C w :=
  integratedTensorMap_preserves_coefficients dk (fun k x => (k : H) * x) _ _ C C'
    (fun x f => compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A x f)
    (fun x f => compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B x f)
    (fun k l => compactEvalLinear d K A.contragredient k l)
    (fun k l => compactEvalLinear d' K B.contragredient k l)
    (fun l v => l.val v) (fun l v => l.val v) (fun v => E v) (fun l => L l) hC hC'
    (fun x f => compactExtensionEval_equalPairReindex eP eU eM e he A B E d b d' K hU hV hδ hδ'
      hP hQ hK hPK hQK ν hν ν' hν' hd hd' z z' hz hz' f x)
    (fun k l => DynamicCommonLeviCompact.compactEvalLinear_equalPairReindex eP eU eM e he
      A.contragredient B.contragredient L d b d' K k l)
    hL w

/-- The coefficient-map form of `compactCoefficient_equalPairReindex`. -/
theorem compactCoefficient_equalPairReindex_comp {mK : MeasurableSpace K} (dk : Measure K)
    (z : unramifiedCharacters ν) (z' : unramifiedCharacters ν')
    (hz : z.val.toMonoidHom = 1) (hz' : z'.val.toMonoidHom = 1)
    (L : (SmoothRep.pullback e A.contragredient).representation.Equiv
      B.contragredient.representation)
    (hL : PreservesPairing e A B E L)
    (C : CompactInductionPicture d K A ⊗[ℂ] CompactInductionPicture d K A.contragredient →ₗ[ℂ]
      LocallyConstant H ℂ)
    (C' : CompactInductionPicture d' K B ⊗[ℂ] CompactInductionPicture d' K B.contragredient →ₗ[ℂ]
      LocallyConstant H ℂ)
    (hC : ∀ f l x, C (f ⊗ₜ[ℂ] l) x = ∫ k : K, (compactEvalLinear d K A.contragredient k l).val
      (compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A ((k : H) * x) f) ∂dk)
    (hC' : ∀ f l x, C' (f ⊗ₜ[ℂ] l) x = ∫ k : K, (compactEvalLinear d' K B.contragredient k l).val
      (compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B ((k : H) * x) f) ∂dk) :
    C'.comp (TensorProduct.map (compReindex).toLinearMap
      (compactEqualPairReindex eP eU eM e he A.contragredient B.contragredient L d b d'
        K).toLinearMap) =
      C :=
  LinearMap.ext fun w => compactCoefficient_equalPairReindex eP eU eM e he A B E d b d' K
    hU hV hδ hδ' hP hQ hK hPK hQK ν hν ν' hν' hd hd' dk z z' hz hz' L hL C C' hC hC' w

/-- `compactExtensionEval_equalPairReindex` as an intertwining along the transport. -/
theorem compactExtensionEval_intertwinesAlong
    (z : unramifiedCharacters ν) (z' : unramifiedCharacters ν')
    (hz : z.val.toMonoidHom = 1) (hz' : z'.val.toMonoidHom = 1) (x : H) :
    IntertwinesAlong e A B E compReindex
      (compactExtensionEval d hU hδ K hP hK hPK ν hν hd z A x)
      (compactExtensionEval d' hV hδ' K hQ hK hQK ν' hν' hd' z' B x) := fun f =>
  compactExtensionEval_equalPairReindex eP eU eM e he A B E d b d' K hU hV hδ hδ'
    hP hQ hK hPK hQK ν hν ν' hν' hd hd' z z' hz hz' f x

/-- Evaluation of compact sections at a point of `K` is intertwined by `E` along the
transport. -/
theorem compactEvalLinear_intertwinesAlong (k : K) :
    IntertwinesAlong e A B E compReindex (compactEvalLinear d K A k)
      (compactEvalLinear d' K B k) := fun f =>
  DynamicCommonLeviCompact.compactEvalLinear_equalPairReindex eP eU eM e he A B E d b d' K k f

end Reindex

section Coefficient

open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviV3

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  centralizerClosedImmersion centralizerAffine dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel parabolicLocallyCompact radicalLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hψK : ∀ x : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (z : unramifiedCharacters (normCharacters χ))

local notation "d₀" => commonDecomposition χ ψ hψ
local notation "hU₀" => radical_isClosed ψ
local notation "hδ₀" => DynamicOppositeCanonicalScalar.radical_unimodular ψ hG
local notation "Az" => twistObject χ z A
local notation "E₀" => compactEquiv χ hG K hK ψ hψ hψK z A
local notation "E₁" => dualCompactEquiv χ hG K hK ψ hψ hψK A z
local notation "Ct" => compactTensorEquiv χ hG K hK ψ hψ hψK A z

/-- Evaluation of a compact section extended to the twisted
Levi-normalized induced representation. -/
abbrev dynamicCompactExtensionEval (x : rationalPoints G) :
    CompactInductionPicture d₀ K A →ₗ[ℂ] A :=
  compactExtensionEval d₀ hU₀ hδ₀ K (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
    hK hψK (leviNormCharacters χ)
    (fun j => (DynamicOppositeCanonicalScalar.normCharacters_continuous χ j).comp
      (parameterHomeomorph χ).symm.continuous)
    (commonProjection_continuous χ ψ hψ) (parameterTransport χ z) A x

/-- The Levi-normalized coefficient map on the fixed compact tensor. -/
abbrev compactFiberCoefficient (hA : (Az).IsAdmissible) :
    compactFiber χ K ψ hψ A →ₗ[ℂ] LocallyConstant (rationalPoints G) ℂ :=
  (CompactInduction.leviCoefficientMap d₀ hU₀ Az K hδ₀ hK
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
    (commonProjection_continuous χ ψ hψ) (iwasawa_sets K ψ hψK)
    (ambient_modularCharacter hG) (common_modularCharacter χ hG ψ hψ) hA).comp
    (Ct).symm.toLinearMap

set_option maxHeartbeats 2800000 in
/-- On a pure compact tensor the Levi-normalized coefficient is the compact
Haar integral of dual restriction against primal extension. -/
theorem compactFiberCoefficient_tmul (hA : (Az).IsAdmissible)
    (f : CompactInductionPicture d₀ K A) (l : CompactInductionPicture d₀ K A.contragredient)
    (x : rationalPoints G) :
    compactFiberCoefficient χ ψ hψ hG K hK hψK A z hA (f ⊗ₜ[ℂ] l) x =
    ∫ k : K, (compactEvalLinear d₀ K A.contragredient k l).val
      (dynamicCompactExtensionEval χ ψ hψ hG K hK hψK A z ((k : rationalPoints G) * x) f)
      ∂CompactInduction.measure K hK := by
  let := quotientCompact K hK ψ hψK
  let f₀ := (E₀).symm f
  let l₀ := (E₁).symm l
  have hCt : (Ct).symm (f ⊗ₜ[ℂ] l) = tensorEquiv χ hG K hK ψ hψ hψK A z
      (f₀ ⊗ₜ[ℂ] l₀) := by
    apply (Ct).injective
    rw [LinearEquiv.apply_symm_apply, compactTensorEquiv_tmul]
    exact congrArg₂ (TensorProduct.tmul ℂ) ((E₀).apply_symm_apply f).symm
      ((E₁).apply_symm_apply l).symm
  simp only [compactFiberCoefficient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hCt]
  have h := CompactInduction.leviCoefficientMap_tmul d₀ hU₀ Az K hδ₀ hK
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
    (commonProjection_continuous χ ψ hψ) (iwasawa_sets K ψ hψK)
    (ambient_modularCharacter hG) (common_modularCharacter χ hG ψ hψ) hA f₀ l₀ x
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [] with k
  have hl := congrArg (compactEvalLinear d₀ K A.contragredient k)
    ((E₁).apply_symm_apply l)
  rw [← hl]
  rfl

section CoefficientReindex

set_option hygiene false

variable (ξ φ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (hφ : Dynamic.centralizer φ = Dynamic.centralizer ξ)
  (eP : parabolic ψ = parabolic φ) (eU : radical ψ = radical φ)
  (hφK : ∀ x : rationalPoints G, ∃ p : parabolic φ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (B : SmoothRep.{0, u, uV} ℂ (levi ξ)) (z' : unramifiedCharacters (normCharacters ξ))

local notation "e" => leviChange ξ χ hξ.symm
local notation "hM" => congrArg (fun L : SubgroupFunctor G =>
  L.carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) hξ
local notation "he" => leviChange_apply_coe ξ χ hξ.symm
local notation "d₁" => commonDecomposition ξ φ hφ
local notation "b₀" => commonDecomposition χ φ (hφ.trans hξ)
local notation "hν" χ:max => fun j => (DynamicOppositeCanonicalScalar.normCharacters_continuous χ j).comp
  (parameterHomeomorph χ).symm.continuous

variable (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
  (L : (SmoothRep.pullback e A.contragredient).representation.Equiv B.contragredient.representation)

-- The primal transport of compact sections: the comparison of equal parabolic
-- presentations followed by the common-Levi reindexing along `E`.
local notation "comp" => compactPictureEqualPairReindex χ ξ hξ K A B E ψ φ hψ (hφ.trans hξ) eP eU
-- The dual transport of compact sections along `L`.
local notation "compDual" => compactPictureEqualPairReindex χ ξ hξ K A.contragredient
  B.contragredient L ψ φ hψ (hφ.trans hξ) eP eU

local notation "Core" => compactCoefficient_equalPairReindex_comp (H := rationalPoints G)
    (tH := dynamicOppositeStandardIntertwiningTopologicalSpace)
    (P := parabolic ψ) (Q := parabolic φ) (M := levi χ) (N := levi ξ) (U := radical ψ)
    (V := radical φ) eP eU hM e he A B E d₀ b₀ d₁ K
    hU₀ (radical_isClosed φ) hδ₀ (DynamicOppositeCanonicalScalar.radical_unimodular φ hG)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed φ) hK hψK hφK
    (leviNormCharacters χ) (hν χ) (leviNormCharacters ξ) (hν ξ)
    (commonProjection_continuous χ ψ hψ) (commonProjection_continuous ξ φ hφ)
    (CompactInduction.measure K hK) (parameterTransport χ z) (parameterTransport ξ z') hz hz'
    L hL _ _ (compactFiberCoefficient_tmul χ ψ hψ hG K hK hψK A z hA)
    (compactFiberCoefficient_tmul ξ φ hφ hG K hK hφK B z' hB)

set_option maxHeartbeats 200000 in
/-- The Levi-normalized coefficient of the compact tensor is invariant under
equal parabolic presentations and a change of Levi coordinates at trivial
twists, when the inducing maps of the representations and of their smooth duals
preserve the canonical pairing. -/
theorem compactFiberCoefficient_equalPairReindex
    (hz : (parameterTransport χ z).val.toMonoidHom = 1)
    (hz' : (parameterTransport ξ z').val.toMonoidHom = 1)
    (hA : (Az).IsAdmissible) (hB : (twistObject ξ z' B).IsAdmissible)
    (hL : PreservesPairing e A B E L) :
    (compactFiberCoefficient ξ φ hφ hG K hK hφK B z' hB).comp
      (TensorProduct.map (comp).toLinearMap (compDual).toLinearMap) =
    compactFiberCoefficient χ ψ hψ hG K hK hψK A z hA :=
  Core

local notation "ExtCore" => compactExtensionEval_intertwinesAlong (H := rationalPoints G)
    (tH := dynamicOppositeStandardIntertwiningTopologicalSpace)
    (P := parabolic ψ) (Q := parabolic φ) (M := levi χ) (N := levi ξ) (U := radical ψ)
    (V := radical φ) eP eU hM e he A B E d₀ b₀ d₁ K
    hU₀ (radical_isClosed φ) hδ₀ (DynamicOppositeCanonicalScalar.radical_unimodular φ hG)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed φ) hK hψK hφK
    (leviNormCharacters χ) (hν χ) (leviNormCharacters ξ) (hν ξ)
    (commonProjection_continuous χ ψ hψ) (commonProjection_continuous ξ φ hφ)
    (parameterTransport χ z) (parameterTransport ξ z') hz hz'

/-- At trivial twists the extension of a compact section, evaluated at an
ambient point, is intertwined by `E` along the primal transport `comp`. -/
theorem dynamicCompactExtensionEval_intertwinesAlong
    (hz : (parameterTransport χ z).val.toMonoidHom = 1)
    (hz' : (parameterTransport ξ z').val.toMonoidHom = 1) (x : rationalPoints G) :
    IntertwinesAlong e A B E comp
      (dynamicCompactExtensionEval χ ψ hψ hG K hK hψK A z x)
      (dynamicCompactExtensionEval ξ φ hφ hG K hK hφK B z' x) :=
  ExtCore x

/-- Evaluation of compact sections at a point of `K` is intertwined by `E` along
the primal transport `comp`. -/
theorem dynamicCompactEvalLinear_intertwinesAlong (k : K) :
    IntertwinesAlong e A B E comp (compactEvalLinear d₀ K A k)
      (compactEvalLinear d₁ K B k) :=
  compactEvalLinear_intertwinesAlong (H := rationalPoints G)
    (tH := dynamicOppositeStandardIntertwiningTopologicalSpace)
    (P := parabolic ψ) (Q := parabolic φ) (M := levi χ) (N := levi ξ) (U := radical ψ)
    (V := radical φ) eP eU hM e he A B E d₀ b₀ d₁ K k

end CoefficientReindex

end Coefficient

end Langlands.Plancherel
