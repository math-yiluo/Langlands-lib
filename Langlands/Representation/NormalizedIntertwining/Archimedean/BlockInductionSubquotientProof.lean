import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockInductionSubquotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockInductionSubquotientCompact
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation
import Langlands.Representation.KFiniteDual

/-! # Exactness of archimedean block induction in one coordinate -/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor BlockInductionSubquotient
  BlockInductionExactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

namespace BlockInductionExactness

section Splitting

variable {K V E : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K E}

private theorem compactSection (hρ : IsSemisimpleModule ℂ[K] ρ.asModule)
    (a : V →ₗ[ℂ] E) (ha : ∀ k v, a (ρ k v) = σ k (a v)) (hs : Function.Surjective a) :
    ∃ b : E →ₗ[ℂ] V, (∀ k w, b (σ k w) = ρ k (b w)) ∧ ∀ w, a (b w) = w := by
  let aM := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
    (a.intertwiningMap_of_isIntertwiningMap ρ σ ha)
  have hsurj : Function.Surjective aM := hs
  have : IsSemisimpleModule ℂ[K] σ.asModule := IsSemisimpleModule.of_surjective aM hsurj
  obtain ⟨bM, hbM⟩ := IsSemisimpleModule.lifting_property aM hsurj
    (LinearMap.id : σ.asModule →ₗ[ℂ[K]] σ.asModule)
  let b := (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm bM
  refine ⟨b.toLinearMap, b.isIntertwining, fun w => ?_⟩
  exact LinearMap.congr_fun hbM w

private theorem semisimple_restricted (hρ : IsSemisimpleModule ℂ[K] ρ.asModule)
    (W : Submodule ℂ V) (hW : ∀ k v, v ∈ W → ρ k v ∈ W) :
    IsSemisimpleModule ℂ[K] (ρ.subrepresentation W hW).asModule := by
  let i := Representation.IntertwiningMap.equivLinearMapAsModule (ρ.subrepresentation W hW) ρ
    (W.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl)
  exact IsSemisimpleModule.of_injective i W.injective_subtype

private def subquotientProjection (W U : Submodule ℂ V) : W →ₗ[ℂ] Subquotient W U :=
  (U.comap W.subtype).mkQ

private theorem subquotientProjection_surjective (W U : Submodule ℂ V) :
    Function.Surjective (subquotientProjection W U) :=
  (U.comap W.subtype).mkQ_surjective

private theorem subquotientProjection_rep (W U : Submodule ℂ V)
    (hW : ∀ k v, v ∈ W → ρ k v ∈ W) (hU : ∀ k v, v ∈ U → ρ k v ∈ U)
    (k : K) (w : W) :
    subquotientProjection W U (ρ.subrepresentation W hW k w) =
      subquotientRep ρ hW hU k (subquotientProjection W U w) :=
  rfl

private theorem subquotientProjection_lie {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (W U : Submodule ℂ V)
    (hW : ∀ X v, v ∈ W → π X v ∈ W) (hU : ∀ X v, v ∈ U → π X v ∈ U)
    (X : L) (w : W) :
    subquotientProjection W U ⟨π X w, hW X w w.2⟩ =
      subquotientLie π hW hU X (subquotientProjection W U w) :=
  rfl

private theorem subquotientProjection_eq_iff (W U : Submodule ℂ V) (x y : W) :
    subquotientProjection W U x = subquotientProjection W U y ↔ x.val - y.val ∈ U :=
  Submodule.Quotient.eq (U.comap W.subtype)

private theorem subquotientProjection_eq_zero_iff (W U : Submodule ℂ V) (x : W) :
    subquotientProjection W U x = 0 ↔ x.val ∈ U :=
  Submodule.Quotient.mk_eq_zero (U.comap W.subtype)

private theorem compactSubquotientLifts (W U : Submodule ℂ V)
    (hW : ∀ k v, v ∈ W → ρ k v ∈ W) (hU : ∀ k v, v ∈ U → ρ k v ∈ U)
    (hρ : IsSemisimpleModule ℂ[K] ρ.asModule) (hσ : IsSemisimpleModule ℂ[K] σ.asModule)
    (a : E →ₗ[ℂ] Subquotient W U)
    (ha : ∀ k v, a (σ k v) = subquotientRep ρ hW hU k (a v)) (hs : Function.Surjective a) :
    ∃ (l : E →ₗ[ℂ] W) (m : W →ₗ[ℂ] E),
      (∀ k v, l (σ k v) = ρ.subrepresentation W hW k (l v)) ∧
      (∀ k w, m (ρ.subrepresentation W hW k w) = σ k (m w)) ∧
      (∀ v, subquotientProjection W U (l v) = a v) ∧
      (∀ w, a (m w) = subquotientProjection W U w) := by
  let p := subquotientProjection W U
  obtain ⟨d, hdK, hd⟩ := compactSection (semisimple_restricted hρ W hW) p
    (subquotientProjection_rep W U hW hU) (subquotientProjection_surjective W U)
  obtain ⟨e, heK, he⟩ := compactSection hσ a ha hs
  refine ⟨d.comp a, e.comp p, ?_, ?_, fun v => hd (a v), fun w => he (p w)⟩
  · intro k v
    simp only [LinearMap.comp_apply, ha, hdK]
  · intro k w
    simp only [LinearMap.comp_apply, subquotientProjection_rep (ρ := ρ) W U hW hU, heK, p]

end Splitting

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local notation "G" => Langlands.GeneralLinear
local notation "K" => unitaryCompact
local notation:max "R" n:max => Whittaker.rightTranslation ℂ (G n F)
local notation:max "dR" n:max => rightDerivative (matrixModel F n)

private theorem blockSemisimple {n : ℕ} [CompactSpace (Matrix.unitaryGroup (Fin n) F)]
    (b : Block F n) : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) F] b.gkRep.asModule :=
  KFiniteDual.isSemisimpleModule (kFiniteRep_isFiniteVector b.space fun k _ v => b.translate k v)
    (kFiniteRep_continuous b.space b.smooth fun k _ v => b.translate k v)

private abbrev blockSpaces (A : Blocks F B) : Coefficients F B := fun i => (A i).KFinite

private theorem blockSpaces_update (A : Blocks F B) (j : Fin B.length) (b : Block F (B.size j)) :
    blockSpaces (Function.update A j b) = Function.update (blockSpaces A) j b.KFinite := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [blockSpaces, Function.update_self]
  · simp only [blockSpaces, Function.update_of_ne h]

variable {A : Blocks F B} {s : Fin B.length → ℂ} {j : Fin B.length}

private theorem inducedLie_real_apply (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite A s) :
    ((inducedLie A s (1 ⊗ₜ[ℝ] X) f : inducedKFinite A s) : G N F → ℂ) = dR N X f :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ X f

private theorem blockLie_real_apply {n : ℕ} {b : Block F n} (X : Matrix (Fin n) (Fin n) F)
    (f : b.KFinite) :
    ((b.gkLie (1 ⊗ₜ[ℝ] X) f : b.KFinite) : G n F → ℂ) = dR n X f :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ X f

private theorem coordinateSpaces_le (W : Submodule ℂ (A j).KFinite) :
    ∀ i, coordinateSpaces A j W i ≤ blockSpaces A i := by
  intro i
  by_cases h : i = j
  · subst i
    rw [coordinateSpaces, Function.update_self]
    rintro _ ⟨w, _, rfl⟩
    exact w.2
  · rw [coordinateSpaces, Function.update_of_ne h]

private theorem coordinateSpaces_mono {U W : Submodule ℂ (A j).KFinite} (h : U ≤ W) :
    ∀ i, coordinateSpaces A j U i ≤ coordinateSpaces A j W i := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [coordinateSpaces, Function.update_self] using Submodule.map_mono h
  · rw [coordinateSpaces, Function.update_of_ne hi, coordinateSpaces, Function.update_of_ne hi]

private theorem coordinateSpaces_derivativeStable {W : Submodule ℂ (A j).KFinite}
    (hW : IsGKSubmodule (A j).gkRep (A j).gkLie W) :
    DerivativeStable (coordinateSpaces A j W) := by
  intro i X v hv
  by_cases hi : i = j
  · subst i
    rw [coordinateSpaces, Function.update_self] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨(A j).gkLie (1 ⊗ₜ[ℝ] X) w, hW.2 _ w hw, ?_⟩
    exact blockLie_real_apply X w
  · rw [coordinateSpaces, Function.update_of_ne hi] at hv ⊢
    exact blockKFinite_derivativeStable A i X v hv

private theorem smooth_coordinateSpaces (W : Submodule ℂ (A j).KFinite) (i : Fin B.length)
    (v : G (B.size i) F → ℂ) (hv : v ∈ coordinateSpaces A j W i) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v :=
  (A i).smooth v (coordinateSpaces_le W i hv).1

private theorem compactSections_of_mem_inducedCoordinate {W : Submodule ℂ (A j).KFinite}
    {f : inducedKFinite A s} (hf : f ∈ inducedCoordinate A s j W) :
    CompactSections s (coordinateSpaces A j W) (f : G N F → ℂ) :=
  ⟨f.2.1.1, (f.2.1.2 []).1, f.2.2, mem_inducedCoordinate.mp hf⟩

private theorem stable_inducedCoordinate {W : Submodule ℂ (A j).KFinite}
    (hW : IsGKSubmodule (A j).gkRep (A j).gkLie W) :
    IsGKSubmodule (inducedRep A s) (inducedLie A s) (inducedCoordinate A s j W) := by
  constructor
  · intro k f hf
    exact mem_inducedCoordinate.mpr
      ((compactSections_of_mem_inducedCoordinate hf).rightTranslation ⟨Unitary.toUnits k, k.2⟩).slice_mem
  · intro X f hf
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, LinearMap.smul_apply]
      apply Submodule.smul_mem
      apply mem_inducedCoordinate.mpr
      rw [inducedLie_real_apply]
      exact ((compactSections_of_mem_inducedCoordinate hf).rightDerivative
        (smooth_coordinateSpaces W) (coordinateSpaces_derivativeStable hW) X).slice_mem
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact (inducedCoordinate A s j W).add_mem hX hY

section CoordinateAlgebra

private abbrev replaceCoefficient (A : Blocks F B) (j : Fin B.length)
    (C : Submodule ℂ (G (B.size j) F → ℂ)) : Coefficients F B :=
  Function.update (blockSpaces A) j C

private theorem replaceCoefficient_self :
    replaceCoefficient A j (A j).KFinite = blockSpaces A := by
  rw [replaceCoefficient, Function.update_eq_self]

variable {C D E : Submodule ℂ (G (B.size j) F → ℂ)}
  {L M : Module.End ℂ (G (B.size j) F → ℂ)}
  {φ : B.Levi F → ℂ}

private theorem tensorCoordinate_apply {S : Coefficients F B} (hφ : φ ∈ leviSpan S) :
    tensorOp (coordinateOperator j L) φ = coordApply j L φ := by
  refine leviSpan_induction (p := fun ψ => tensorOp (coordinateOperator j L) ψ = coordApply j L ψ)
    (fun w _ => ?_) (by simp) (fun ψ χ hψ hχ => ?_) (fun a ψ hψ => ?_) hφ
  · rw [tensorOp_prodFun, coordApply_prodFun]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp only [coordinateOperator, Function.update_self]
    · simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply]
  · rw [map_add, map_add, hψ, hχ]
  · rw [map_smul, map_smul, hψ]

private theorem coordApply_comp_apply :
    coordApply j L (coordApply j M φ) = coordApply j (L.comp M) φ := by
  funext m
  simp only [coordApply_apply, Function.update_self, LinearMap.comp_apply, Function.update_idem]

private theorem coordApply_id_apply : coordApply j LinearMap.id φ = φ := by
  funext m
  simp only [coordApply_apply, LinearMap.id_apply, Function.update_eq_self]

private theorem coordApply_sub_apply :
    coordApply j (L - M) φ = coordApply j L φ - coordApply j M φ := rfl

private theorem tensorCoordinate_mem (hL : ∀ v ∈ C, L v ∈ D)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    tensorOp (coordinateOperator j L) φ ∈ leviSpan (replaceCoefficient A j D) := by
  apply tensorOp_mem _ hφ
  intro i v hv
  by_cases hi : i = j
  · subst i
    simpa only [coordinateOperator, replaceCoefficient, Function.update_self] using
      hL v (by simpa only [replaceCoefficient, Function.update_self] using hv)
  · simpa only [coordinateOperator, replaceCoefficient, Function.update_of_ne hi,
      LinearMap.id_apply] using hv

private theorem tensorCoordinate_translate (hL : ∀ k ∈ K F (B.size j), ∀ v ∈ C,
    L (R (B.size j) k v) = R (B.size j) k (L v))
    {q : B.Levi F} (hq : q ∈ leviCompact F B)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    tensorOp (coordinateOperator j L) (fun m => φ (m * q)) =
      fun m => tensorOp (coordinateOperator j L) φ (m * q) := by
  apply tensorOp_translate q _ hφ
  intro i v hv
  by_cases hi : i = j
  · subst i
    simp only [coordinateOperator, Function.update_self]
    exact hL (q j) (hq j (Set.mem_univ _)) v
      (by simpa only [replaceCoefficient, Function.update_self] using hv)
  · simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply]

private theorem tensorCoordinate_sub_mem (hL : ∀ v ∈ C, L v - M v ∈ D)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    tensorOp (coordinateOperator j L) φ - tensorOp (coordinateOperator j M) φ ∈
      leviSpan (replaceCoefficient A j D) := by
  have hd := tensorCoordinate_mem (L := L - M) hL hφ
  rwa [tensorCoordinate_apply hφ, coordApply_sub_apply,
    ← tensorCoordinate_apply (L := L) hφ, ← tensorCoordinate_apply (L := M) hφ] at hd

private theorem tensorCoordinate_id_sub_comp_mem (hL : ∀ v ∈ C, L v ∈ D)
    (hML : ∀ v ∈ C, v - M (L v) ∈ E) (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    φ - tensorOp (coordinateOperator j M) (tensorOp (coordinateOperator j L) φ) ∈
      leviSpan (replaceCoefficient A j E) := by
  have hLφ := tensorCoordinate_mem hL hφ
  have hd := tensorCoordinate_sub_mem (L := LinearMap.id) (M := M.comp L) hML hφ
  rw [tensorCoordinate_apply (S := replaceCoefficient A j C) hφ, coordApply_id_apply,
    tensorCoordinate_apply hφ] at hd
  rw [tensorCoordinate_apply hLφ, tensorCoordinate_apply hφ, coordApply_comp_apply]
  exact hd

private theorem tensorCoordinate_zero (hL : ∀ v ∈ C, L v = 0)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    tensorOp (coordinateOperator j L) φ = 0 := by
  have he : tensorOp (coordinateOperator j L) φ = tensorOp (coordinateOperator j 0) φ := by
    apply tensorOp_eq_of_eqOn _ hφ
    intro i v hv
    by_cases hi : i = j
    · subst i
      simpa only [coordinateOperator, Function.update_self, LinearMap.zero_apply] using
        hL v (by simpa only [replaceCoefficient, Function.update_self] using hv)
    · simp only [coordinateOperator, Function.update_of_ne hi]
  rw [he, tensorCoordinate_apply hφ]
  rfl

private theorem tensorCoordinate_comp_id (hML : ∀ v ∈ C, M (L v) = v)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    tensorOp (coordinateOperator j M) (tensorOp (coordinateOperator j L) φ) = φ := by
  apply tensorOp_tensorOp_of_leftInverse _ hφ
  intro i v hv
  by_cases hi : i = j
  · subst i
    simpa only [coordinateOperator, Function.update_self] using
      hML v (by simpa only [replaceCoefficient, Function.update_self] using hv)
  · simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply]

private theorem blockSpace_derivativeError
    (hL : ∀ v ∈ C, L v ∈ D)
    (hC : DerivativeStable (replaceCoefficient A j C))
    (hcomm : ∀ (X : Matrix (Fin (B.size j)) (Fin (B.size j)) F) (v : G (B.size j) F → ℂ),
      v ∈ C → dR (B.size j) X v ∈ C →
      L (dR (B.size j) X v) - dR (B.size j) X (L v) ∈ E) :
    DerivativeError (tensorOp (coordinateOperator j L)) (replaceCoefficient A j C)
      (replaceCoefficient A j D) (replaceCoefficient A j E) := by
  intro Z P Q hP hQ i ψ hψ
  by_cases hi : i = j
  · subst i
    have hp : ∀ v ∈ C, P j v ∈ C := by
      intro v hv
      have hv' : v ∈ replaceCoefficient A j C j := by simpa [replaceCoefficient]
      rw [hP j v hv']
      simpa only [replaceCoefficient, Function.update_self] using hC j _ v hv'
    have hPψ := tensorCoordinate_mem (L := P j) hp hψ
    have hd := tensorCoordinate_sub_mem
      (L := L.comp (P j)) (M := (Q j).comp L) (D := E) (fun v hv => ?_) hψ
    · rw [tensorCoordinate_apply hψ, tensorCoordinate_apply hψ,
        ← coordApply_comp_apply, ← coordApply_comp_apply] at hd
      rw [← tensorCoordinate_apply (L := P j) hψ, tensorCoordinate_apply (L := L) hPψ,
        tensorCoordinate_apply (L := P j) hψ, tensorCoordinate_apply (L := L) hψ]
      exact hd
    · have hv' : v ∈ replaceCoefficient A j C j := by simpa [replaceCoefficient]
      have hLv : L v ∈ replaceCoefficient A j D j := by
        simpa only [replaceCoefficient, Function.update_self] using hL v hv
      simpa only [LinearMap.comp_apply, hP j v hv', hQ j (L v) hLv] using
        hcomm (diagBlock B Z j) v hv (by rw [← hP j v hv']; exact hp v hv)
  · have h := tensorOp_coordApply (L := coordinateOperator j L) i
      (D := P i) (D' := Q i) (fun v hv => ?_) hψ
    · rw [h, sub_self]
      exact (leviSpan _).zero_mem
    · have hv' : v ∈ replaceCoefficient A j D i := by
        simpa only [replaceCoefficient, Function.update_of_ne hi] using hv
      simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply,
        hP i v hv, hQ i v hv']

end CoordinateAlgebra

section CoordinateTransfer

variable {C D : Submodule ℂ (G (B.size j) F → ℂ)}

private structure CoordinateTransfer (j : Fin B.length)
    (C D : Submodule ℂ (G (B.size j) F → ℂ)) where
  coefficientMap : Module.End ℂ (G (B.size j) F → ℂ)
  mem : ∀ v ∈ C, coefficientMap v ∈ D
  translate : ∀ k ∈ K F (B.size j), ∀ v ∈ C,
    coefficientMap (R (B.size j) k v) = R (B.size j) k (coefficientMap v)

private abbrev CoordinateTransfer.tensor (T : CoordinateTransfer j C D) :
    Module.End ℂ (B.Levi F → ℂ) :=
  tensorOp (coordinateOperator j T.coefficientMap)

private theorem CoordinateTransfer.tensor_translate (T : CoordinateTransfer j C D)
    {q : B.Levi F} (hq : q ∈ leviCompact F B) (φ : B.Levi F → ℂ)
    (hφ : φ ∈ leviSpan (replaceCoefficient A j C)) :
    T.tensor (fun m => φ (m * q)) = fun m => T.tensor φ (m * q) :=
  tensorCoordinate_translate T.translate hq hφ

private theorem CoordinateTransfer.conditions (T : CoordinateTransfer j C D)
    (κ : CompactFactor F N) {A' : Blocks F B} {f : G N F → ℂ}
    (hD : ∀ i, replaceCoefficient A j D i ≤ blockSpaces A' i)
    (hf : CompactSections s (replaceCoefficient A j C) f) :
    CompactSections s (replaceCoefficient A j D) (compactTransfer κ s T.tensor f) :=
  compactTransfer_conditions κ T.tensor_translate hf
    (fun i v hv => (A' i).smooth v (hD i hv).1) (fun _ hφ => tensorCoordinate_mem T.mem hφ)

private def CoordinateTransfer.toInduced (T : CoordinateTransfer j C D)
    (κ : CompactFactor F N) {A' : Blocks F B}
    (hD : ∀ i, replaceCoefficient A j D i ≤ blockSpaces A' i)
    (hDd : DerivativeStable (replaceCoefficient A j D))
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ι : V →ₗ[ℂ] (G N F → ℂ))
    (hι : ∀ f, CompactSections s (replaceCoefficient A j C) (ι f)) :
    V →ₗ[ℂ] inducedKFinite A' s :=
  ((compactTransfer κ s T.tensor).comp ι).codRestrict (inducedKFinite A' s)
    fun f => (T.conditions κ hD (hι f)).mem_inducedKFinite κ hD hDd

private theorem exists_coordinateTransfer {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (B.size j)) F) V}
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin (B.size j)) F) E}
    (ι : V →ₗ[ℂ] (G (B.size j) F → ℂ)) (η : E →ₗ[ℂ] (G (B.size j) F → ℂ))
    (hinj : Function.Injective ι) (hC : LinearMap.range ι = C) (hD : LinearMap.range η = D)
    (hι : ∀ k v, ι (ρ k v) = R (B.size j) (Unitary.toUnits k) (ι v))
    (hη : ∀ k v, η (σ k v) = R (B.size j) (Unitary.toUnits k) (η v))
    (a : V →ₗ[ℂ] E) (ha : ∀ k v, a (ρ k v) = σ k (a v)) :
    ∃ T : CoordinateTransfer j C D, ∀ v, T.coefficientMap (ι v) = η (a v) := by
  let e := LinearEquiv.ofInjective ι hinj
  let L := extendLinear (LinearMap.range ι) (η.comp (a.comp e.symm.toLinearMap))
  have hL (v : V) : L (ι v) = η (a v) := by
    change extendLinear (LinearMap.range ι) (η.comp (a.comp e.symm.toLinearMap)) (e v) = η (a v)
    rw [extendLinear_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine ⟨⟨L, ?_, ?_⟩, hL⟩
  · rw [← hC, ← hD]
    rintro _ ⟨v, rfl⟩
    exact ⟨a v, (hL v).symm⟩
  · rw [← hC]
    rintro k hk _ ⟨v, rfl⟩
    let k' := compactToUnitary (⟨k, hk⟩ : K F (B.size j))
    have hk' : Unitary.toUnits k' = k := toUnits_compactToUnitary ⟨k, hk⟩
    rw [← hk', ← hι, hL, ha, hη, hL]

private theorem exists_blockTransfer {b c : Block F (B.size j)}
    (a : b.KFinite →ₗ[ℂ] c.KFinite) (ha : ∀ k v, a (b.gkRep k v) = c.gkRep k (a v)) :
    ∃ T : CoordinateTransfer j b.KFinite c.KFinite,
      ∀ v : b.KFinite, T.coefficientMap v = (a v : G (B.size j) F → ℂ) :=
  exists_coordinateTransfer b.KFinite.subtype c.KFinite.subtype b.KFinite.injective_subtype
    (Submodule.range_subtype _) (Submodule.range_subtype _) (fun _ _ => rfl) (fun _ _ => rfl) a ha

private theorem originalSections (f : inducedKFinite A s) :
    CompactSections s (replaceCoefficient A j (A j).KFinite) (f : G N F → ℂ) := by
  rw [replaceCoefficient_self]
  exact compactSections_of_mem_inducedKFinite f.2

private theorem updatedSections {b : Block F (B.size j)}
    (f : inducedKFinite (Function.update A j b) s) :
    CompactSections s (replaceCoefficient A j b.KFinite) (f : G N F → ℂ) := by
  rw [replaceCoefficient, ← blockSpaces_update]
  exact compactSections_of_mem_inducedKFinite f.2

private theorem induced_eq_of_compact_slices {f g : inducedKFinite A s}
    (h : ∀ k : K F N, slice B s (f : G N F → ℂ) k.val = slice B s (g : G N F → ℂ) k.val) :
    f = g :=
  compactRestriction_injective s (funext h)

private theorem slice_zero (g : G N F) : slice B s (0 : G N F → ℂ) g = 0 :=
  map_zero (sliceLinear s g)

private theorem slice_sub (f g : G N F → ℂ) (x : G N F) :
    slice B s (f - g) x = slice B s f x - slice B s g x :=
  map_sub (sliceLinear s x) f g

end CoordinateTransfer

private theorem kernelFor (κ : ∀ n : ℕ, CompactFactor F n)
    (hcompact : ∀ n : ℕ, CompactSpace (Matrix.unitaryGroup (Fin n) F)) :
    BlockInductionKernelFor F := by
  intro N B A s j
  refine ⟨fun _ hW => stable_inducedCoordinate hW, ?_⟩
  intro b a ha has
  obtain ⟨haK, haL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp ha
  have := hcompact (B.size j)
  obtain ⟨m, hmK, hm⟩ := compactSection (blockSemisimple (A j)) a haK has
  obtain ⟨L, hL⟩ := exists_blockTransfer a haK
  obtain ⟨M, hM⟩ := exists_blockTransfer m hmK
  let A' := Function.update A j b
  let D : TransferData F B s (blockSpaces A') :=
    inducedTransferData s A (fun i v hv => (A' i).smooth v hv.1)
      (coordinateOperator j L.coefficientMap)
      (by
        rw [blockSpaces_update]
        intro i v hv
        by_cases hi : i = j
        · subst i
          simpa only [coordinateOperator, Function.update_self] using L.mem v hv
        · simpa only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply] using hv)
      (by
        intro i v hv k hk
        by_cases hi : i = j
        · subst i
          rw [coordinateOperator, Function.update_self]
          exact L.translate k hk v hv
        · simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply])
      (by
        intro i v hv X
        by_cases hi : i = j
        · subst i
          let w : (A j).KFinite := ⟨v, hv⟩
          rw [coordinateOperator, Function.update_self, ← blockLie_real_apply X w,
            hL, haL, blockLie_real_apply, hL w]
        · simp only [coordinateOperator, Function.update_of_ne hi, LinearMap.id_apply])
  let Φ : inducedKFinite A s →ₗ[ℂ] inducedKFinite A' s :=
    ((D.transfer (κ N)).comp (inducedKFinite A s).subtype).codRestrict (inducedKFinite A' s)
      (fun f => D.transfer_mem_inducedKFinite (κ N) f.2)
  have hΦK (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite A s) :
      Φ (inducedRep A s k f) = inducedRep A' s k (Φ f) :=
    Subtype.ext (D.transfer_rightTranslation (κ N) f.2 k.2)
  have hΦL (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite A s) :
      Φ (inducedLie A s (1 ⊗ₜ[ℝ] X) f) = inducedLie A' s (1 ⊗ₜ[ℝ] X) (Φ f) := by
    apply Subtype.ext
    rw [inducedLie_real_apply]
    change D.transfer (κ N) ((inducedLie A s (1 ⊗ₜ[ℝ] X) f : inducedKFinite A s) : G N F → ℂ) =
      dR N X (D.transfer (κ N) f)
    rw [inducedLie_real_apply, D.transfer_rightDerivative (κ N) f.2 X]
  have hΦ (f : inducedKFinite A s) (k : K F N) :
      slice B s (Φ f : G N F → ℂ) k.val = L.tensor (slice B s f k.val) :=
    D.slice_transfer_of_mem (κ N) f.2 k.2
  let liftBack := M.toInduced (s := s) (A := A) (A' := A) (κ N)
    (by rw [replaceCoefficient_self]; exact fun _ => le_rfl)
    (by rw [replaceCoefficient_self]; exact blockKFinite_derivativeStable A)
    (inducedKFinite A' s).subtype (fun f => updatedSections (A := A) (j := j) f)
  have hback (f : inducedKFinite A' s) (k : K F N) :
      slice B s (liftBack f : G N F → ℂ) k.val = M.tensor (slice B s f k.val) :=
    slice_compactTransfer (κ N) M.tensor_translate (updatedSections f) k
  refine ⟨⟨Φ, mem_coefficientIntertwiners_of_real Φ hΦK hΦL⟩, ?_, ?_, ?_⟩
  · intro f
    refine ⟨liftBack f, induced_eq_of_compact_slices (A := A') fun k => ?_⟩
    rw [hΦ, hback]
    apply tensorCoordinate_comp_id (A := A) (C := b.KFinite) (fun v hv => ?_)
      ((updatedSections (A := A) (j := j) f).slice_mem k)
    let w : b.KFinite := ⟨v, hv⟩
    change L.coefficientMap (M.coefficientMap w) = _
    rw [hM, hL, hm]
  · ext f
    change Φ f = 0 ↔ f ∈ inducedCoordinate A s j (LinearMap.ker a)
    constructor
    · intro hf
      apply mem_inducedCoordinate.mpr
      intro k
      have hzero : L.tensor (slice B s f k.val) = 0 := by
        rw [← hΦ, hf]
        exact slice_zero _
      have hker := tensorCoordinate_id_sub_comp_mem (A := A) (M := M.coefficientMap)
        (E := (LinearMap.ker a).map (A j).KFinite.subtype) L.mem
        (fun v hv => ?_) ((originalSections f).slice_mem k)
      · rw [hzero, map_zero, sub_zero] at hker
        exact hker
      · let w : (A j).KFinite := ⟨v, hv⟩
        change (w : G (B.size j) F → ℂ) - M.coefficientMap (L.coefficientMap w) ∈ _
        rw [hL, hM]
        refine ⟨w - m (a w), ?_, rfl⟩
        change a (w - m (a w)) = 0
        rw [map_sub, hm, sub_self]
    · intro hf
      apply induced_eq_of_compact_slices
      intro k
      rw [hΦ]
      change L.tensor (slice B s f k.val) = slice B s (0 : G N F → ℂ) k.val
      rw [slice_zero]
      apply tensorCoordinate_zero (A := A)
        (C := (LinearMap.ker a).map (A j).KFinite.subtype) (fun v hv => ?_)
        (mem_inducedCoordinate.mp hf k)
      obtain ⟨w, hw, rfl⟩ := hv
      change L.coefficientMap w = 0
      rw [hL, LinearMap.mem_ker.mp hw]
      rfl
  · intro L' hL' f k
    change slice B s (Φ f : G N F → ℂ) k.val =
      tensorOp (coordinateOperator j L') (slice B s f k.val)
    rw [hΦ]
    refine tensorOp_eq_of_eqOn (fun i v hv => ?_) ((originalSections (j := j) f).slice_mem k)
    by_cases hi : i = j
    · subst i
      simp only [coordinateOperator, Function.update_self]
      let w : (A j).KFinite := ⟨v, by simpa only [replaceCoefficient, Function.update_self] using hv⟩
      change L.coefficientMap w = L' w
      rw [hL, hL']
    · simp only [coordinateOperator, Function.update_of_ne hi]

private theorem quotientFor (κ : ∀ n : ℕ, CompactFactor F n)
    (hcompact : ∀ n : ℕ, CompactSpace (Matrix.unitaryGroup (Fin n) F)) :
    BlockInductionQuotientFor F := by
  intro N B A s j W U hW hU hUW b a ha has hIW hIU
  obtain ⟨haK, haL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp ha
  have := hcompact (B.size j)
  let p := subquotientProjection (V := (A j).KFinite) W U
  let ρW : Representation ℂ (Matrix.unitaryGroup (Fin (B.size j)) F) W :=
    (A j).gkRep.subrepresentation W hW.1
  obtain ⟨l, m, hlK, hmK, hl, hm⟩ := compactSubquotientLifts (ρ := (A j).gkRep) (σ := b.gkRep)
    W U hW.1 hU.1 (blockSemisimple (A j)) (blockSemisimple b) a haK has
  let ι : W →ₗ[ℂ] (G (B.size j) F → ℂ) := (A j).KFinite.subtype.comp W.subtype
  have hι : LinearMap.range ι = W.map (A j).KFinite.subtype := by
    change LinearMap.range ((A j).KFinite.subtype.comp W.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  obtain ⟨L, hL⟩ := exists_coordinateTransfer (V := b.KFinite) (E := W)
    (ρ := b.gkRep) (σ := ρW)
    b.KFinite.subtype ι b.KFinite.injective_subtype (Submodule.range_subtype _) hι
    (fun _ _ => rfl) (fun _ _ => rfl) l hlK
  obtain ⟨M, hM⟩ := exists_coordinateTransfer (V := W) (E := b.KFinite)
    (ρ := ρW) (σ := b.gkRep)
    ι b.KFinite.subtype ((A j).KFinite.injective_subtype.comp W.injective_subtype)
    hι (Submodule.range_subtype _) (fun _ _ => rfl) (fun _ _ => rfl) m hmK
  change ∀ v : b.KFinite, L.coefficientMap (v : G (B.size j) F → ℂ) = ι (l v) at hL
  change ∀ w : W, M.coefficientMap (ι w) = (m w : G (B.size j) F → ℂ) at hM
  let A' := Function.update A j b
  let IW := inducedCoordinate A s j W
  let IU := inducedCoordinate A s j U
  have hble : ∀ i, replaceCoefficient A j b.KFinite i ≤ blockSpaces A' i := by
    rw [replaceCoefficient, ← blockSpaces_update]
    exact fun _ => le_rfl
  have hbd : DerivativeStable (replaceCoefficient A j b.KFinite) := by
    rw [replaceCoefficient, ← blockSpaces_update]
    exact blockKFinite_derivativeStable A'
  let T := L.toInduced (s := s) (A := A) (A' := A) (κ N)
    (coordinateSpaces_le W) (coordinateSpaces_derivativeStable hW)
    (inducedKFinite A' s).subtype (fun f => updatedSections (A := A) (j := j) f)
  have hT (f : inducedKFinite A' s) :
      CompactSections s (coordinateSpaces A j W) (compactTransfer (κ N) s L.tensor f) :=
    L.conditions (κ N) (A' := A) (coordinateSpaces_le W) (updatedSections (A := A) (j := j) f)
  let S := T.codRestrict IW (fun f => mem_inducedCoordinate.mpr (hT f).slice_mem)
  let q := subquotientProjection (V := inducedKFinite A s) IW IU
  let Ψ := q.comp S
  have hS (f : inducedKFinite A' s) (k : K F N) :
      slice B s ((S f : inducedKFinite A s) : G N F → ℂ) k.val =
        L.tensor (slice B s f k.val) :=
    slice_compactTransfer (κ N) L.tensor_translate (updatedSections f) k
  let includeW : IW →ₗ[ℂ] (G N F → ℂ) := (inducedKFinite A s).subtype.comp IW.subtype
  let liftBack := M.toInduced (s := s) (A := A) (A' := A') (V := IW) (κ N) hble hbd
    includeW (fun f => compactSections_of_mem_inducedCoordinate f.2)
  have hback (f : IW) (k : K F N) :
      slice B s (liftBack f : G N F → ℂ) k.val =
        M.tensor (slice B s ((f : inducedKFinite A s) : G N F → ℂ) k.val) :=
    slice_compactTransfer (κ N) M.tensor_translate (compactSections_of_mem_inducedCoordinate f.2) k
  have hΨK (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite A' s) :
      Ψ (inducedRep A' s k f) = subquotientRep (inducedRep A s) hIW.1 hIU.1 k (Ψ f) := by
    change q (S (inducedRep A' s k f)) = subquotientRep (inducedRep A s) hIW.1 hIU.1 k (q (S f))
    rw [← subquotientProjection_rep (inducedCoordinate A s j W) (inducedCoordinate A s j U) hIW.1 hIU.1]
    congr 1
    exact Subtype.ext (Subtype.ext (compactTransfer_rightTranslation (κ N) L.tensor_translate
      (updatedSections f) ⟨Unitary.toUnits k, k.2⟩))
  have hcomm : DerivativeError L.tensor (replaceCoefficient A j b.KFinite)
      (coordinateSpaces A j W) (coordinateSpaces A j U) := by
    refine blockSpace_derivativeError L.mem hbd (fun X v hv _ => ?_)
    let w : b.KFinite := ⟨v, hv⟩
    let x := (1 : ℂ) ⊗ₜ[ℝ] X
    let w' : W := ⟨(A j).gkLie x (l w), hW.2 x (l w) (l w).2⟩
    have hp : (l (b.gkLie x w)).val - w'.val ∈ U := by
      apply (subquotientProjection_eq_iff W U _ _).mp
      change p (l (b.gkLie x w)) = p w'
      rw [hl, haL, ← hl w, ← subquotientProjection_lie (A j).gkLie W U hW.2 hU.2]
    change L.coefficientMap (dR (B.size j) X w) - dR (B.size j) X (L.coefficientMap w) ∈ _
    rw [← blockLie_real_apply X w, hL, hL w]
    change ι (l (b.gkLie x w)) -
      dR (B.size j) X ((l w : (A j).KFinite) : G (B.size j) F → ℂ) ∈ _
    rw [← blockLie_real_apply X (l w : (A j).KFinite)]
    exact ⟨(l (b.gkLie x w) - w' : W).val, hp, rfl⟩
  have hΨL (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite A' s) :
      Ψ (inducedLie A' s (1 ⊗ₜ[ℝ] X) f) =
        subquotientLie (inducedLie A s) hIW.2 hIU.2 (1 ⊗ₜ[ℝ] X) (Ψ f) := by
    change q (S (inducedLie A' s (1 ⊗ₜ[ℝ] X) f)) =
      subquotientLie (inducedLie A s) hIW.2 hIU.2 (1 ⊗ₜ[ℝ] X) (q (S f))
    rw [← subquotientProjection_lie (inducedLie A s) IW IU hIW.2 hIU.2]
    apply (subquotientProjection_eq_iff IW IU _ _).mpr
    change (S (inducedLie A' s (1 ⊗ₜ[ℝ] X) f) : inducedKFinite A s) -
      inducedLie A s (1 ⊗ₜ[ℝ] X) (S f) ∈ IU
    apply mem_inducedCoordinate.mpr
    intro k
    change slice B s
      (compactTransfer (κ N) s L.tensor
          ((inducedLie A' s (1 ⊗ₜ[ℝ] X) f : inducedKFinite A' s) : G N F → ℂ) -
        ((inducedLie A s (1 ⊗ₜ[ℝ] X) (S f) : inducedKFinite A s) : G N F → ℂ)) k.val ∈ _
    rw [inducedLie_real_apply, inducedLie_real_apply]
    exact slice_compactTransfer_derivative (κ N) L.tensor_translate
      (fun i v hv => (A' i).smooth v (hble i hv).1)
      hbd (smooth_coordinateSpaces W) hcomm (updatedSections f) (hT f) X k
  have hΨ : Ψ ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep A' s) (inducedLie A' s)
      (subquotientRep (inducedRep A s) hIW.1 hIU.1) (subquotientLie (inducedLie A s) hIW.2 hIU.2) := by
    refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hΨK, fun x f => ?_⟩
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hΨL]
    | add x y hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  have hright (f : IW) : Ψ (liftBack f) = q f := by
    change q (S (liftBack f)) = q f
    symm
    apply (subquotientProjection_eq_iff IW IU _ _).mpr
    change (f : inducedKFinite A s) - (S (liftBack f) : inducedKFinite A s) ∈ IU
    apply mem_inducedCoordinate.mpr
    intro k
    change slice B s (((f : inducedKFinite A s) : G N F → ℂ) -
      ((S (liftBack f) : inducedKFinite A s) : G N F → ℂ)) k.val ∈ _
    rw [slice_sub, hS, hback]
    refine tensorCoordinate_id_sub_comp_mem M.mem (fun v hv => ?_) (mem_inducedCoordinate.mp f.2 k)
    obtain ⟨w, hw, rfl⟩ := hv
    let wW : W := ⟨w, hw⟩
    change ι wW - L.coefficientMap (M.coefficientMap (ι wW)) ∈ _
    rw [hM, hL]
    exact ⟨(wW - l (m wW) : W).val, (subquotientProjection_eq_iff W U wW (l (m wW))).mp
      ((hm wW).symm.trans (hl (m wW)).symm), rfl⟩
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨f, hf⟩ := subquotientProjection_surjective (V := inducedKFinite A s) IW IU y
    exact ⟨liftBack f, (hright f).trans hf⟩
  refine ⟨Ψ, hΨ, hsurj, ?_, ?_⟩
  · intro hab
    refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun f hf => ?_)), hsurj⟩
    change q (S f) = 0 at hf
    have hSf : (S f : inducedKFinite A s) ∈ IU := (subquotientProjection_eq_zero_iff IW IU (S f)).mp hf
    refine induced_eq_of_compact_slices (A := A') (fun k => ?_)
    have hk := tensorCoordinate_zero (A := A) (L := M.coefficientMap)
      (C := U.map (A j).KFinite.subtype) (fun v hv => ?_) (mem_inducedCoordinate.mp hSf k)
    · rw [hS, tensorCoordinate_comp_id (A := A) (C := b.KFinite) (fun v hv => ?_)
        ((updatedSections (A := A) (j := j) f).slice_mem k)] at hk
      · change slice B s (f : G N F → ℂ) k.val = slice B s (0 : G N F → ℂ) k.val
        rw [slice_zero]
        exact hk
      · let w : b.KFinite := ⟨v, hv⟩
        change M.coefficientMap (L.coefficientMap w) = _
        rw [hL, hM, hab.1 ((hm (l w)).trans (hl w))]
    · obtain ⟨w, hw, rfl⟩ := hv
      let wW : W := ⟨w, hUW hw⟩
      change M.coefficientMap (ι wW) = 0
      rw [hM]
      have hzero : p wW = 0 := (subquotientProjection_eq_zero_iff W U wW).mpr hw
      have hmzero : m wW = 0 := hab.1 ((hm wW).trans (hzero.trans a.map_zero.symm))
      rw [hmzero]
      rfl
  · intro L' hL' f g hfg k
    change q (S f) = q g at hfg
    have hg : (g : inducedKFinite A s) - (S f : inducedKFinite A s) ∈ IU :=
      (subquotientProjection_eq_iff IW IU g (S f)).mp hfg.symm
    have hk := mem_inducedCoordinate.mp hg k
    change slice B s (((g : inducedKFinite A s) : G N F → ℂ) -
      ((S f : inducedKFinite A s) : G N F → ℂ)) k.val ∈ _ at hk
    rw [slice_sub, hS] at hk
    have hd := tensorCoordinate_sub_mem (A := A) (L := L.coefficientMap) (M := L')
      (D := U.map (A j).KFinite.subtype) (fun v hv => ?_)
      ((updatedSections (A := A) (j := j) f).slice_mem k)
    · simpa only [sub_add_sub_cancel] using (leviSpan (coordinateSpaces A j U)).add_mem hk hd
    · let v' : b.KFinite := ⟨v, hv⟩
      obtain ⟨w, hw, hpw⟩ := hL' v'
      change L.coefficientMap v' - L' v' ∈ _
      rw [hL, ← hw]
      exact ⟨(l v' - w : W).val,
        (subquotientProjection_eq_iff W U (l v') w).mp ((hl v').trans hpw.symm), rfl⟩

end BlockInductionExactness

/-- K-finite block induction is exact in one coefficient coordinate for `GL_N(ℝ)` and `GL_N(ℂ)`. -/
theorem blockInductionSubquotient : BlockInductionSubquotientStatement :=
  ⟨⟨BlockInductionExactness.kernelFor realCompactFactor
      OrthogonalFinitePolynomial.compactSpace_orthogonal,
    BlockInductionExactness.quotientFor realCompactFactor
      OrthogonalFinitePolynomial.compactSpace_orthogonal⟩,
  ⟨BlockInductionExactness.kernelFor complexCompactFactor
      UnitaryFinitePolynomial.compactSpace_unitary,
    BlockInductionExactness.quotientFor complexCompactFactor
      UnitaryFinitePolynomial.compactSpace_unitary⟩⟩

end Langlands.NormalizedIntertwining.Archimedean
