import Langlands.Endoscopy.Weighted.FacetCorootAction
import Langlands.Endoscopy.Weighted.FacetFixerChartVolume
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Scalar extension and triangularity of the coroot coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {N : ℕ} {W : Words I} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "V" => Additive (lieKernel C.G (SeparableClosure F))

variable {w : D.X →ₗ[ℤ] ℤ}

variable {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {g : rationalPoints C.G} {t : Transport R k}

local notation "extL" => lieKernelMapLinear C.G (Algebra.ofId F K)
local notation "base" => Spec (CommRingCat.of F)

open scoped TensorProduct
open GroupScheme.Dynamic.RationalCoordinates GroupScheme.Corepresented
open RationalDisplacement UnipotentPushforward

/-- A linear functional on the scalar field splitting the unit. -/
theorem retraction (F : Type u) [Field F] :
    ∃ p : SeparableClosure F →ₗ[F] F, p 1 = 1 := by
  obtain ⟨p, h⟩ := (Algebra.linearMap F (SeparableClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (SeparableClosure F)).injective)
  exact ⟨p, by simpa using LinearMap.congr_fun h (1 : F)⟩

variable (C) in
/-- Apply the functional in the left tensor factor. -/
def contract (p : K →ₗ[F] F) : V →+ RationalLie.Space C.G :=
  ((TensorProduct.lid F (RationalLie.Space C.G)).toLinearMap.comp
    (p.rTensor (RationalLie.Space C.G))).toAddMonoidHom.comp
      (Lie.kernelScalarExtension C.G K).symm.toLinearMap.toAddMonoidHom

variable (C) in
theorem contract_ext (p : K →ₗ[F] F) (z : K) (X : RationalLie.Space C.G) :
    contract C p (z • extL X) = p z • X := by
  change TensorProduct.lid F _ (p.rTensor _ ((Lie.kernelScalarExtension C.G K).symm (z • extL X))) = _
  rw [← Lie.kernelScalarExtension_tmul, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul]

variable (C) in
theorem contract_smul (p : K →ₗ[F] F) (c : F) (X : V) :
    contract C p (algebraMap F K c • X) = c • contract C p X := by
  have aux : ∀ z : K, contract C p (algebraMap F K c • z • X) = c • contract C p (z • X) := by
    have hx := Lie.mem_span_range_lieKernelMapLinear C.G K X
    induction hx using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, rfl⟩ := hY
      intro z
      rw [smul_smul, contract_ext, contract_ext, ← Algebra.smul_def, map_smul, smul_assoc]
    | zero => simp
    | add X Y _ _ hX hY => intro z; rw [smul_add, smul_add, map_add, map_add, hX, hY, smul_add]
    | smul a X _ hX => intro z; rw [smul_smul z]; exact hX _
  simpa using aux 1

theorem contract_mem {S : Submodule F (RationalLie.Space C.G)} {X : V} (h : X ∈ spread C S)
    (p : K →ₗ[F] F) : contract C p X ∈ S := by
  suffices ∀ z : K, contract C p (z • X) ∈ S by simpa using this 1
  unfold spread at h
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨Y, hY, rfl⟩ := hY
    intro z
    rw [contract_ext]; exact S.smul_mem _ hY
  | zero => simp
  | add X Y _ _ hX hY => intro z; rw [smul_add, map_add]; exact S.add_mem (hX z) (hY z)
  | smul a X _ hX => intro z; rw [smul_smul]; exact hX _

theorem spread_iff {S : Submodule F (RationalLie.Space C.G)} {X : RationalLie.Space C.G} :
    extL X ∈ spread C S ↔ X ∈ S := by
  refine ⟨fun h => ?_, spread_mem⟩
  obtain ⟨p, hp⟩ := retraction F
  have h' := contract_mem h p
  rw [← one_smul K (extL X), contract_ext, hp, one_smul] at h'
  exact h'

theorem spread_stable {S : Submodule F (RationalLie.Space C.G)}
    (hw : C.InApartment ν w)
    (hs : ∀ Z ∈ (Dynamic.centralizer ν).lie F, ∀ X ∈ S, ⁅Z, X⁆ ∈ S)
    (H : ToralPoint D K) (X : V) (hx : X ∈ spread C S) :
    ⁅C.expand (H, 0), X⁆ ∈ spread C S := by
  have hu := toral_spread hw H
  unfold spread at hu hx
  generalize C.expand (H, 0) = U at hu ⊢
  induction hu using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨Z, hZ, rfl⟩ := hZ
    induction hx using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, hY, rfl⟩ := hY
      rw [← Lie.lieKernelMapLinear_lie]
      exact spread_mem (hs Z hZ Y hY)
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [lie_add]; exact Submodule.add_mem _ hX hY
    | smul a X _ hX => rw [lie_smul]; exact Submodule.smul_mem _ _ hX
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY => rw [add_lie]; exact Submodule.add_mem _ hX hY
  | smul a X _ hX => rw [smul_lie]; exact Submodule.smul_mem _ _ hX

/-- Interpolate by toral brackets, removing the unwanted components one at a time. -/
theorem part_mem (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {S : Submodule K V} (hs : ∀ H : ToralPoint D K, ∀ X ∈ S, ⁅C.expand (H, 0), X⁆ ∈ S)
    {X : V} (hx : X ∈ S) (a : Option R) : part C a X ∈ S := by
  classical
  have aux (s : Finset (Option R)) : ∃ Y ∈ S, part C a Y = part C a X ∧
      ∀ b ∈ s, b ≠ a → part C b Y = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X, hx, rfl, by simp⟩
    | insert b s _ ih =>
      obtain ⟨Y, hy, he, hz⟩ := ih
      by_cases hb : b = a
      · subst b
        exact ⟨Y, hy, he, fun c hc hca => hz c ((Finset.mem_insert.mp hc).resolve_left hca) hca⟩
      obtain ⟨c, hc⟩ := separate P hp hr (Ne.symm hb)
      let H := toralCoroot K c
      let k₀ := H (wt a) - H (wt b)
      have hk : k₀ ≠ 0 := ne_zero_of_addValuation_eq_zero hc
      refine ⟨k₀⁻¹ • (⁅C.expand (H, 0), Y⁆ - H (wt b) • Y),
        S.smul_mem _ (S.sub_mem (hs _ _ hy) (S.smul_mem _ hy)), ?_, ?_⟩
      · rw [map_smul, map_sub, map_smul, part_lie_toral, ← sub_smul, inv_smul_smul₀ hk, he]
      · intro i hi hia
        rw [map_smul, map_sub, map_smul, part_lie_toral]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [sub_self, smul_zero]
        · rw [hz i hi hia, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨Y, hy, he, hz⟩ := aux Finset.univ
  have hy' := sum_part C Y
  rw [Finset.sum_eq_single a hz (by simp), he] at hy'
  rw [hy']; exact hy

variable [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]

theorem positive_of_mem (hw : C.InApartment ν w) {X : V} (h : X ∈ spread C (C.radicalLie ν)) :
    Positive C w X := by
  intro a ha
  by_contra! he
  apply ha
  unfold spread at h
  clear ha
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨Y, hY, rfl⟩ := hY
    change Y ∈ C.radicalLie ν at hY
    rw [radicalLie, LeviKillingPairing.range_unipotentHom] at hY
    refine Submodule.iSup_induction _ (motive := fun Z => part C a (extL Z) = 0) hY ?_ ?_ ?_
    · intro n Z hZ
      obtain ⟨ht, hz⟩ := hw.weight_support hZ
      cases a with
      | none => rw [part_none, ht (by omega)]; exact map_zero _
      | some i => rw [wt] at he; rw [part_some, hz i (by omega), zero_smul]
    · simp
    · intro Y Z hY hZ; rw [map_add, map_add, hY, hZ, zero_add]
  | zero => exact map_zero _
  | add X Y _ _ hX hY => rw [map_add, hX, hY, zero_add]
  | smul a X _ hX => rw [map_smul, hX, smul_zero]

theorem radical_stable {Z : RationalLie.Space C.G} (hz : Z ∈ (Dynamic.centralizer ν).lie F) :
    ∀ X ∈ radical ν, LieAlgebra.ad F _ Z X ∈ radical ν := by
  have h := (dynamicLie F C.G ν Z.toMul).1.mp hz
  rw [Gm.powerHom_apply, zero_smul] at h
  rw [radical, LeviKillingPairing.range_unipotentHom]
  exact RadicalDeterminant.ad_mem_positiveWeights ν h

section Coordinates

variable {n : ℕ} {d : Fin n → ℕ} {y : Fin n → coordAlgebra C.G ν}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra C.G ν))
  (hd : ∀ j, 0 < d j)
  (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
    (isGrading_unipCoaction (Dynamic.Affine.cocharacter ν)) (d j))

local notation "E" => (Fin n → F)
local notation "ℓ" => unipotentLieEquiv C.G ν hy
local notation "uPt" x => ((Equiv.symm (pointEquiv C.G ν hy) x : rationalPoints C.G)⁻¹)

/-- The rational filtration in the Lie algebra given by homogeneous coordinates. -/
def stepSpace (d : Fin n → ℕ) (i : ℕ) : Submodule F (RationalLie.Space C.G) :=
  (coordFiltration F d i).map ((radical ν).subtype.comp (ℓ).toLinearMap)

include hd hhom in
theorem step_stable (i : ℕ) (Z : RationalLie.Space C.G) (hz : Z ∈ (Dynamic.centralizer ν).lie F) :
    ∀ X ∈ stepSpace hy d i, ⁅Z, X⁆ ∈ stepSpace hy d i := by
  rintro _ ⟨x, hx, rfl⟩
  let T := (LieAlgebra.ad F _ Z).restrict (radical_stable hz)
  refine ⟨(ℓ).symm (T (ℓ x)), fun j hj => ?_, ?_⟩
  · exact unipotentLieEquiv_symm_ad_eq_zero hz hy hd hhom (radical_stable hz) x i hx j hj
  · exact congrArg Subtype.val ((ℓ).apply_symm_apply (T (ℓ x)))

include hd hhom in
theorem displacement_mem (hw : C.InApartment ν w) (x : E) (H : ToralPoint D K) :
    diff C (C.geometricAdjoint (uPt x)) H ∈ spread C (C.radicalLie ν) := by
  have hu := toral_spread hw H
  unfold diff
  unfold spread at hu
  generalize C.expand (H, 0) = U at hu ⊢
  induction hu using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨Z, hZ, rfl⟩ := hZ
    have hm := smul_sub_mem_radical hZ hy hd hhom ((pointEquiv C.G ν hy).symm x)
    have h := spread_mem (C := C) (S := C.radicalLie ν) hm
    rw [map_sub] at h
    have e : extL ((uPt x) • Z) = C.geometricAdjoint (uPt x) (extL Z) := C.extend_smul _ _
    rwa [e] at h
  | zero => rw [map_zero, sub_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hX hY =>
    rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ hX hY
  | smul a X _ hX => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hX

include hd hhom in
theorem vector_mem (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.InApartment ν w) (x : E) : vector C (uPt x) ∈ spread C (C.radicalLie ν) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a _
  exact part_mem hp hr (spread_stable hw (fun _ hz => radical_stable hz))
    (displacement_mem hy hd hhom hw x _) _

include hd hhom in
theorem displacement_step (hw : C.InApartment ν w) (x z : E) (i : ℕ)
    (hz : z ∈ coordFiltration F d i) (H : ToralPoint D K) :
    diff C (C.geometricAdjoint (uPt (x + z))) H - diff C (C.geometricAdjoint (uPt x)) H -
      ⁅C.expand (H, 0), extL (ℓ z).val⁆ ∈ spread C (stepSpace hy d (i + 1)) := by
  have hu := toral_spread hw H
  unfold diff
  unfold spread at hu
  generalize C.expand (H, 0) = U at hu ⊢
  induction hu using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨Z, hZ, rfl⟩ := hZ
    let p := fun v : E => (pointEquiv C.G ν hy).symm v
    let c := fun v : E => commVector hZ y (p v)
    let T := (LieAlgebra.ad F _ Z).restrict (radical_stable hZ)
    have hm : (uPt (x + z)) • Z - Z - ((uPt x) • Z - Z) - ⁅Z, (ℓ z).val⁆ ∈
        stepSpace hy d (i + 1) := by
      refine ⟨c (x + z) - c x - (ℓ).symm (T (ℓ z)), fun j hj => ?_, ?_⟩
      · change c (x + z) j - c x j - (ℓ).symm (T (ℓ z)) j = 0
        have e : c (x + z) j = c x j + (ℓ).symm (T (ℓ z)) j :=
          commVector_add hZ hy hd hhom (radical_stable hZ) x z i hz j hj
        rw [e]; abel
      · change (ℓ (c (x + z) - c x - (ℓ).symm (T (ℓ z)))).val = _
        rw [map_sub, map_sub, LinearEquiv.apply_symm_apply, Submodule.coe_sub, Submodule.coe_sub]
        exact congrArg₂ (· - ·) (congrArg₂ (· - ·)
          (unipotentLieEquiv_commVector hZ hy hd hhom (p (x + z)))
          (unipotentLieEquiv_commVector hZ hy hd hhom (p x))) rfl
    have h := spread_mem (C := C) hm
    simp only [map_sub, Lie.lieKernelMapLinear_lie] at h
    have e (g : rationalPoints C.G) : extL (g • Z) = C.geometricAdjoint g (extL Z) := C.extend_smul _ _
    rw [e, e] at h
    exact h
  | zero => simp
  | add X Y _ _ hX hY =>
    simp only [map_add, add_lie, add_sub_add_comm]
    exact Submodule.add_mem _ hX hY
  | smul a X _ hX =>
    rw [map_smul, map_smul, smul_lie, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub]
    exact Submodule.smul_mem _ _ hX

include hd hhom in
theorem vector_step (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.InApartment ν w) (x z : E) (i : ℕ) (hz : z ∈ coordFiltration F d i) :
    vector C (uPt (x + z)) - vector C (uPt x) - extL (ℓ z).val ∈
      spread C (stepSpace hy d (i + 1)) := by
  let X := extL (ℓ z).val
  have hx : Positive C w X := positive_of_mem hw (spread_mem (S := C.radicalLie ν) (ℓ z).property)
  rw [← sum_part C (vector C (uPt (x + z))), ← sum_part C (vector C (uPt x)),
    ← sum_part C (extL (ℓ z).val), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a _ => ?_
  cases a with
  | none => rw [part_vector_none, part_vector_none, hx.toral, sub_zero, sub_zero]; exact Submodule.zero_mem _
  | some a =>
    have h := part_mem hp hr (spread_stable hw (step_stable hy hd hhom (i+1)))
      (displacement_step hy hd hhom hw x z i hz (toralCoroot K a)) (some a)
    rw [map_sub, map_sub, part_lie_toral, wt, toralCoroot_apply, RootPairing.root_coroot_two,
      Int.cast_ofNat] at h
    have h' := Submodule.smul_mem _ (2 : K)⁻¹ h
    rw [smul_sub, smul_sub, inv_smul_smul₀ (two_ne_zero_sep A hp hr a)] at h'
    rw [part_vector, part_vector]
    exact h'

end Coordinates
end Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest
