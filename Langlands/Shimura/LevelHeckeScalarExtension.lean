import Langlands.LinearAlgebra.OperatorIntertwinerScalarExtension
import Langlands.Shimura.LevelHeckeBasis
import Langlands.Shimura.ScalarExtensionFixedVectors
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Scalar extension of the level Hecke action and its multiplicity spaces -/

noncomputable section

open CategoryTheory TensorProduct
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

section HeckeModules

variable {k L G : Type*} [Field k] [Field L] [Algebra k L]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : CompactOpenLevel G)

local notation "H[" R "]" => LevelHeckeAlgebra R K.subgroup

variable (k) in
/-- The double-coset operator on a module over the level Hecke algebra. -/
def doubleCosetOperator (X : Type*) [AddCommGroup X] [Module k X]
    [Module H[k] X] [IsScalarTower k H[k] X] (g : G) : Module.End k X :=
  Algebra.lsmul k k X (doubleCoset K g : H[k])

@[simp] theorem doubleCosetOperator_apply {X : Type*} [AddCommGroup X] [Module k X]
    [Module H[k] X] [IsScalarTower k H[k] X] (g : G) (x : X) :
    doubleCosetOperator (k := k) K X g x = (doubleCoset K g : H[k]) • x := rfl

variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Module (LevelHeckeAlgebra k K.subgroup) X] [IsScalarTower k (LevelHeckeAlgebra k K.subgroup) X]
  [Module (LevelHeckeAlgebra k K.subgroup) Y] [IsScalarTower k (LevelHeckeAlgebra k K.subgroup) Y]

/-- A coefficient-linear map commuting with every double-coset operator is Hecke-linear. -/
def linearMapOfCommutesDoubleCoset (f : X →ₗ[k] Y)
    (hf : ∀ g x, f ((doubleCoset K g : H[k]) • x) = (doubleCoset K g : H[k]) • f x) :
    X →ₗ[H[k]] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    change f (a • x) = a • f x
    have ha : a ∈ Submodule.span k (Set.range fun g => (doubleCoset K g : H[k])) := by
      rw [span_doubleCoset]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      exact hf g x
    | zero => simp
    | add a b _ _ ha hb => simp only [add_smul, map_add, ha, hb]
    | smul c a _ ha => simp only [smul_assoc, map_smul, ha]

/-- The Hecke Hom space is the subspace of coefficient-linear intertwiners of the double cosets. -/
def heckeHomIntertwinersEquiv :
    (X →ₗ[H[k]] Y) ≃ₗ[k]
      operatorIntertwiners (doubleCosetOperator k K X) (doubleCosetOperator k K Y) where
  toFun f := ⟨f.restrictScalars k, fun g x => f.map_smul (doubleCoset K g : H[k]) x⟩
  invFun f := linearMapOfCommutesDoubleCoset K f.1 (mem_operatorIntertwiners.mp f.2)
  left_inv f := by ext x; rfl
  right_inv f := by apply Subtype.ext; ext x; rfl
  map_add' f g := by apply Subtype.ext; ext x; rfl
  map_smul' a f := by apply Subtype.ext; ext x; rfl

variable {XL YL : Type*} [AddCommGroup XL] [Module L XL] [AddCommGroup YL] [Module L YL]
  [Module (LevelHeckeAlgebra L K.subgroup) XL] [IsScalarTower L (LevelHeckeAlgebra L K.subgroup) XL]
  [Module (LevelHeckeAlgebra L K.subgroup) YL] [IsScalarTower L (LevelHeckeAlgebra L K.subgroup) YL]

/-- Scalar extension of a finite-source Hecke Hom space when the two modules have
double-coset-compatible scalar extension identifications. -/
def heckeHomBaseChangeEquiv [Module.Finite k X]
    (eX : L ⊗[k] X ≃ₗ[L] XL) (eY : L ⊗[k] Y ≃ₗ[L] YL)
    (hX : ∀ g x, eX ((doubleCosetOperator k K X g).baseChange L x) =
      (doubleCoset K g : H[L]) • eX x)
    (hY : ∀ g y, eY ((doubleCosetOperator k K Y g).baseChange L y) =
      (doubleCoset K g : H[L]) • eY y) :
    L ⊗[k] (X →ₗ[H[k]] Y) ≃ₗ[L] (XL →ₗ[H[L]] YL) := by
  let A := fun g => (doubleCosetOperator k K X g).baseChange L
  let B := fun g => (doubleCosetOperator k K Y g).baseChange L
  let e : (L ⊗[k] X →ₗ[L] L ⊗[k] Y) ≃ₗ[L] (XL →ₗ[L] YL) := eX.arrowCongr eY
  have hm : (operatorIntertwiners A B).map e.toLinearMap =
      operatorIntertwiners (doubleCosetOperator L K XL) (doubleCosetOperator L K YL) := by
    ext f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      intro g x
      obtain ⟨x, rfl⟩ := eX.surjective x
      change eY (u (eX.symm ((doubleCoset K g : H[L]) • eX x))) =
        (doubleCoset K g : H[L]) • eY (u (eX.symm (eX x)))
      rw [← hX, eX.symm_apply_apply, eX.symm_apply_apply,
        (mem_operatorIntertwiners.mp hu) g x, hY]
    · intro hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      intro g x
      change eY.symm (f (eX (A g x))) = B g (eY.symm (f (eX x)))
      apply eY.injective
      rw [eY.apply_symm_apply, hY, eY.apply_symm_apply, hX]
      exact (mem_operatorIntertwiners.mp hf) g (eX x)
  exact (AlgebraTensorModule.congr (LinearEquiv.refl L L) (heckeHomIntertwinersEquiv K)).trans
    ((operatorIntertwinersBaseChangeEquiv L (doubleCosetOperator k K X)
      (doubleCosetOperator k K Y)).trans
      ((e.ofSubmodules _ _ hm).trans (heckeHomIntertwinersEquiv K).symm))

/-- Occurrence in the finite-source Hecke Hom space is preserved and reflected by a field
extension. -/
theorem nontrivial_heckeHom_iff_of_baseChange [Module.Finite k X]
    (eX : L ⊗[k] X ≃ₗ[L] XL) (eY : L ⊗[k] Y ≃ₗ[L] YL)
    (hX : ∀ g x, eX ((doubleCosetOperator k K X g).baseChange L x) =
      (doubleCoset K g : H[L]) • eX x)
    (hY : ∀ g y, eY ((doubleCosetOperator k K Y g).baseChange L y) =
      (doubleCoset K g : H[L]) • eY y) :
    Nontrivial (XL →ₗ[H[L]] YL) ↔ Nontrivial (X →ₗ[H[k]] Y) := by
  have e := heckeHomBaseChangeEquiv K eX eY hX hY
  exact ⟨fun h => (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k L).mp
      (e.symm.injective.nontrivial),
    fun h => e.injective.nontrivial⟩

end HeckeModules

section FixedVectors

open Langlands.Cohomology (baseChangeRepresentation)

variable {k L G V : Type*} [Field k] [Field L] [Algebra k L] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

variable (L) (π : Representation k G V) (hπ : IsSmooth π)

/-- The canonical scalar extension isomorphism for fixed vectors, in unbundled form. -/
def fixedVectorsBaseChangeEquiv (H : Subgroup G) :
    L ⊗[k] fixedVectors π H ≃ₗ[L] fixedVectors (baseChangeRepresentation L π) H :=
  ScalarExtensionFixedVectors.fixedVectorsBaseChangeEquiv L (PUnit : Type)
    (Action.trivial (PUnit : Type) (SmoothRep.of π hπ)) H

@[simp] theorem coe_fixedVectorsBaseChangeEquiv (H : Subgroup G)
    (t : L ⊗[k] fixedVectors π H) :
    (fixedVectorsBaseChangeEquiv L π hπ H t : L ⊗[k] V) =
      (fixedVectors π H).subtype.baseChange L t := rfl

/-- Scalar extension for fixed vectors intertwines the double-coset operator, including the
operators between different compact open levels. -/
theorem fixedVectorsBaseChangeEquiv_heckeOperator [IsTopologicalGroup G]
    (K H : CompactOpenLevel G) (g : G) (t : L ⊗[k] fixedVectors π H.subgroup) :
    fixedVectorsBaseChangeEquiv L π hπ K.subgroup ((heckeOperator π K H g).baseChange L t) =
      heckeOperator (baseChangeRepresentation L π) K H g
        (fixedVectorsBaseChangeEquiv L π hπ H.subgroup t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    apply Subtype.ext
    rw [coe_fixedVectorsBaseChangeEquiv, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, heckeOperator_apply_out, tmul_sum, heckeOperator_apply_out]
    exact Finset.sum_congr rfl fun q _ => by
      rw [coe_fixedVectorsBaseChangeEquiv, LinearMap.baseChange_tmul, Submodule.subtype_apply,
        Langlands.Cohomology.baseChangeRepresentation_apply_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- At a single level, the scalar extension isomorphism for fixed vectors intertwines the action
of each double coset. -/
theorem fixedVectorsBaseChangeEquiv_doubleCoset [IsTopologicalGroup G]
    (K : CompactOpenLevel G) (g : G) (t : L ⊗[k] fixedVectors π K.subgroup) :
    fixedVectorsBaseChangeEquiv L π hπ K.subgroup
      ((doubleCosetOperator k K (fixedVectors π K.subgroup) g).baseChange L t) =
      (doubleCoset K g : LevelHeckeAlgebra L K.subgroup) •
        fixedVectorsBaseChangeEquiv L π hπ K.subgroup t := by
  have heq : doubleCosetOperator k K (fixedVectors π K.subgroup) g = heckeOperator π K K g :=
    LinearMap.ext fun x => doubleCoset_smul π K g x
  rw [heq, doubleCoset_smul]
  exact fixedVectorsBaseChangeEquiv_heckeOperator L π hπ K K g t

end FixedVectors

end Langlands.Shimura.LevelHecke

end

noncomputable section

set_option autoImplicit false

open CategoryTheory Langlands.Induction
open Langlands.Cohomology (baseChangeRepresentation baseChangeRepresentation_apply_tmul)
open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

section Coefficients

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
  (K : Subgroup G) (f : R →+* S)

private def mapHeckeSpace (a : HeckeSpace R K K) : HeckeSpace S K K :=
  ⟨Finsupp.mapRange f f.map_zero (a : G ⧸ K →₀ R), fun k => by
    apply Finsupp.ext
    intro q
    change permutation S G (G ⧸ K) S (k : G)
      (Finsupp.mapRange f f.map_zero (a : G ⧸ K →₀ R)) q =
        Finsupp.mapRange f f.map_zero (a : G ⧸ K →₀ R) q
    rw [permutation_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply]
    have h := DFunLike.congr_fun (a.property k) q
    change permutation R G (G ⧸ K) R (k : G) a q = (a : G ⧸ K →₀ R) q at h
    rw [permutation_apply] at h
    exact congrArg f h⟩

private theorem mapHeckeSpace_mul (a b : HeckeSpace R K K) :
    mapHeckeSpace K f (heckeMul R K K K a b) =
      heckeMul S K K K (mapHeckeSpace K f a) (mapHeckeSpace K f b) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  change f ((heckeMul R K K K a b : G ⧸ K →₀ R) q) =
    (heckeMul S K K K (mapHeckeSpace K f a) (mapHeckeSpace K f b) : G ⧸ K →₀ S) q
  rw [heckeMul_apply, heckeMul_apply]
  change f (a.val.sum fun x r => r * b.val ((Quotient.out x : G)⁻¹ • q)) =
    (Finsupp.mapRange f f.map_zero a.val).sum fun x s =>
      s * Finsupp.mapRange f f.map_zero b.val ((Quotient.out x : G)⁻¹ • q)
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
  simp only [Finsupp.sum, Finsupp.mapRange_apply, map_sum, map_mul]

/-- Apply the coefficient ring homomorphism to a finitely supported Hecke function. -/
def changeCoefficientRing : LevelHeckeAlgebra R K →+* LevelHeckeAlgebra S K where
  toFun a := mapHeckeSpace K f a
  map_one' := by
    apply Subtype.ext
    change Finsupp.mapRange f f.map_zero (unitElement (R := R) K : G ⧸ K →₀ R) =
      (unitElement (R := S) K : G ⧸ K →₀ S)
    simp only [unitElement_coe, Finsupp.mapRange_single, map_one]
  map_zero' := by
    apply Subtype.ext
    change Finsupp.mapRange f f.map_zero (0 : G ⧸ K →₀ R) = 0
    rw [Finsupp.mapRange_zero]
  map_add' a b := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    exact f.map_add _ _
  map_mul' := mapHeckeSpace_mul K f

@[simp] theorem changeCoefficientRing_smul (a : LevelHeckeAlgebra R K) (r : R) :
    changeCoefficientRing K f (r • a) = f r • changeCoefficientRing K f a := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  exact f.map_mul _ _

variable [TopologicalSpace G] [IsTopologicalGroup G]

@[simp] theorem changeCoefficientRing_doubleCoset (Kc : CompactOpenLevel G) (g : G) :
    changeCoefficientRing Kc.subgroup f (doubleCoset Kc g : LevelHeckeAlgebra R Kc.subgroup) =
      doubleCoset Kc g := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  change f ((heckeElement R Kc Kc g : G ⧸ Kc.subgroup →₀ R) q) =
    (heckeElement S Kc Kc g : G ⧸ Kc.subgroup →₀ S) q
  rw [heckeElement_apply, heckeElement_apply]
  split <;> simp

/-- After changing coefficients, the images of the original Hecke operators span the new
Hecke algebra over the new coefficient ring. -/
theorem span_range_changeCoefficientRing (Kc : CompactOpenLevel G) :
    Submodule.span S (Set.range (changeCoefficientRing Kc.subgroup f)) = ⊤ := by
  rw [← span_doubleCoset S Kc]
  apply le_antisymm _ (Submodule.span_mono _)
  · rw [span_doubleCoset S Kc]
    exact le_top
  · rintro _ ⟨g, rfl⟩
    exact ⟨doubleCoset Kc g, changeCoefficientRing_doubleCoset f Kc g⟩

end Coefficients

section FixedVectors

variable {k M G V : Type*} [Field k] [Field M] [Algebra k M] [Group G]
  [TopologicalSpace G] [AddCommGroup V] [Module k V] (K : Subgroup G)
  (ρ : Representation k G V) (hρ : IsSmooth ρ)

@[simp] theorem fixedVectorsBaseChangeEquiv_tmul (m : M) (v : fixedVectors ρ K) :
    (fixedVectorsBaseChangeEquiv M ρ hρ K (m ⊗ₜ[k] v) : M ⊗[k] V) = m ⊗ₜ[k] (v : V) := rfl

variable (M) in
/-- The fixed-vector comparison respects the action of the level Hecke algebra under
coefficient change. -/
def FixedVectorsHeckeScalarExtensionStatement : Prop :=
  ∀ (a : LevelHeckeAlgebra k K) (t : M ⊗[k] fixedVectors ρ K),
    fixedVectorsBaseChangeEquiv M ρ hρ K ((heckeAct ρ K K a).baseChange M t) =
      changeCoefficientRing K (algebraMap k M) a • fixedVectorsBaseChangeEquiv M ρ hρ K t

theorem fixedVectorsBaseChangeEquiv_hecke : FixedVectorsHeckeScalarExtensionStatement M K ρ hρ := by
  intro a t
  induction t using TensorProduct.inductionOn with
  | tmul m v =>
    apply Subtype.ext
    simp only [LinearMap.baseChange_tmul, fixedVectorsBaseChangeEquiv_tmul]
    let b : HeckeSpace k K K := a
    change m ⊗ₜ[k] (heckeAct ρ K K b v : V) =
      (heckeAct (baseChangeRepresentation M ρ) K K (mapHeckeSpace K (algebraMap k M) b)
        (fixedVectorsBaseChangeEquiv M ρ hρ K (m ⊗ₜ[k] v)) : M ⊗[k] V)
    rw [heckeAct_apply, heckeAct_apply]
    change m ⊗ₜ[k] (b.val.sum fun q r => r • ρ (Quotient.out q : G) v) =
      (Finsupp.mapRange (algebraMap k M) (map_zero _) b.val).sum
        fun q r => r • baseChangeRepresentation M ρ (Quotient.out q : G)
          ((fixedVectorsBaseChangeEquiv M ρ hρ K (m ⊗ₜ[k] v)) : M ⊗[k] V)
    simp only [fixedVectorsBaseChangeEquiv_tmul, baseChangeRepresentation_apply_tmul]
    let term : (G ⧸ K) → M → M ⊗[k] V := fun q r => r • (m ⊗ₜ[k] ρ (Quotient.out q : G) v)
    change _ = (Finsupp.mapRange (algebraMap k M) (map_zero _) b.val).sum term
    rw [Finsupp.sum_mapRange_index (f := algebraMap k M) (g := b.val) (h := term)
      (fun q => show term q 0 = 0 from zero_smul M _)]
    simp only [term, Finsupp.sum, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      IsScalarTower.algebraMap_smul]
  | add s t hs ht => simp only [map_add, smul_add, hs, ht]

end FixedVectors

end Langlands.Shimura.LevelHecke
