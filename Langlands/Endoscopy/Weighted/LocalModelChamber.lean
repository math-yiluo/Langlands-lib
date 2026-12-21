import Langlands.Endoscopy.Weighted.LocalModel
import Langlands.GroupScheme.Reductive.RegularCocharacterPinning
import Langlands.LinearAlgebra.RootDatumBasedCorrection
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.Endoscopy.DualRootDatum

/-! # Regular invariant directions and a universe copy of a based datum -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LocalModel

open Nonstandard IsAddIndecomposable

section Directions

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}

/-- From the two invariant directions of a Levi, a large multiple of the first plus the
second is an invariant functional nonvanishing on all roots whose signs refine those of
the first direction. -/
theorem exists_regular_direction (h : LeviDirections σ M) :
    ∃ z l : D.X →ₗ[ℤ] ℤ, (∀ g x, z ((σ g).weightEquiv x) = z x) ∧
      (∀ g x, l ((σ g).weightEquiv x) = l x) ∧ (∀ i, i ∈ M ↔ z (D.datum.root i) = 0) ∧
      (∀ i, l (D.datum.root i) ≠ 0) ∧
      ∀ i, z (D.datum.root i) ≠ 0 → (0 < l (D.datum.root i) ↔ 0 < z (D.datum.root i)) := by
  classical
  obtain ⟨⟨z, hz, hM⟩, y, hy, hyM⟩ := h
  let := Fintype.ofFinite D.I
  let n : ℤ := ∑ i, |y (D.datum.root i)| + 1
  have hb (i : D.I) : |y (D.datum.root i)| < n := by
    have := Finset.single_le_sum (f := fun j => |y (D.datum.root j)|)
      (fun j _ => abs_nonneg (y (D.datum.root j))) (Finset.mem_univ i)
    dsimp [n]
    omega
  refine ⟨z, n • z + y, hz, ?_, hM, ?_, ?_⟩
  · intro g x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hz, hy]
  · intro i hzero
    have hlo := neg_abs_le (y (D.datum.root i))
    have hhi := le_abs_self (y (D.datum.root i))
    have hbi := hb i
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
    rcases lt_trichotomy (z (D.datum.root i)) 0 with hneg | hz0 | hpos
    · have : z (D.datum.root i) ≤ -1 := by omega
      nlinarith
    · exact hyM i ((hM i).2 hz0) (by simpa [hz0] using hzero)
    · have : 1 ≤ z (D.datum.root i) := by omega
      nlinarith
  · intro i hi
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hlo := neg_abs_le (y (D.datum.root i))
    have hhi := le_abs_self (y (D.datum.root i))
    have hbi := hb i
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · have : z (D.datum.root i) ≤ -1 := by omega
      constructor <;> intro h <;> nlinarith
    · have : 1 ≤ z (D.datum.root i) := by omega
      constructor <;> intro h <;> nlinarith

/-- An invariant functional nonvanishing on all roots defines a base whose positive roots are
those where it is positive; the base is preserved by the action. -/
theorem exists_invariant_base (l : D.X →ₗ[ℤ] ℤ) (hl : ∀ i, l (D.datum.root i) ≠ 0)
    (hinv : ∀ g x, l ((σ g).weightEquiv x) = l x) :
    ∃ B : D.datum.Base, (∀ i, B.IsPos i ↔ 0 < l (D.datum.root i)) ∧
      ∀ g, σ g ∈ basedAutomorphisms D.datum B := by
  classical
  let P := D.datum
  let := Fintype.ofFinite D.I
  let f : D.Y := P.flip.toPerfPair.symm l
  have he : P.flip.toLinearMap f = l := P.flip.toPerfPair.apply_symm_apply l
  have hf (i : D.I) : P.root' i f ≠ 0 := by
    change (P.flip.toLinearMap f) (P.root i) ≠ 0
    rw [he]
    exact hl i
  obtain ⟨B, hB⟩ := Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support P f hf
  rw [he] at hB
  have hsimple (j : D.I) (hj : j ∈ B.support) : 0 < l (P.root j) := by
    have hj' : j ∈ (B.support : Set D.I) := hj
    rw [hB] at hj'
    exact baseOf_subset_pos _ _ hj'
  have hforward (j : D.I) (hj : B.IsPos j) : 0 < l (P.root j) := by
    apply hj.induction_on_add
    · exact hsimple
    · intro a c w hw ha hc
      rw [hw, map_add]
      exact add_pos ha (hsimple c hc)
  have hpos (i : D.I) : B.IsPos i ↔ 0 < l (P.root i) := by
    refine ⟨hforward i, fun hi => ?_⟩
    let := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg B i with hp | hn
    · exact hp
    · have hneg := hforward (-i) hn
      have heq : P.root (-i) = -P.root i := by simp
      rw [heq, map_neg] at hneg
      omega
  refine ⟨B, hpos, fun g i => ?_⟩
  have hroot (j : D.I) : (σ g).weightEquiv (P.root j) = P.root ((σ g).indexEquiv j) :=
    (σ g).toHom.root_weightMap_apply P P j
  have hmem := Langlands.LinearAlgebra.RootDatumBasedCorrection.mem_baseOf_iff P
    (l : D.X →+ ℤ) (σ g) (fun j => by
      change 0 < l (P.root j) ↔ 0 < l (P.root ((σ g).indexEquiv j))
      rw [← hroot, hinv]) i
  change i ∈ (B.support : Set D.I) ↔ (σ g).indexEquiv i ∈ (B.support : Set D.I)
  rw [hB]
  exact hmem

end Directions

section Copy

/-- A root pairing is isomorphic to its transport along an index bijection and two linear
equivalences. -/
def mapEquiv {I R M N I₂ M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    (P : RootPairing I R M N) (e : I ≃ I₂) (f : M ≃ₗ[R] M₂) (g : N ≃ₗ[R] N₂) :
    RootPairing.Equiv P (P.map e f g) where
  weightMap := f.toLinearMap
  coweightMap := g.symm.toLinearMap
  indexEquiv := e
  weight_coweight_transpose := by
    ext ν x
    simp [RootPairing.map]
  root_weightMap := by
    ext j
    simp [RootPairing.map]
  coroot_coweightMap := by
    ext j
    simp [RootPairing.map]
  bijective_weightMap := f.bijective
  bijective_coweightMap := g.symm.bijective

theorem isReduced_map {I M N I₂ M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M₂] [AddCommGroup N₂] (P : RootDatum I M N) [P.IsReduced]
    (e : I ≃ I₂) (f : M ≃ₗ[ℤ] M₂) (g : N ≃ₗ[ℤ] N₂) : (P.map e f g).IsReduced := by
  refine ⟨fun i j h => ?_⟩
  have hroot (k : I₂) : (P.map e f g).root k = f (P.root (e.symm k)) := rfl
  rw [hroot, hroot] at h ⊢
  have h' : ¬ LinearIndependent ℤ ![P.root (e.symm i), P.root (e.symm j)] := by
    intro hli
    apply h
    have := hli.map' f.toLinearMap f.ker
    convert this using 1
    ext k
    fin_cases k <;> rfl
  rcases RootPairing.IsReduced.eq_or_eq_neg _ _ h' with h1 | h1
  · left
    rw [h1]
  · right
    rw [h1, map_neg]

universe u

variable (D : BasedDatum)

/-- The index set of the copy in universe `u`. -/
abbrev CopyI := ULift.{u} (Fin (Nat.card D.I))

/-- The character lattice of the copy in universe `u`. -/
abbrev CopyX := ULift.{u} (Fin (Module.finrank ℤ D.X) → ℤ)

/-- The cocharacter lattice of the copy in universe `u`. -/
abbrev CopyY := ULift.{u} (Fin (Module.finrank ℤ D.Y) → ℤ)

/-- Enumerate the indices. -/
def indexCopy : D.I ≃ CopyI.{u} D :=
  (Finite.equivFin D.I).trans Equiv.ulift.symm

/-- Coordinates on the character lattice. -/
def weightCopy : D.X ≃ₗ[ℤ] CopyX.{u} D :=
  (Module.finBasis ℤ D.X).equivFun.trans ULift.moduleEquiv.symm

/-- Coordinates on the cocharacter lattice. -/
def coweightCopy : D.Y ≃ₗ[ℤ] CopyY.{u} D :=
  (Module.finBasis ℤ D.Y).equivFun.trans ULift.moduleEquiv.symm

/-- The root datum transported to the universe `u` copy. -/
def copyDatum : RootDatum (CopyI.{u} D) (CopyX.{u} D) (CopyY.{u} D) :=
  D.datum.map (indexCopy D) (weightCopy D) (coweightCopy D)

/-- The identification of the root datum with its copy. -/
def copyEquiv : RootPairing.Equiv D.datum (copyDatum.{u} D) :=
  mapEquiv D.datum (indexCopy D) (weightCopy D) (coweightCopy D)

/-- A copy of a root datum with a prescribed base, with all three types in universe `u`. -/
def copy (B : D.datum.Base) : BasedDatum.{u, u, u} where
  I := CopyI.{u} D
  X := CopyX.{u} D
  Y := CopyY.{u} D
  datum := copyDatum.{u} D
  reduced := isReduced_map D.datum _ _ _
  base := B.map (copyEquiv.{u} D)

/-- The identification of the datum with the datum of the copy. -/
def toCopy (B : D.datum.Base) : RootPairing.Equiv D.datum (copy.{u} D B).datum :=
  copyEquiv.{u} D

end Copy

section Transport

variable {J J' M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]
  [AddCommGroup N'] {P : RootDatum J M N} {P' : RootDatum J' M' N'}

/-- An equivalence of root data is determined by its weight map. -/
theorem equiv_ext_of_weightMap (f g : RootPairing.Equiv P P')
    (h : ∀ x, f.weightMap x = g.weightMap x) : f = g := by
  have hw : f.weightMap = g.weightMap := LinearMap.ext h
  ext x
  · exact h x
  · refine LinearEquiv.injective P.flip.toPerfPair ?_
    simp_rw [← RootPairing.Hom.weight_coweight_transpose_apply]
    exact congrFun (congrArg DFunLike.coe (congrArg LinearMap.dualMap hw))
      (P'.flip.toPerfPair x)
  · refine P'.root.injective ?_
    simp_rw [← RootPairing.Hom.root_weightMap_apply]
    exact h (P.root x)

/-- Conjugation of automorphisms by an equivalence of root data, in arbitrary universes. -/
def transportAut (e : RootPairing.Equiv P P') : P.Aut →* P'.Aut where
  toFun x := e.comp (x.comp (RootPairing.Equiv.symm P P' e))
  map_one' := by
    apply equiv_ext_of_weightMap
    intro y
    change e.weightEquiv (e.weightEquiv.symm y) = y
    exact LinearEquiv.apply_symm_apply _ _
  map_mul' x z := by
    apply equiv_ext_of_weightMap
    intro y
    change e.weightEquiv (x.weightEquiv (z.weightEquiv (e.weightEquiv.symm y))) =
      e.weightEquiv (x.weightEquiv (e.weightEquiv.symm
        (e.weightEquiv (z.weightEquiv (e.weightEquiv.symm y)))))
    rw [LinearEquiv.symm_apply_apply]

theorem transportAut_weightEquiv (e : RootPairing.Equiv P P') (x : P.Aut) (y : M) :
    (transportAut e x).weightEquiv (e.weightEquiv y) = e.weightEquiv (x.weightEquiv y) := by
  change e.weightEquiv (x.weightEquiv (e.weightEquiv.symm (e.weightEquiv y))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem transportAut_indexEquiv (e : RootPairing.Equiv P P') (x : P.Aut) (a : J) :
    (transportAut e x).indexEquiv (e.indexEquiv a) = e.indexEquiv (x.indexEquiv a) := by
  change e.indexEquiv (x.indexEquiv (e.indexEquiv.symm (e.indexEquiv a))) = _
  rw [Equiv.symm_apply_apply]

/-- Transport preserves based automorphisms for the transported base. -/
theorem transportAut_mem [Finite J] (e : RootPairing.Equiv P P') (B : P.Base) {x : P.Aut}
    (hx : x ∈ basedAutomorphisms P B) :
    transportAut e x ∈ basedAutomorphisms P' (B.map e) := by
  classical
  intro i
  obtain ⟨a, rfl⟩ := e.indexEquiv.surjective i
  rw [transportAut_indexEquiv, RootPairing.Base.support_map_eq]
  simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
  exact hx a

end Transport

section CopyAction

universe u

variable {Γ : Type*} [Group Γ] {D : BasedDatum} (σ : Γ →* D.datum.Aut) (B : D.datum.Base)

/-- The action on the copy, based for the transported base. -/
def copyAction (hB : ∀ g, σ g ∈ basedAutomorphisms D.datum B) :
    Γ →* basedAutomorphisms (copy.{u} D B).datum (copy.{u} D B).base :=
  ((transportAut (toCopy.{u} D B)).comp σ).codRestrict _
    (fun g => transportAut_mem (toCopy.{u} D B) B (hB g))

theorem copyAction_weightEquiv (hB : ∀ g, σ g ∈ basedAutomorphisms D.datum B) (g : Γ)
    (x : D.X) :
    (copyAction.{u} σ B hB g).val.weightEquiv ((toCopy.{u} D B).weightEquiv x) =
      (toCopy.{u} D B).weightEquiv ((σ g).weightEquiv x) :=
  transportAut_weightEquiv _ _ _

end CopyAction

end Langlands.Endoscopy.Weighted.LocalModel
