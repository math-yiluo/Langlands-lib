import Langlands.Endoscopy.Tempered.SignedCycleModelsStatement
import Langlands.Endoscopy.Tempered.BlockRegroupingProof
import Langlands.Representation.Tensor.FiniteRegrouping
import Langlands.Representation.Tensor.ExternalSubquotient
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Smooth.Schur.Proof

/-! # Repeated cycle models for a fixed class of signed Levi blocks: proof -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Whittaker FiniteTensor

universe i g v h x

namespace SignedCycleModels

section Fixed

/-- A class of an external product of irreducible factors that is fixed by a
coordinatewise automorphism extends to each factor. -/
private theorem fixedFactors {L : Type h} [Group L] {X : Type x} [AddCommGroup X] [Module ℂ X]
    (s : L ≃* L) {ι : Type i} [Fintype ι] [DecidableEq ι]
    {H : ι → Type g} [∀ j, Group (H j)] (α : L ≃* (∀ j, H j)) (θ : ∀ j, H j ≃* H j)
    (hα : ∀ z j, α (s z) j = θ j (α z j))
    {V : ι → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (H j) (V j)) (π : Representation ℂ L X)
    (e : π.Equiv ((external ρ).comp α.toMonoidHom))
    (hir : ∀ j, (ρ j).IsIrreducible) (A : Representation.Equiv (π.comp s.symm.toMonoidHom) π)
    (j : ι) : Nonempty (Extension (θ j) (ρ j)) := by
  let ρ' : ∀ k, Representation ℂ (H k) (V k) := fun k => (ρ k).comp (θ k).toMonoidHom
  have hir' (k) : (ρ' k).IsIrreducible := Induction.isIrreducible_comp_of_surjective
    (ρ k) (θ k).toMonoidHom (θ k).surjective (hir k)
  have heq (z : L) : external ρ' (α z) = external ρ (α (s z)) := by
    rw [show α (s z) = fun k => θ k (α z k) from funext (hα z)]
    rfl
  have hprod : Nonempty ((external ρ).Equiv (external ρ')) := by
    refine ⟨Representation.Equiv.mk ((e.symm.toLinearEquiv.trans A.toLinearEquiv).trans
      e.toLinearEquiv) ?_⟩
    intro a
    obtain ⟨z, rfl⟩ := α.surjective a
    apply LinearMap.ext
    intro y
    have h1 : e.symm (external ρ (α z) y) = π z (e.symm y) :=
      LinearMap.congr_fun (e.symm.isIntertwining' z) y
    have h2 : A (π z (e.symm y)) = π (s z) (A (e.symm y)) := by
      have hA := LinearMap.congr_fun (A.isIntertwining' (s z)) (e.symm y)
      change A (π (s.symm (s z)) (e.symm y)) = π (s z) (A (e.symm y)) at hA
      rwa [s.symm_apply_apply] at hA
    have h3 : e (π (s z) (A (e.symm y))) = external ρ (α (s z)) (e (A (e.symm y))) :=
      LinearMap.congr_fun (e.isIntertwining' (s z)) (A (e.symm y))
    change e (A (e.symm (external ρ (α z) y))) = external ρ' (α z) (e (A (e.symm y)))
    rw [h1, h2, h3, heq]
  obtain ⟨ep⟩ := hprod
  have hs := isSubquotient_factor_of_external ρ ρ' hir'
    (WeylBranchPieces.IsSubquotient.of_equiv ep) j
  exact CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient (hir j) (hir' j) hs

end Fixed

section Rotation
variable {G : Type g} [Group G] {m : ℕ}
  {Y : Fin (m + 1) → Type v} [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ (Y k)]

/-- Rotation of a cycle, twisted by `t` at the last output. -/
private def rotate (m : ℕ) (t : G ≃* G) : (Fin (m + 1) → G) ≃* (Fin (m + 1) → G) where
  toEquiv := (reindexGroup (fun _ => G) (finRotate (m + 1))).toEquiv.trans
    (Equiv.piCongrRight fun k => (if k = Fin.last m then t else MulEquiv.refl _).toEquiv)
  map_mul' a b := by
    funext k
    exact map_mul (if k = Fin.last m then t else MulEquiv.refl _) _ _

private theorem rotate_apply (t : G ≃* G) (a : Fin (m + 1) → G) (k : Fin (m + 1)) :
    rotate m t a k = if k = Fin.last m then t (a (finRotate (m + 1) k))
      else a (finRotate (m + 1) k) := by
  change (if k = Fin.last m then t else MulEquiv.refl _) (a (finRotate (m + 1) k)) = _
  split <;> rfl

/-- Undo the permutation on the source and then detect irreducible factors. -/
private theorem arrows (t : G ≃* G) (R : ∀ k, Representation ℂ G (Y k))
    (hir : ∀ k, (R k).IsIrreducible) (A : Extension (rotate m t) (external R))
    (k : Fin (m + 1)) : Nonempty ((R (finRotate (m + 1) k)).Equiv
      ((R k).comp (if k = Fin.last m then t else MulEquiv.refl _).toMonoidHom)) := by
  let σ := finRotate (m + 1)
  let P := reindexGroup (fun _ => G) σ
  let δ := fun j => if j = Fin.last m then t else MulEquiv.refl G
  let R' : ∀ j, Representation ℂ G (Y j) := fun j => (R j).comp (δ j).toMonoidHom
  have hir' (j) : (R' j).IsIrreducible :=
    Induction.isIrreducible_comp_of_surjective _ _ (δ j).surjective (hir j)
  let e := reindexEquiv σ R
  have he (a : Fin (m + 1) → G) : external R (rotate m t (P.symm a)) = external R' a := by
    have h : rotate m t (P.symm a) = fun j => δ j (a j) := by
      funext j
      change δ j (P (P.symm a) j) = _
      rw [P.apply_symm_apply]
    rw [h]
    rfl
  have hprod : Nonempty ((external (fun j => R (σ j))).Equiv (external R')) := by
    refine ⟨Representation.Equiv.mk (e.symm.toLinearEquiv.trans A.toLinearEquiv) ?_⟩
    intro a
    apply LinearMap.ext
    intro z
    have h1 : e.symm (external (fun j => R (σ j)) a z) = external R (P.symm a) (e.symm z) :=
      LinearMap.congr_fun (e.symm.isIntertwining' a) z
    have h2 : A (external R (P.symm a) (e.symm z)) =
        external R (rotate m t (P.symm a)) (A (e.symm z)) :=
      LinearMap.congr_fun (A.isIntertwining' (P.symm a)) (e.symm z)
    change A (e.symm (external (fun j => R (σ j)) a z)) = external R' a (A (e.symm z))
    rw [h1, h2, he]
  obtain ⟨f⟩ := hprod
  have hs := isSubquotient_factor_of_external (fun j => R (σ j)) R' hir'
    (WeylBranchPieces.IsSubquotient.of_equiv f) k
  exact CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient (hir _) (hir' k) hs

/-- An external product over a cycle extended by its twisted rotation is the
repeated product of its first slot, and the first slot extends to the twist. -/
private theorem repeated (t : G ≃* G) (R : ∀ k, Representation ℂ G (Y k))
    (hir : ∀ k, (R k).IsIrreducible) (hA : Nonempty (Extension (rotate m t) (external R))) :
    Nonempty ((external R).Equiv (external (fun _ : Fin (m + 1) => R 0))) ∧
      Nonempty (Extension t (R 0)) := by
  obtain ⟨A⟩ := hA
  have step (k : Fin m) : Nonempty ((R k.succ).Equiv (R k.castSucc)) := by
    have hr : finRotate (m + 1) k.castSucc = k.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last k).ne]
      simp
    have hk := arrows t R hir A k.castSucc
    rw [hr, ite_eq_right (Fin.castSucc_lt_last k).ne] at hk
    exact hk
  have link (k : Fin (m + 1)) : Nonempty ((R k).Equiv (R 0)) := by
    induction k using Fin.induction with
    | zero => exact ⟨Representation.Equiv.refl _⟩
    | succ k ih => exact ⟨(step k).some.trans ih.some⟩
  let P := fun k => (link k).some
  have hw := arrows t R hir A (Fin.last m)
  rw [finRotate_last, ite_eq_left rfl] at hw
  obtain ⟨Q⟩ := hw
  let T := Q.toLinearEquiv.trans (P (Fin.last m)).toLinearEquiv
  refine ⟨⟨FiniteTensorFiltration.externalCongr (σ := fun _ => R 0) P⟩,
    ⟨Representation.Equiv.mk T ?_⟩⟩
  intro a
  apply LinearMap.ext
  intro z
  change P _ (Q (R 0 a z)) = R 0 (t a) (P _ (Q z))
  have he : Q (R 0 a z) = R (Fin.last m) (t a) (Q z) :=
    LinearMap.congr_fun (Q.isIntertwining' a) z
  rw [he]
  exact LinearMap.congr_fun ((P _).isIntertwining' (t a)) (Q z)

end Rotation

section Chart
variable {I : Type i} {d : I → ℕ} {C : CycleCoordinates I} {n : Fin C.n → ℕ}
  {H : ℕ → Type g} [∀ r, Group (H r)] [∀ r, TopologicalSpace (H r)]
  (T : ∀ r, H r ≃ₜ* H r)

/-- The inverse of one coordinate of the chart: undo the optional flip and
identify the widths. -/
private def coord {r s : ℕ} (h : r = s) (e : ZMod 2) : H s ≃ₜ* H r := by
  subst s
  exact if e = 0 then ContinuousMulEquiv.refl _ else (T r).symm

private theorem coord_apply {r s : ℕ} (h : r = s) (e : ZMod 2) (a : H r) :
    coord T h e (flipBy (T s) e (cast (congrArg H h) a)) = a := by
  subst s
  by_cases he : e = 0 <;> simp [coord, flipBy, he]

private theorem coord_zero {r s : ℕ} (h : r = s) (x : H s) :
    cast (congrArg H h) (coord T h 0 x) = x := by
  subst s
  simp [coord]

private theorem coord_rank {r s : ℕ} (h : r = s) {e : ZMod 2} (he : e = 0)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (H r) V) (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ) :
    Module.finrank ℂ (functionals (N s) (χ s) (ρ.comp (coord T h e).toMonoidHom)) =
      Module.finrank ℂ (functionals (N r) (χ r) ρ) := by
  subst s
  subst e
  simp only [coord]
  rfl

private theorem flip_mem {r s : ℕ} (h : r = s) (e : ZMod 2)
    (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ)
    (hχ : ∀ r, PreservesCharacter (T r).toMonoidHom (N r) (χ r)) (a : N r) :
    flipBy (T s) e (cast (congrArg H h) a.val) ∈ N s := by
  subst s
  by_cases he : e = 0
  · simpa only [flipBy, he, ite_true, cast_eq] using a.property
  · simp only [flipBy, ite_eq_right he, cast_eq]
    change a.val ∈ (N r).comap (T r).toMonoidHom
    rw [(hχ r).1]
    exact a.property

/-- The tensor regrouping intertwines the original product with the iterated
product of the pullbacks along the inverse chart coordinates. -/
private theorem regroup (hd : ∀ j k, d (C.pos ⟨j,k⟩) = n j)
    (β : (∀ k, H (d k)) ≃ₜ* (∀ j, Fin (C.m j + 1) → H (n j)))
    (hβ : ∀ a j k, β a j k = flipBy (T (n j)) (C.change j k)
      (cast (congrArg H (hd j k)) (a (C.pos ⟨j,k⟩))))
    {L : Type h} [Group L] (α : L ≃* (∀ k, H (d k)))
    {V : I → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (ρ : ∀ k, Representation ℂ (H (d k)) (V k)) :
    let τ : ∀ j k, Representation ℂ (H (n j)) (V (C.pos ⟨j,k⟩)) := fun j k =>
      (ρ (C.pos ⟨j,k⟩)).comp (coord T (hd j k) (C.change j k)).toMonoidHom
    Nonempty (Representation.Equiv ((external ρ).comp α.toMonoidHom)
      ((external (fun j => external (τ j))).comp (α.trans β.toMulEquiv).toMonoidHom)) := by
  intro τ
  let f := regroupEquiv C.pos ρ
  let R := fun j => external (fun k => ρ (C.pos ⟨j,k⟩))
  let P := regroupGroup (fun k => H (d k)) C.pos
  have h (a : ∀ k, H (d k)) : external R (P a) = external (fun j => external (τ j)) (β a) := by
    have he : P a = fun j k => coord T (hd j k) (C.change j k) (β a j k) := by
      funext j k
      rw [hβ, coord_apply]
      rfl
    rw [he]
    rfl
  refine ⟨Representation.Equiv.mk f.toLinearEquiv ?_⟩
  intro z
  have he := f.isIntertwining' (P (α z))
  change f.toLinearMap.comp (external ρ (P.symm (P (α z)))) =
    (external R (P (α z))).comp f.toLinearMap at he
  rw [P.symm_apply_apply, h] at he
  exact he

end Chart

end SignedCycleModels

open SignedCycleModels in
set_option maxHeartbeats 2000000 in
/-- Proof of `SignedCycleModelsStatement`. -/
theorem signedCycleModels : SignedCycleModelsStatement.{i,g,v,h,x} := by
  classical
  intro I _ d σ size ε H _ _ _ _ _ _ _ _ T hT S
  obtain ⟨C, n, hd, _, _, hsign, hpos, hpar, _, hdata⟩ :=
    blockRegrouping.{i,g,0} d σ size ε
  obtain ⟨β, hβ, hrot, hμ, haxes⟩ := (hdata T hT).2
  let t := fun j => if C.sign j = 0 then MulEquiv.refl _ else (T (n j)).toMulEquiv
  let θ := fun j => rotate (C.m j) (t j)
  let κ := fun j => coord T (hd j 0) (C.change j 0)
  have hθ (j) (a : Fin (C.m j + 1) → H (n j)) (k) :
      θ j a k = if k = Fin.last (C.m j) then
        flipBy (T (n j)) (C.sign j) (a (finRotate (C.m j + 1) k))
        else a (finRotate (C.m j + 1) k) := by
    dsimp only [θ]
    rw [rotate_apply]
    by_cases hs : C.sign j = 0
    · simp [t, flipBy, hs]
    · simp only [t, flipBy, ite_eq_right hs]
      rfl
  have hS (a) (j) : β (S a) j = θ j (β a j) := by
    funext k
    rw [hθ]
    dsimp only [S]
    rw [hrot]
    by_cases hk : k = Fin.last (C.m j)
    · rw [hk, finRotate_last]
    · rw [ite_eq_right hk, ite_eq_right hk]
  refine ⟨C, n, hd, β, θ, κ, hsign, hpos, hpar, ?_, hβ, hS, hθ, hμ, ?_, ?_⟩
  · intro j z
    dsimp only [κ]
    rw [(hsign j).1]
    exact coord_zero T (hd j 0) z
  · intro N χ hχ
    refine ⟨?_, haxes N χ hχ⟩
    intro a j k _
    rw [hβ]
    exact flip_mem T (hd j k) (C.change j k) N χ hχ (a (C.pos ⟨j,k⟩))
  intro L _ s α hα V _ _ ρ hρ X _ _ π e A τ R
  let b := α.trans β.toMulEquiv
  let Q : ∀ j k, Representation ℂ (H (n j)) (V (C.pos ⟨j,k⟩)) :=
    fun j k => (ρ (C.pos ⟨j,k⟩)).comp (coord T (hd j k) (C.change j k)).toMonoidHom
  let P := fun j => external (Q j)
  have hQ (j k) : IsAdmissible (Q j k) ∧ (Q j k).IsIrreducible := by
    let f := coord T (hd j k) (C.change j k)
    exact ⟨isAdmissible_comp_continuousMulEquiv _ f (hρ _).1,
      Induction.isIrreducible_comp_of_surjective _ _ f.surjective (hρ _).2⟩
  have hP (j) : (P j).IsIrreducible := by
    let _ : ∀ k, (Q j k).IsIrreducible := fun k => (hQ j k).2
    exact isIrreducible_external (Q j) fun k φ =>
      (admissibleSchur_scalarEndomorphism _ (hQ j k).1 (hQ j k).2 φ).exists
  have hb (z j) : b (s z) j = θ j (b z j) := by
    change β (α (s z)) j = θ j (β (α z) j)
    rw [hα, hS]
  obtain ⟨e'⟩ := regroup T hd β hβ α ρ
  let f := e.trans e'
  have hf (j) : Nonempty (Extension (θ j) (P j)) := fixedFactors s b θ hb P π f hP A j
  have hlink (j) : Nonempty ((P j).Equiv (R j)) ∧ Nonempty (Extension (t j) (τ j)) :=
    repeated (t j) (Q j) (fun k => (hQ j k).2) (hf j)
  constructor
  · let D := FiniteTensorFiltration.externalCongr (ρ := P) (σ := R)
      (fun j => (hlink j).1.some)
    refine ⟨f.trans (Representation.Equiv.mk D.toLinearEquiv ?_)⟩
    intro z
    exact D.isIntertwining' (b z)
  intro j
  have hj : IsAdmissible (τ j) ∧ (τ j).IsIrreducible := hQ j 0
  refine ⟨hj.1, hj.2, isAdmissible_external _ (fun _ => hj.1), ?_, (hlink j).2, ?_⟩
  · let _ : (τ j).IsIrreducible := hj.2
    exact isIrreducible_external (fun _ : Fin (C.m j + 1) => τ j) fun _ φ =>
      (admissibleSchur_scalarEndomorphism _ hj.1 hj.2 φ).exists
  · intro N χ k
    exact coord_rank T (hd j 0) (hsign j).1 (ρ k) N χ

end Langlands.Endoscopy.Tempered
