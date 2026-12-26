import Langlands.Endoscopy.Rigid.Global.PlaceProjection
import Mathlib.Algebra.Colimit.Module

/-! # Descent of rigid cocharacter classes to a finite level

The absolute group is exhausted by the finite images along every admissible
splitting tower. This includes the torsion part used in Kaletha, *Global
rigid inner forms*, §3.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData Finsupp

namespace PlaceSystem.Projection

universe u v w t v' w'

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X] {V' : Type v'} {X' : Type w'} [MulAction Γ X']
  {P : PlaceSystem Γ V X} {Q : PlaceSystem Γ V' X'} {b : V → V'}
  {C : CocharacterData Γ Y} (p : P.Projection Q b)

/-- Projection carries the numerator into the finite numerator if all positions
of the support lie over the smaller base. -/
theorem map_numerator {f : X' →₀ Y} (hf : f ∈ C.numerator Q.chosen)
    (hb : ∀ x ∈ f.support, Q.base x ∈ Set.range b) :
    mapDomain p.pos f ∈ C.numerator P.chosen := by
  refine C.mem_numerator.mpr ⟨(CocharacterData.degree_mapDomain p.pos f).trans hf.1, ?_⟩
  change lmapDomain Y ℤ p.pos f ∈ C.supportedMod P.chosen
  have hsum : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [lmapDomain_apply, mapDomain_single]
  by_cases h : x ∈ Q.chosen
  · obtain ⟨v, hv⟩ := hb x hx
    have he : x = Q.dot (b v) := by
      rw [hv]
      obtain ⟨u, rfl⟩ := h
      rw [Q.base_dot]
    rw [he, p.dot]
    intro z hz
    rw [single_eq_of_ne (show z ≠ P.dot v from fun e => hz ⟨v, e.symm⟩)]
    exact C.inner.zero_mem
  · exact C.single_mem_supportedMod _ _ _ (hf.2 x h)

theorem lift_project (h : P.Compatible Q C b) (f : X' →₀ Y) (hf : f ∈ C.numerator Q.chosen)
    (hb : ∀ x ∈ f.support, Q.base x ∈ Set.range b) :
    h.isLift.transition (C.divisorClass P.chosen _ (p.map_numerator hf hb)) =
      C.divisorClass Q.chosen f hf := by
  apply Subtype.ext
  change (C.relations X').mkQ (lmapDomain Y ℤ (P.lift Q b) (lmapDomain Y ℤ p.pos f)) =
    (C.relations X').mkQ f
  have hsum : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← hsum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [lmapDomain_apply, mapDomain_single]
  obtain ⟨v, hv⟩ := hb x hx
  by_cases hd : x ∈ Q.chosen
  · have he : x = Q.dot (b v) := by
      rw [hv]
      obtain ⟨u, rfl⟩ := hd
      rw [Q.base_dot]
    rw [he, p.dot, lift_dot]
  obtain ⟨σ, hσ⟩ := Q.transitive x
  rw [← hv] at hσ
  have hs := h.isLift.respects σ (P.dot v)
  rw [lift_dot, hσ, ← p.dot v, ← p.smul, hσ] at hs
  exact (hs.single_eq (hf.2 x hd)).symm

end PlaceSystem.Projection

namespace Tower

open Galois

universe u t

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {Y : Type t} [AddCommGroup Y] {coeff : CocharacterData Gal(AlgebraicClosure F/F) Y}
  (T : Tower F)

/-- The cofinal tail starting at a specified level. -/
def fromStage (m : ℕ) : Tower F where
  stage n := T.stage (m + n)
  mono h := T.mono (Nat.add_le_add_left h m)
  covers i := by
    obtain ⟨n, hn⟩ := T.covers i
    exact ⟨n, Index.trans hn (T.mono (Nat.le_add_left n m))⟩

variable {T}

theorem Admissible.fromStage (hT : T.Admissible ι) (m : ℕ) : (T.fromStage m).Admissible ι :=
  fun n => hT (m + n)

variable (T) in
omit [NumberField F] in
theorem exists_splitting_tail {i : Index F} (hi : i.Splits coeff) :
    ∃ m, ∀ n, ((T.fromStage m).stage n).Splits coeff := by
  obtain ⟨m, hm⟩ := T.covers i
  exact ⟨m, fun n => hi.mono (Index.trans hm (T.mono (Nat.le_add_right m n)))⟩

theorem Admissible.exists_toAbsolute (hT : T.Admissible ι)
    (hs : ∀ n, (T.stage n).Splits coeff) (x : coeff.plus (absoluteSystem ι).chosen) :
    ∃ n y, Index.toAbsolute ι (hs n) y = x := by
  classical
  rcases x with ⟨_, f, hf, rfl⟩
  obtain ⟨n, hn⟩ := T.covers ((T.stage 0).withPlaces
    (f.support.image (absoluteSystem ι).base))
  have hb (w : AbsolutePlaces ι) (hw : w ∈ f.support) :
      (absoluteSystem ι).base w ∈ Set.range (Subtype.val : ↥(T.stage n).places → Place F) :=
    ⟨⟨_, hn.2 (Finset.mem_image_of_mem _ hw)⟩, rfl⟩
  let p := Index.placeProjection (hT n).2.2.2.2.2.1
  exact ⟨n, _, p.lift_project ((hs n).absolute ι) f hf hb⟩

theorem Admissible.exists_toAbsolute_torsion (hT : T.Admissible ι)
    (hs : ∀ n, (T.stage n).Splits coeff) (x : coeff.PlusTor (absoluteSystem ι).chosen) :
    ∃ n y, onTorsion (Index.toAbsolute ι (hs n)) y = x := by
  obtain ⟨n, y, hy⟩ := hT.exists_toAbsolute hs x.val
  refine ⟨n, ⟨y, ?_⟩, Subtype.ext hy⟩
  obtain ⟨m, hm⟩ := x.property
  refine ⟨m, ?_⟩
  change m.val • y = 0
  apply Index.toAbsolute_injective (hT n).2.2.2.2.2.1 (hs n)
  rw [map_smul, hy, map_zero]
  exact hm

variable (ι) (hs : ∀ n, (T.stage n).Splits coeff)

/-- Direct system on torsion over a tower splitting the coefficient action. -/
def torsionTransition (m n : ℕ) (hmn : m ≤ n) :
    coeff.PlusTor ((T.stage m).placeSystem ι).chosen →ₗ[ℤ]
      coeff.PlusTor ((T.stage n).placeSystem ι).chosen :=
  onTorsion (Index.transition ι (hs m) (T.mono hmn))

/-- The direct limit of the finite torsion groups of §3.7. -/
abbrev plusLimit := Module.DirectLimit
  (fun n => coeff.PlusTor ((T.stage n).placeSystem ι).chosen) (torsionTransition ι hs)

/-- Pass from the direct limit to the absolute cocharacter group. -/
def limitToAbsolute : plusLimit ι hs →ₗ[ℤ] coeff.PlusTor (absoluteSystem ι).chosen :=
  Module.DirectLimit.lift ℤ ℕ _ (torsionTransition ι hs)
    (fun n => onTorsion (Index.toAbsolute ι (hs n))) (by
      intro m n hmn x
      apply Subtype.ext
      exact DFunLike.congr_fun (Index.toAbsolute_transition ι (hs m) (T.mono hmn)) x.val)

theorem limitToAbsolute_of (n : ℕ) (x : coeff.PlusTor ((T.stage n).placeSystem ι).chosen) :
    limitToAbsolute ι hs (Module.DirectLimit.of ℤ ℕ _ (torsionTransition ι hs) n x) =
      onTorsion (Index.toAbsolute ι (hs n)) x := by
  unfold limitToAbsolute
  rw [Module.DirectLimit.lift_of]

variable {ι}

/-- The absolute torsion group realizes the direct limit for every admissible
splitting tower. -/
def Admissible.limitEquiv (hT : T.Admissible ι) :
    plusLimit ι hs ≃ₗ[ℤ] coeff.PlusTor (absoluteSystem ι).chosen :=
  LinearEquiv.ofBijective (limitToAbsolute ι hs) (by
    constructor
    · intro x y h
      obtain ⟨n, u, v, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ x y
      rw [limitToAbsolute_of, limitToAbsolute_of] at h
      exact congrArg _ (Subtype.ext (Index.toAbsolute_injective
        (hT n).2.2.2.2.2.1 (hs n) (congrArg Subtype.val h)))
    · intro x
      obtain ⟨n, y, hy⟩ := hT.exists_toAbsolute_torsion hs x
      exact ⟨_, (limitToAbsolute_of ι hs n y).trans hy⟩)

theorem Admissible.limitEquiv_of (hT : T.Admissible ι) (n : ℕ)
    (x : coeff.PlusTor ((T.stage n).placeSystem ι).chosen) :
    hT.limitEquiv hs (Module.DirectLimit.of ℤ ℕ _ (torsionTransition ι hs) n x) =
      onTorsion (Index.toAbsolute ι (hs n)) x :=
  limitToAbsolute_of ι hs n x

end Tower

end Langlands.Endoscopy.Rigid.Global
