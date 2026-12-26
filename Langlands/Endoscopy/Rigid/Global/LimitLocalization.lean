import Langlands.Endoscopy.Rigid.Global.DivisorDescent

/-! # Localization on the global cocharacter group

Evaluation of the absolute map on the finite representatives in the
colimit of Kaletha, *Global rigid inner forms*, §3.7, Lemma 3.7.2.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData Finsupp Galois

namespace PlaceSystem.IsLift

universe u v w t v' w'

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X] {V' : Type v'} {X' : Type w'} [MulAction Γ X']
  {P : PlaceSystem Γ V X} {Q : PlaceSystem Γ V' X'} {b : V → V'} {s : X → X'}
  {C : CocharacterData Γ Y} (h : P.IsLift Q C b s)

theorem localize_at (hb : Function.Injective b) (v : V) {a : X'} (ha : s (P.dot v) = a)
    (he : C.augmentationAt (P.dot v) = C.augmentationAt a)
    (r : Transporters Γ (P.dot v)) (r' : Transporters Γ a) (x : C.plus P.chosen) :
    C.localize Q.chosen r' (h.transition x) =
      Submodule.quotEquivOfEq _ _ he (C.localize P.chosen r x) := by
  subst a
  have e := DFunLike.congr_fun (h.localize_transition hb v r r') x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at e
  rw [e]
  generalize C.localize P.chosen r x = y
  obtain ⟨y, rfl⟩ := (C.augmentationAt (P.dot v)).mkQ_surjective y
  rfl

theorem localize_outside {v : V'} (hv : v ∉ Set.range b) (r : Transporters Γ (Q.dot v))
    (x : C.plus P.chosen) : C.localize Q.chosen r (h.transition x) = 0 := by
  rcases x with ⟨_, f, hf, rfl⟩
  change lsum ℤ (C.term r) (lmapDomain Y ℤ s f) = 0
  have hsum : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← hsum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [lmapDomain_apply, mapDomain_single, lsum_single]
  apply C.term_of_miss
  rw [Q.hits_iff, h.base]
  exact fun e => hv ⟨_, e⟩

end PlaceSystem.IsLift

universe u t

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y] (coeff : CocharacterData Gal(AlgebraicClosure F/F) Y)

/-- Global rigid cocharacter group in absolute positions. -/
abbrev GlobalPlusTor := coeff.PlusTor (absoluteSystem ι).chosen

/-- Localization at a single chosen place, using its absolute decomposition group. -/
def cocharacterLocalization (v : Place F) :
    GlobalPlusTor ι coeff →ₗ[ℤ] coeff.LocalTor ((absoluteSystem ι).dot v) :=
  coeff.localizeTor (absoluteSystem ι).chosen ((absoluteSystem ι).dot v)

namespace Index

variable {coeff} {i : Index F} (h : i.Splits coeff)

include h in
theorem augmentationAt_eq (v : ↥i.places) :
    coeff.augmentationAt ((i.placeSystem ι).dot v) =
      coeff.augmentationAt ((absoluteSystem ι).dot v.val) := by
  apply le_antisymm
  · have he := (h.absolute ι).isLift.respects.augmentationAt_le ((i.placeSystem ι).dot v)
    rw [PlaceSystem.lift_dot] at he
    exact he
  · apply Submodule.span_le.mpr
    rintro d ⟨σ, y, hσ, hy, rfl⟩
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ι v.val σ).mp hσ
    exact Submodule.subset_span ⟨_, y, i.placeSystem_decomp ι v τ, hy, rfl⟩

/-- The identity on coefficients identifies the two local quotients. -/
def localEquiv (v : ↥i.places) :
    coeff.LocalPlus ((i.placeSystem ι).dot v) ≃ₗ[ℤ] coeff.LocalPlus ((absoluteSystem ι).dot v.val) :=
  Submodule.quotEquivOfEq _ _ (augmentationAt_eq ι h v)

theorem cocharacterLocalization_toAbsolute (v : ↥i.places)
    (x : coeff.PlusTor (i.placeSystem ι).chosen) :
    cocharacterLocalization ι coeff v.val (onTorsion (toAbsolute ι h) x) =
      onTorsion (localEquiv ι h v).toLinearMap
        (coeff.localizeTor (i.placeSystem ι).chosen ((i.placeSystem ι).dot v) x) := by
  let H := (h.absolute ι).isLift
  exact Subtype.ext (H.localize_at Subtype.val_injective v (H.dot v)
    (augmentationAt_eq ι h v) (Transporters.choose _ _) (Transporters.choose _ _) x.val)

theorem cocharacterLocalization_outside {v : Place F} (hv : v ∉ i.places)
    (x : coeff.PlusTor (i.placeSystem ι).chosen) :
    cocharacterLocalization ι coeff v (onTorsion (toAbsolute ι h) x) = 0 := by
  have he : v ∉ Set.range (Subtype.val : ↥i.places → Place F) := by
    rintro ⟨w, rfl⟩
    exact hv w.property
  exact Subtype.ext ((h.absolute ι).isLift.localize_outside he (Transporters.choose _ _) x.val)

end Index

namespace Tower.Admissible

variable {ι coeff} {T : Tower F} (hs : ∀ n, (T.stage n).Splits coeff) (hT : T.Admissible ι)

theorem cocharacterLocalization_of (n : ℕ) (v : ↥(T.stage n).places)
    (x : coeff.PlusTor ((T.stage n).placeSystem ι).chosen) :
    cocharacterLocalization ι coeff v.val
      (hT.limitEquiv hs (Module.DirectLimit.of ℤ ℕ _ (torsionTransition ι hs) n x)) =
      onTorsion (Index.localEquiv ι (hs n) v).toLinearMap
        (coeff.localizeTor ((T.stage n).placeSystem ι).chosen (((T.stage n).placeSystem ι).dot v) x) := by
  rw [hT.limitEquiv_of, Index.cocharacterLocalization_toAbsolute]

include hT hs in
theorem finite_support (x : GlobalPlusTor ι coeff) :
    {v | cocharacterLocalization ι coeff v x ≠ 0}.Finite := by
  obtain ⟨n, y, rfl⟩ := hT.exists_toAbsolute_torsion hs x
  exact (T.stage n).places.finite_toSet.subset fun v hv =>
    Classical.byContradiction fun he => hv (Index.cocharacterLocalization_outside ι (hs n) he y)

end Tower.Admissible

end Langlands.Endoscopy.Rigid.Global
