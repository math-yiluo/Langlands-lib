import Langlands.Endoscopy.TransferFactor.ADataChangeSplitting
import Langlands.Endoscopy.TransferFactor.ChoiceExistenceStatement
import Langlands.Endoscopy.Cover.RootChiParameterProof
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.FieldTheory.Galois.Infinite

/-! # Root-field characters and a-data for a Galois lattice -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Auxiliary

open ADataChange LocalDuality Rigid TwistedConjugacy

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
  {a : X}

local notation "Γ" => K ≃ₐ[F] K

private theorem translate {u : Kˣ} (hu : u ∈ rootFieldUnits ρ a)
    {σ τ : Γ} (h : ρ σ a = ρ τ a) :
    Units.map (σ : K →* K) u = Units.map (τ : K →* K) u := by
  apply Units.ext
  have he := hu (τ⁻¹ * σ) (by
    rw [map_mul, Module.End.mul_apply, h, Representation.inv_self_apply])
  exact (AlgEquiv.apply_symm_apply τ (σ (u : K))).symm.trans (congrArg τ he)

private theorem pm_translate {u : Kˣ} (hu : u ∈ pmRootFieldUnits ρ a)
    {σ τ : Γ} (h : ρ σ a = -ρ τ a) :
    Units.map (σ : K →* K) u = Units.map (τ : K →* K) u := by
  apply Units.ext
  have he := hu (τ⁻¹ * σ) (Or.inr (by
    rw [map_mul, Module.End.mul_apply, h, map_neg, Representation.inv_self_apply]))
  exact (AlgEquiv.apply_symm_apply τ (σ (u : K))).symm.trans (congrArg τ he)

private theorem sign_hom {A : Type*} [Group A] (h : ∀ x y : A, x ≠ 1 → y ≠ 1 → x = y) :
    ∃ s : A →* ℂˣ, ∀ x, s x = if x = 1 then 1 else -1 := by
  refine ⟨MonoidHom.mk' (fun x => if x = 1 then 1 else -1) ?_, fun _ => rfl⟩
  intro x y
  by_cases hx : x = 1
  · simp [hx]
  by_cases hy : y = 1
  · simp [hy]
  have hxy : x * y = 1 := mul_eq_one_iff_eq_inv.mpr (h x y⁻¹ hx (inv_ne_one.mpr hy))
  simp [hx, hy, hxy]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K] {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- In the torus of the signed permutation lattice of a symmetric orbit, the class
of the change cocycle records precisely the norm obstruction. -/
private theorem orbit_character (hT : IsTorus T.toGrp)
    (ho : IsOpen (ρ.asGroupHom.ker : Set (Γ))) (g : Gauge ρ R) (ha : a ∈ R)
    (ht : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hs : IsSymmetric ρ a) :
    ∃ χ : Kˣ →* ℂˣ, ∀ x ∈ pmRootFieldUnits ρ a,
      χ x = if IsRootNorm ρ a x then 1 else -1 := by
  obtain ⟨S, _, e, hS, he, _⟩ := g.realize torusGaloisCocharacterRealization ho hT
    (y := fun _ => 0) (by simp) (by simp)
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) S hS
  obtain ⟨d, _, _⟩ := (torusDuality F K S hS).1.2.2.1
  have hsmall (x y : TorusH1 F K S) (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
    have hn (z : TorusH1 F K S) (hz : z ≠ 1) : (d z).toAdd.val ≠ 0 := by
      intro hz'
      apply hz
      apply d.injective
      rw [map_one]
      exact congrArg ofAdd (Subtype.ext hz')
    apply d.injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact (g.coinvariant e he ha ht _ (hn x hx)).trans (g.coinvariant e he ha ht _ (hn y hy)).symm
  obtain ⟨s, hsign⟩ := sign_hom hsmall
  let b (u : pmRootFieldUnits ρ a) (x : X) := if hx : x ∈ R then
    Units.map ((ht x hx).choose : K →* K) u.val else 1
  have hb (u : pmRootFieldUnits ρ a) (σ : Γ) :
      b u (ρ σ a) = Units.map (σ : K →* K) u.val := by
    unfold b
    rw [dite_eq_left (g.roots.galois_mem σ a ha)]
    exact translate (ρ := ρ) (a := a) (fun τ hτ => u.property τ (.inl hτ))
      (ht _ (g.roots.galois_mem σ a ha)).choose_spec
  have hb0 (u : pmRootFieldUnits ρ a) : b u a = u.val := by
    have hx := hb u 1
    rw [map_one, Module.End.one_apply] at hx
    exact hx.trans (Units.ext rfl)
  let D (u : pmRootFieldUnits ρ a) : Family ρ R S :=
    { y := fun x => e (g.vec x)
      b := b u
      neg := fun x hx => by rw [g.vec_neg hx, map_neg]
      even := by
        intro x hx
        obtain ⟨τ, rfl⟩ := ht x hx
        obtain ⟨σ, hσ⟩ := hs
        rw [← map_neg, ← hσ, ← Module.End.mul_apply, ← map_mul ρ, hb, hb]
        exact pm_translate u.property (by rw [map_mul, Module.End.mul_apply, hσ, map_neg])
      galois := fun σ x hx => by rw [← g.action_vec σ hx, he]
      equiv := by
        intro σ x hx
        obtain ⟨τ, rfl⟩ := ht x hx
        rw [← Module.End.mul_apply, ← map_mul ρ, hb, hb]
        rfl }
  have hker (u : pmRootFieldUnits ρ a) : (D u).changeClass g ho = 1 ↔ IsRootNorm ρ a u.val := by
    have huv : (D u).b a = u.val := hb0 u
    rw [← huv]
    exact ⟨fun h => g.norm_of_trivial hsplit e (D u) (fun _ _ => rfl) he ho h ha hs,
      (D u).class_eq_one_of_norm g ho ha ht⟩
  let m : pmRootFieldUnits ρ a →* TorusH1 F K S := MonoidHom.mk'
    (fun u => (D u).changeClass g ho) (by
      intro u v
      have hc : (D (u * v)).z g = mulCocycle ((D u).z g) ((D v).z g) := by
        apply Subtype.ext
        funext σ
        change g.delta (D (u * v)).point σ = g.delta (D u).point σ * g.delta (D v).point σ
        unfold Gauge.delta
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x hx => ?_
        obtain ⟨τ, rfl⟩ := ht x (Finset.mem_filter.mp hx).1
        split
        · rw [one_mul]
        · change cocharacterEval (e (g.vec (ρ τ a))) (b (u * v) (ρ τ a)) =
            cocharacterEval (e (g.vec (ρ τ a))) (b u (ρ τ a)) *
            cocharacterEval (e (g.vec (ρ τ a))) (b v (ρ τ a))
          rw [hb, hb, hb, Subgroup.coe_mul, map_mul, cocharacterEval_mul]
      apply Subtype.ext
      exact congrArg (Quotient.mk (cohomologySetoid _ _)) hc)
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
    (pmRootFieldUnits ρ a).subtype Subtype.val_injective (s.comp m)
  refine ⟨χ, fun x hx => ?_⟩
  have h : χ x = s ((D ⟨x,hx⟩).changeClass g ho) := DFunLike.congr_fun hχ ⟨x,hx⟩
  rw [h, hsign, hker]

section Transport

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

private theorem transport_unit (σ : Γ) {u : Kˣ} (hu : u ∈ rootFieldUnits ρ a) :
    Units.map (σ : K →* K) u ∈ rootFieldUnits ρ (ρ σ a) := by
  intro τ hτ
  exact congrArg Units.val (translate hu (σ := τ * σ) (τ := σ)
    (by rw [map_mul, Module.End.mul_apply, hτ]))

private theorem transport_pm (σ : Γ) {u : Kˣ} (hu : u ∈ pmRootFieldUnits ρ a) :
    Units.map (σ : K →* K) u ∈ pmRootFieldUnits ρ (ρ σ a) := by
  intro τ hτ
  rcases hτ with hτ | hτ
  · exact transport_unit (ρ := ρ) (a := a) σ (u := u) (fun s hs => hu s (.inl hs)) τ hτ
  · exact congrArg Units.val (pm_translate hu (σ := τ * σ) (τ := σ)
      (by rw [map_mul, Module.End.mul_apply, hτ]))

private theorem transport_norm (σ : Γ) {u : Kˣ} (hu : IsRootNorm ρ a u) :
    IsRootNorm ρ (ρ σ a) (Units.map (σ : K →* K) u) := by
  obtain ⟨x, hx, τ, hτ, he⟩ := hu
  refine ⟨_, transport_unit σ hx, σ * τ * σ⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Representation.inv_self_apply, hτ, map_neg]
  · change σ (u : K) = σ (x : K) * σ (τ (σ.symm (σ (x : K))))
    rw [AlgEquiv.symm_apply_apply, he, map_mul]

private theorem conjugate_eq (τ : Γ) (hτ : ρ τ a = -a) {u : Kˣ}
    (hu : u ∈ rootFieldUnits ρ a) {σ : Γ} (hσ : ρ σ a = -a) :
    σ (u : K) = τ (u : K) :=
  congrArg Units.val (translate hu (hσ.trans hτ.symm))

private theorem norm_mem (τ : Γ) (hτ : ρ τ a = -a) {u : Kˣ} (hu : u ∈ rootFieldUnits ρ a) :
    Units.map (τ : K →* K) u * u ∈ pmRootFieldUnits ρ a := by
  intro σ hσ
  change σ (τ (u : K) * u) = τ (u : K) * u
  rw [map_mul]
  rcases hσ with hσ | hσ
  · have h := conjugate_eq τ hτ hu (σ := σ * τ) (by
      rw [map_mul, Module.End.mul_apply, hτ, map_neg, hσ])
    exact congrArg₂ (· * ·) h (hu σ hσ)
  · have h := hu (σ * τ) (by rw [map_mul, Module.End.mul_apply, hτ, map_neg, hσ, neg_neg])
    exact (congrArg₂ (· * ·) h (conjugate_eq τ hτ hu hσ)).trans (mul_comm _ _)

private theorem inverse_value {χ : Kˣ →* ℂˣ}
    (hχ : ∀ x ∈ pmRootFieldUnits ρ a, χ x = if IsRootNorm ρ a x then 1 else -1)
    {τ : Γ} (hτ : ρ τ a = -a) {u : Kˣ} (hu : u ∈ rootFieldUnits ρ a) :
    χ (Units.map (τ : K →* K) u) = (χ u)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← map_mul, hχ _ (norm_mem τ hτ hu), ite_eq_left]
  exact ⟨u, hu, τ, hτ, mul_comm _ _⟩

private theorem anti_unit [IsGalois F K] (ho : IsOpen (ρ.asGroupHom.ker : Set (Γ)))
    (hne : a ≠ -a) (hs : IsSymmetric ρ a) :
    ∃ u ∈ rootFieldUnits ρ a, ∀ σ : Γ, ρ σ a = -a → σ (u : K) = -(u : K) := by
  obtain ⟨τ, hτ⟩ := hs
  let H := plusStabilizer (MonoidHom.id (Γ)) ρ a
  have hopen : IsOpen (H : Set (Γ)) := by
    refine Subgroup.isOpen_mono ?_ ho
    intro σ hσ
    have he : ρ σ = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hσ)
    change ρ σ a = a
    rw [he, Module.End.one_apply]
  let C : ClosedSubgroup (Γ) := ⟨H, H.isClosed_of_isOpen hopen⟩
  have ht : τ ∉ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [show (IntermediateField.fixedField H).fixingSubgroup = H from
      InfiniteGalois.fixingSubgroup_fixedField C]
    exact fun he => hne ((show ρ τ a = a from he).symm.trans hτ)
  rw [IntermediateField.mem_fixingSubgroup_iff] at ht
  push Not at ht
  obtain ⟨x, hx, htx⟩ := ht
  have hf (σ : Γ) (hσ : ρ σ a = a) : σ x = x :=
    (IntermediateField.mem_fixedField_iff _ _).mp hx σ hσ
  have hm (σ : Γ) (hσ : ρ σ a = -a) : σ x = τ x := by
    have h := hf (τ⁻¹ * σ) (by rw [map_mul, Module.End.mul_apply, hσ, ← hτ,
      Representation.inv_self_apply])
    exact (τ.apply_symm_apply (σ x)).symm.trans (congrArg τ h)
  refine ⟨Units.mk0 (τ x - x) (sub_ne_zero.mpr htx), ?_, ?_⟩
  · intro σ hσ
    change σ (τ x - x) = τ x - x
    rw [map_sub, hf σ hσ]
    exact congrArg (· - x) (hm (σ * τ) (by rw [map_mul, Module.End.mul_apply, hτ, map_neg, hσ]))
  · intro σ hσ
    change σ (τ x - x) = -(τ x - x)
    rw [map_sub, hm σ hσ, neg_sub]
    exact congrArg (· - τ x) (hf (σ * τ) (by
      rw [map_mul, Module.End.mul_apply, hτ, map_neg, hσ, neg_neg]))

end Transport

private theorem seed (hT : IsTorus T.toGrp) (hR : IsGaloisRootSet ρ R)
    (ho : IsOpen (ρ.asGroupHom.ker : Set (Γ))) (hne : ∀ x ∈ R, x ≠ -x)
    (ha : a ∈ R) (hs : IsSymmetric ρ a) :
    ∃ χ : Kˣ →* ℂˣ, ∀ x ∈ pmRootFieldUnits ρ a,
      χ x = if IsRootNorm ρ a x then 1 else -1 := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let O := R.filter fun x => ∃ σ, ρ σ a = x
  have ht (x : X) (hx : x ∈ O) : ∃ σ, ρ σ a = x := (Finset.mem_filter.mp hx).2
  have hg : IsGaloisRootSet ρ O := by
    refine ⟨?_, ?_, fun h => hR.zero_not_mem (Finset.mem_filter.mp h).1⟩
    · intro σ x hx
      obtain ⟨τ, rfl⟩ := ht x hx
      exact Finset.mem_filter.mpr ⟨hR.galois_mem σ _ (Finset.mem_filter.mp hx).1,
        σ * τ, by rw [map_mul, Module.End.mul_apply]⟩
    · intro x hx
      obtain ⟨τ, rfl⟩ := ht x hx
      obtain ⟨σ, hσ⟩ := hs
      exact Finset.mem_filter.mpr ⟨hR.neg_mem _ (Finset.mem_filter.mp hx).1,
        τ * σ, by rw [map_mul, Module.End.mul_apply, hσ, map_neg]⟩
  let g : Gauge ρ O := ⟨hg, fun x => x < -x, fun x hx => by
    rw [neg_neg, not_lt, le_iff_lt_or_eq, or_iff_left (Ne.symm (hne x (Finset.mem_filter.mp hx).1))]⟩
  exact orbit_character hT ho g (Finset.mem_filter.mpr ⟨ha, 1, by simp⟩) ht hs

/-- Transport a character of the pair field and an anti-invariant root-field unit
from each symmetric orbit representative. Use the trivial character on asymmetric orbits. -/
theorem field_data [IsGalois F K] (hT : IsTorus T.toGrp) (hR : IsGaloisRootSet ρ R)
    (ho : IsOpen (ρ.asGroupHom.ker : Set (Γ))) (hne : ∀ x ∈ R, x ≠ -x) :
    (∃ A, IsADatum ρ R A) ∧ ∃ χ, IsChiDatum ρ R χ := by
  let _ : LinearOrder (Quotient (orbitSetoid ρ)) := linearOrderOfSTO WellOrderingRel
  let q := Quotient.mk (orbitSetoid ρ)
  choose s hs using fun x : X => exists_galois_eq_out (ρ := ρ) x
  have he (x : X) : ρ (s x) x = (q x).out := hs x
  have hm (x : X) (hx : x ∈ R) : (q x).out ∈ R := he x ▸ hR.galois_mem (s x) x hx
  have hsym (x : X) (h : IsSymmetric ρ x) : IsSymmetric ρ (q x).out :=
    he x ▸ h.galois (s x)
  have hq (σ : Γ) (x : X) : q (ρ σ x) = q x := Quotient.sound ⟨σ, rfl⟩
  have hqn (x : X) (h : IsSymmetric ρ x) : q (-x) = q x := Quotient.sound h
  constructor
  · choose! u hu hv using fun x (hx : x ∈ R) (h : IsSymmetric ρ x) => anti_unit ho (hne x hx) h
    let A (x : X) := if IsSymmetric ρ x then
      Units.map (((s x)⁻¹ : Γ) : K →* K) (u (q x).out) else if q x < q (-x) then (1 : Kˣ) else -1
    have ha (x : X) (hx : x ∈ R) (h : IsSymmetric ρ x) (σ : Γ) (hσ : ρ σ x = (q x).out) :
        A x = Units.map ((σ⁻¹ : Γ) : K →* K) (u (q x).out) := by
      unfold A
      rw [ite_eq_left h]
      apply translate (hu _ (hm x hx) (hsym x h))
      conv_lhs => rw [← he x, Representation.inv_self_apply]
      rw [← hσ, Representation.inv_self_apply]
    refine ⟨A, ?_, ?_⟩
    · intro σ x hx
      by_cases h : IsSymmetric ρ x
      · have hσ : ρ (s x * σ⁻¹) (ρ σ x) = (q (ρ σ x)).out := by
          rw [map_mul, Module.End.mul_apply, Representation.inv_self_apply, he, hq]
        rw [ha _ (hR.galois_mem σ x hx) (h.galois σ) _ hσ, ha x hx h _ (he x),
          hq, mul_inv_rev, inv_inv]
        rfl
      · simp only [A, isSymmetric_galois_iff, h, ↓reduceIte, ← map_neg, hq]
        split <;> simp
    · intro x hx
      by_cases h : IsSymmetric ρ x
      · obtain ⟨τ, hτ⟩ := h
        have h' : IsSymmetric ρ x := ⟨τ, hτ⟩
        have hn := hqn x h'
        have ht : ρ (s x * τ) (-x) = (q (-x)).out := by
          rw [map_mul, Module.End.mul_apply, map_neg, hτ, neg_neg, he, hn]
        have hf : ρ (s x * τ⁻¹ * (s x)⁻¹) (q x).out = -(q x).out := by
          rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← he x,
            Representation.inv_self_apply]
          have hinv : ρ τ⁻¹ x = -x := by
            conv_lhs => rw [← neg_neg x, ← hτ, map_neg, Representation.inv_self_apply]
          rw [hinv, map_neg]
        have hu' := congrArg (s x).symm (hv _ (hm x hx) (hsym x h') _ hf)
        rw [map_neg] at hu'
        rw [ha _ (hR.neg_mem x hx) ((isSymmetric_neg_iff x).mpr h') _ ht,
          hn, ha x hx h' _ (he x), mul_inv_rev]
        change τ.symm ((s x).symm (u (q x).out : K)) = -((s x).symm (u (q x).out : K))
        exact ((s x).symm_apply_apply _).symm.trans hu'
      · have hn : q (-x) ≠ q x := fun h' => h (Quotient.exact h')
        unfold A
        rw [isSymmetric_neg_iff, neg_neg, ite_eq_right h, ite_eq_right h]
        rcases lt_or_gt_of_ne hn with hlt | hlt <;> simp [hlt, not_lt_of_ge hlt.le]
  · choose! c hc using fun x (hx : x ∈ R) (h : IsSymmetric ρ x) => seed hT hR ho hne hx h
    let χ (x : X) (v : Kˣ) := if IsSymmetric ρ x then
      c (q x).out (Units.map (s x : K →* K) v) else 1
    refine ⟨χ, ?_, ?_, ?_, ?_⟩
    · intro x _ v _ w _
      unfold χ
      split <;> simp only [map_mul, one_mul]
    · intro σ x hx v hv
      simp only [χ, isSymmetric_galois_iff, hq]
      split
      · apply congrArg (c (q x).out)
        exact translate hv (σ := s (ρ σ x) * σ) (τ := s x) (by
          rw [map_mul, Module.End.mul_apply, he, he, hq])
      · rfl
    · intro x hx v hv
      simp only [χ, isSymmetric_neg_iff]
      by_cases h : IsSymmetric ρ x
      · rw [ite_eq_left h, ite_eq_left h, hqn x h]
        have hm' := transport_unit (s x) hv
        rw [he] at hm'
        have ht : ρ (s (-x) * (s x)⁻¹) (q x).out = -(q x).out := by
          rw [map_mul, Module.End.mul_apply, ← he x, Representation.inv_self_apply]
          have hn := he (-x)
          rw [map_neg, hqn x h, ← he x] at hn
          exact neg_eq_iff_eq_neg.mp hn
        have hh := inverse_value (hc _ (hm x hx) (hsym x h)) ht hm'
        have heq : Units.map ((s (-x) * (s x)⁻¹ : Γ) : K →* K) (Units.map (s x : K →* K) v) =
            Units.map (s (-x) : K →* K) v := by
          apply Units.ext
          exact congrArg (s (-x)) ((s x).symm_apply_apply (v : K))
        rwa [heq] at hh
      · simp [h]
    · intro x hx h v hv
      have hv' := transport_pm (s x) hv
      rw [he] at hv'
      unfold χ
      rw [ite_eq_left h, hc _ (hm x hx) (hsym x h) _ hv']
      have heq : IsRootNorm ρ (q x).out (Units.map (s x : K →* K) v) ↔ IsRootNorm ρ x v := by
        rw [← he x]
        refine ⟨fun h' => ?_, transport_norm (s x)⟩
        have hn := transport_norm (s x)⁻¹ h'
        rw [Representation.inv_self_apply] at hn
        have hh : Units.map (((s x)⁻¹ : Γ) : K →* K) (Units.map (s x : K →* K) v) = v :=
          Units.ext ((s x).symm_apply_apply (v : K))
        rwa [hh] at hn
      simp only [heq]

open Cover Cover.RootChiParameter

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
private theorem weil_data {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {i : T.toGrp ⟶ G} (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    {W : Type u} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
    [TopologicalSpace K] (art : Subgroup W → W → Kˣ)
    (hArt : (CoverDatum.ofRoots hG hi hT).IsArtinFamily q art)
    (χ : splitCharacters F K T → Kˣ → ℂˣ)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ) :
    IsWeilChiDatum q.toMonoidHom (characterLattice.galoisRepresentation F K T)
      (rootFinset K i) (weilChi q art χ) := by
    constructor
    · intro α hα v hv v' hv'
      have hv₁ : v ∈ (CoverDatum.ofRoots hG hi hT).weilFix q ⟨α, hα⟩ := by
        rwa [weilFix_ofRoots]
      have hv₂ : v' ∈ (CoverDatum.ofRoots hG hi hT).weilFix q ⟨α, hα⟩ := by
        rwa [weilFix_ofRoots]
      have hmul := hArt.mul ⟨α, hα⟩ v hv₁ v' hv₂
      rw [weilFix_ofRoots] at hmul
      unfold weilChi
      rw [hmul]
      exact hχ.map_mul α hα _ (art_mem hG hi hT q hArt ⟨α, hα⟩ hv) _
        (art_mem hG hi hT q hArt ⟨α, hα⟩ hv')
    · intro α hα v hv
      have hneg : plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) (-α) =
          plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) α := by
        ext w
        change _ = _ ↔ _ = _
        rw [map_neg, neg_inj]
      unfold weilChi
      rw [hneg]
      exact hχ.neg α hα _ (art_mem hG hi hT q hArt ⟨α, hα⟩ hv)
    · intro α hα w v hv
      have hc := hArt.conjugate ⟨α, hα⟩ w v (by rwa [weilFix_ofRoots])
      rw [weilFix_ofRoots, weilFix_ofRoots] at hc
      have hx := art_mem hG hi hT q hArt ⟨α, hα⟩ hv
      calc weilChi q art χ (characterLattice.galoisRepresentation F K T (q.toMonoidHom w) α)
            (w * v * w⁻¹)
          = χ (characterLattice.galoisRepresentation F K T (q w) α)
              (Units.map (q w : K →* K)
                (art (plusStabilizer q.toMonoidHom
                  (characterLattice.galoisRepresentation F K T) α) v)) :=
            congrArg (χ (characterLattice.galoisRepresentation F K T (q w) α)) hc
        _ = χ α (art (plusStabilizer q.toMonoidHom
              (characterLattice.galoisRepresentation F K T) α) v) :=
            hχ.galois (q w) α hα _ hx
    · intro α hα v hv
      obtain ⟨hpair, hnorm⟩ := hArt.transfer ⟨α, hα⟩ v (Subtype.ext hv)
      rw [weilFix_ofRoots, pairUnits_ofRoots] at hpair
      rw [weilFix_ofRoots, isNorm_ofRoots] at hnorm
      unfold weilChi
      rw [hχ.quadratic α hα ⟨q v, hv⟩ _ hpair, ite_eq_right hnorm]

/-- The three families for the initial image use precisely the supplied Artin maps. -/
theorem characters [IsGalois F K] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G} {W : Type u} [Group W] [TopologicalSpace W]
    {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} (h : IsRootArtinFamily q art i) :
    let r := characterLattice.galoisRepresentation F K T
    ∃ A χ ψ, IsADatum r (rootFinset K i) A ∧ IsChiDatum r (rootFinset K i) χ ∧
      (∀ α ∈ rootFinset K i, ∀ w ∈ plusStabilizer q r α,
        ψ α w = χ α (art (plusStabilizer q r α) w)) ∧
      IsWeilChiDatum q r (rootFinset K i) ψ := by
  let : TopologicalSpace K := moduleTopology F K
  obtain ⟨hq,hG,hi,hArt⟩ := h
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) T hi.1
  have ho : IsOpen ((characterLattice.galoisRepresentation F K T).asGroupHom.ker : Set (Γ)) := by
    obtain ⟨M, hM, hfix⟩ := torusLatticeGaloisContinuity F K T hT
    refine Subgroup.isOpen_mono ?_ M.fixingSubgroup_isOpen
    intro σ hσ
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact (hfix σ ((M.mem_fixingSubgroup_iff σ).mp hσ)).1
  obtain ⟨⟨A,hA⟩,χ,hχ⟩ := field_data hi.1 (rootFinset_isGaloisRootSet hG hi hT) ho
    (fun x hx he => (CoverDatum.ofRoots hG hi hT).free ⟨x,hx⟩ (Subtype.ext he.symm))
  let π : W →ₜ* (K ≃ₐ[F] K) := { q with continuous_toFun := hq }
  exact ⟨A, χ, weilChi π art χ, hA, hχ, fun _ _ _ _ => rfl, weil_data hG hi hT π art hArt χ hχ⟩

end Langlands.Endoscopy.TransferFactor.Weil.Auxiliary
