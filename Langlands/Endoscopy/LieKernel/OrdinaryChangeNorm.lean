import Langlands.Endoscopy.TransferFactor.ADataChangeSplitting
import Langlands.Endoscopy.TransferFactor.ScRootPullbackProof

/-! # Variation of the splitting pairing in terms of norm signs

We adapt the orbit decomposition of `TransferFactor.ADataChangeOrbits`
to compute the Tate–Nakayama value without choosing χ-data. -/
noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange.NormSigns

open LocalDuality TwistedConjugacy

universe u

private theorem class_prod {Γ G I : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup G]
    [MulDistribMulAction Γ G] (s : Finset I) (z : I → Cocycle Γ G)
    (hz : ∀ i, IsLocallyConstant (z i).val) :
    ∃ (c : Cocycle Γ G) (hc : IsLocallyConstant c.val),
      lcClass c hc = ∏ i ∈ s, lcClass (z i) (hz i) ∧
      ∀ σ, c.val σ = ∏ i ∈ s, (z i).val σ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => 1, by simp⟩, IsLocallyConstant.const 1, ?_, fun σ => ?_⟩
    · rw [Finset.prod_empty]
      rfl
    · rw [Finset.prod_empty]
  | @insert i s hi ih =>
    obtain ⟨c, hc, h, he⟩ := ih
    refine ⟨mulCocycle (z i) c, (hz i).mul hc, ?_, fun σ => ?_⟩
    · rw [Finset.prod_insert hi, ← h]
      rfl
    · rw [Finset.prod_insert hi, ← he]
      rfl

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R RH : Finset X}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Q" => Quotient (orbitSetoid ρ)

/-- Each symmetric orbit has its own index. All asymmetric roots are
grouped together in the fiber over `none`. -/
private def index (ρ : Representation ℤ (K ≃ₐ[F] K) X) (x : X) :
    Option (Quotient (orbitSetoid ρ)) :=
  if IsSymmetric ρ x then some (Quotient.mk (orbitSetoid ρ) x) else none

private theorem index_galois (σ : K ≃ₐ[F] K) (x : X) :
    index ρ (ρ σ x) = index ρ x := by
  have h : Quotient.mk (orbitSetoid ρ) (ρ σ x) = Quotient.mk (orbitSetoid ρ) x :=
    Quotient.sound ⟨σ, rfl⟩
  simp only [index, isSymmetric_galois_iff, h]

private theorem index_neg (x : X) : index ρ (-x) = index ρ x := by
  simp only [index, isSymmetric_neg_iff]
  split
  · exact congrArg some (Quotient.sound (by assumption))
  · rfl

variable (g : Gauge ρ R) (D : Family ρ R T)
  (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))

private def piece (j : Option Q) : Gauge ρ (R.filter (fun x => index ρ x = j)) where
  roots :=
    { galois_mem := fun σ x hx => by
        obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨g.roots.galois_mem σ x h, (index_galois σ x).trans he⟩
      neg_mem := fun x hx => by
        obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨g.roots.neg_mem x h, (index_neg x).trans he⟩
      zero_not_mem := fun h => g.roots.zero_not_mem (Finset.mem_filter.mp h).1 }
  pos := g.pos
  flip := fun x hx => g.flip x (Finset.mem_filter.mp hx).1

private def subfamily (j : Option Q) : Family ρ (R.filter (fun x => index ρ x = j)) T where
  y := D.y
  b := D.b
  neg := fun x hx => D.neg x (Finset.mem_filter.mp hx).1
  even := fun x hx => D.even x (Finset.mem_filter.mp hx).1
  galois := fun σ x hx => D.galois σ x (Finset.mem_filter.mp hx).1
  equiv := fun σ x hx => D.equiv σ x (Finset.mem_filter.mp hx).1

private def symOrbits (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) :=
  (orbits ρ R).filter fun O => IsSymmetric ρ O.out

def product (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) (b : X → Kˣ) : ℂˣ :=
  ∏ O ∈ symOrbits ρ R, if IsRootNorm ρ O.out (b O.out) then 1 else -1

private theorem changeClass_prod :
    D.changeClass g ho = ∏ O ∈ symOrbits ρ R,
      (subfamily D (some O)).changeClass (piece g (some O)) ho := by
  let s : Finset (Option Q) := insert none ((symOrbits ρ R).image some)
  have hm (x : X) (hx : x ∈ R.filter g.pos) : index ρ x ∈ s := by
    unfold index
    split
    · rename_i h
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨Quotient.mk (orbitSetoid ρ) x,
        Finset.mem_filter.mpr ⟨mem_orbits.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) x
      rw [← hσ]
      exact h.galois σ
    · exact Finset.mem_insert_self ..
  obtain ⟨z, hz, hclass, hzval⟩ := class_prod s
    (fun j => (subfamily D j).z (piece g j)) (fun j => (subfamily D j).lc (piece g j) ho)
  have he : z = D.z g := by
    apply Subtype.ext
    funext σ
    rw [hzval]
    refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to hm
      (fun x => if g.pos (ρ σ⁻¹ x) then 1 else D.point x))
    refine Finset.prod_congr rfl fun j _ => ?_
    change ∏ x ∈ (R.filter (fun x => index ρ x = j)).filter g.pos,
      (if g.pos (ρ σ⁻¹ x) then 1 else D.point x) = _
    rw [Finset.filter_comm]
  subst z
  have hn : (subfamily D none).changeClass (piece g none) ho = 1 := by
    apply Family.class_eq_one_asymmetric
    intro x hx hs
    have h := (Finset.mem_filter.mp hx).2
    simp [index, hs] at h
  change D.changeClass g ho = ∏ j ∈ s, (subfamily D j).changeClass (piece g j) ho at hclass
  rw [hclass, show s = insert none ((symOrbits ρ R).image some) from rfl,
    Finset.prod_insert (by simp), hn, one_mul, Finset.prod_image (by
      intro i _ j _ h
      exact Option.some.inj h)]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K]

private theorem value_piece (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T))
    (hk : ∀ x ∈ R, κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH)
    (O : Q) (hO : O ∈ symOrbits ρ R) :
    HasTorusValue F K T κ ((subfamily D (some O)).changeClass (piece g (some O)) ho)
      (if O.out ∉ RH then (if IsRootNorm ρ O.out (D.b O.out) then 1 else -1) else 1) := by
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hO
  have ha := out_mem_of_galois_stable g.roots.galois_mem hm
  have ha' : O.out ∈ R.filter (fun x => index ρ x = some O) :=
    Finset.mem_filter.mpr ⟨ha, by simp [index, hs, Quotient.out_eq]⟩
  have ht : ∀ x ∈ R.filter (fun x => index ρ x = some O), ∃ σ, ρ σ O.out = x := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold index at h
    split at h
    · exact Quotient.exact ((Option.some.inj h).trans O.out_eq.symm)
    · contradiction
  let E := subfamily D (some O)
  let p := piece g (some O)
  by_cases hn : IsRootNorm ρ O.out (D.b O.out)
  · rw [ite_eq_left hn, ite_self, E.class_eq_one_of_norm p ho ha' ht hn]
    obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.1
    exact (hd κ _ _).mp (by rw [map_one, map_one])
  · rw [ite_eq_right hn]
    have h := E.value_nonnorm p ho hr hT ha' ht hs hn κ
    change HasTorusValue _ _ _ _ _ (κ.val (ofAdd (D.y O.out))) at h
    split
    · rename_i hnot
      rw [D.kappa_eq_neg_one ha hs κ (mt (hk _ ha).mp hnot)] at h
      exact h
    · rename_i hh
      rw [(hk _ ha).mpr (not_not.mp hh)] at h
      exact h

theorem pairing (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T))
    (hk : ∀ x ∈ R, κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH) :
    HasTorusValue F K T κ (D.changeClass g ho) (product ρ (R \ RH) D.b) := by
  have he : symOrbits ρ (R \ RH) = (symOrbits ρ R).filter (fun O => O.out ∉ RH) := by
    have hstab (σ : K ≃ₐ[F] K) (x : X) (hx : x ∈ R \ RH) : ρ σ x ∈ R \ RH := by
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨g.roots.galois_mem σ _ hm, fun h => hn ((hk x hm).mp ?_)⟩
      have h' := (hk _ (g.roots.galois_mem σ _ hm)).mpr h
      rwa [D.galois σ x hm, κ.property] at h'
    ext O
    simp only [symOrbits, Finset.mem_filter]
    constructor
    · rintro ⟨h, hs⟩
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp (out_mem_of_galois_stable hstab h)
      exact ⟨⟨mem_orbits.mpr ⟨O.out, hm, O.out_eq⟩, hs⟩, hn⟩
    · rintro ⟨⟨h, hs⟩, hn⟩
      exact ⟨mem_orbits.mpr ⟨O.out, Finset.mem_sdiff.mpr
        ⟨out_mem_of_galois_stable g.roots.galois_mem h, hn⟩, O.out_eq⟩, hs⟩
  obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.2
  apply (hd κ _ _).mp
  unfold product
  rw [he, Finset.prod_filter, changeClass_prod, map_prod]
  exact Finset.prod_congr rfl fun O hO => (hd κ _ _).mpr (value_piece g D ho hr hT κ hk O hO)

end Langlands.Endoscopy.TransferFactor.ADataChange.NormSigns
