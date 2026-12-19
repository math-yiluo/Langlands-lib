import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # A properness criterion for orbit maps on coset spaces -/

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer

open QuotientIntegration Topology

universe u v

namespace TwistedSpace

variable {A : Type u} [Group A] {X : Type v} (B : Langlands.Endoscopy.TwistedSpace A X)

theorem conj_one (p : X) : B.conj 1 p = p := by
  rw [Langlands.Endoscopy.TwistedSpace.conj, inv_one, B.one_left, B.right_one]

theorem conj_inv_conj (x : A) (p : X) : B.conj x⁻¹ (B.conj x p) = p := by
  rw [← B.conj_mul, mul_inv_cancel, conj_one]

theorem conj_injective (x : A) : Function.Injective (B.conj x) := by
  intro p q h
  have h' := congrArg (B.conj x⁻¹) h
  rwa [← B.conj_mul, ← B.conj_mul, mul_inv_cancel, conj_one, conj_one] at h'

/-- Two points of an orbit agree exactly when the quotient of their
coordinates lies in the stabilizer. -/
theorem conj_eq_conj_iff (p : X) (z x : A) :
    B.conj z p = B.conj x p ↔ z * x⁻¹ ∈ B.centralizer p := by
  have hz : B.conj z p = B.conj x (B.conj (z * x⁻¹) p) := by
    rw [← B.conj_mul, inv_mul_cancel_right]
  rw [hz, (conj_injective B x).eq_iff]
  rfl

section Topology

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {X : Type v} [TopologicalSpace X]

/-- Conjugation is jointly continuous on a topological twisted space. -/
theorem continuous_conj (B : Langlands.Endoscopy.TwistedSpace A X) (hB : B.IsTopological) :
    Continuous fun z : A × X => B.conj z.1 z.2 :=
  hB.continuous_right.comp
    ((hB.continuous_left.comp (continuous_fst.inv.prodMk continuous_snd)).prodMk continuous_fst)

/-- Open mapping theorem for a closed orbit: if a σ-compact group acts on a locally compact
Hausdorff twisted space and the orbit of `p` is closed, then the orbit map is open onto the
orbit. -/
theorem isOpenMap_conj_rangeFactorization [SigmaCompactSpace A] [T2Space X]
    [LocallyCompactSpace X] (B : Langlands.Endoscopy.TwistedSpace A X) (hB : B.IsTopological)
    (p : X) (hclosed : IsClosed (Set.range fun x => B.conj x p)) :
    IsOpenMap (Set.rangeFactorization fun x => B.conj x p) := by
  set R := Set.range fun x => B.conj x p
  have hmem : ∀ (a : A) (y : R), B.conj a⁻¹ y.1 ∈ R := by
    rintro a ⟨_, x, rfl⟩
    exact ⟨x * a⁻¹, B.conj_mul _ _ _⟩
  let : MulAction A R :=
    { smul := fun a y => ⟨B.conj a⁻¹ y.1, hmem a y⟩
      one_smul := fun y => Subtype.ext (by
        change B.conj 1⁻¹ y.1 = y.1
        rw [inv_one, conj_one])
      mul_smul := fun a b y => Subtype.ext (by
        change B.conj (a * b)⁻¹ y.1 = B.conj a⁻¹ (B.conj b⁻¹ y.1)
        rw [mul_inv_rev, B.conj_mul]) }
  have : MulAction.IsPretransitive A R := ⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, w, rfl⟩
    refine ⟨w⁻¹ * x, Subtype.ext ?_⟩
    change B.conj (w⁻¹ * x)⁻¹ (B.conj x p) = B.conj w p
    rw [← B.conj_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  have : ContinuousSMul A R := ⟨by
    apply Continuous.subtype_mk
    exact (continuous_conj B hB).comp
      (continuous_fst.inv.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have : LocallyCompactSpace R := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have h1 : IsOpenMap fun a : A => a • (⟨p, 1, conj_one B p⟩ : R) :=
    isOpenMap_smul_of_sigmaCompact _
  have h2 : (Set.rangeFactorization fun x => B.conj x p) =
      (fun a : A => a • (⟨p, 1, conj_one B p⟩ : R)) ∘ (fun x => x⁻¹) := by
    funext x
    apply Subtype.ext
    change B.conj x p = B.conj x⁻¹⁻¹ p
    rw [inv_inv]
  rw [h2]
  exact h1.comp (Homeomorph.inv A).isOpenMap

/-- Properness criterion for orbit maps on coset spaces: for a σ-compact group acting on a
locally compact Hausdorff twisted space, if the orbit of `p` is closed and the subgroup `H` of
the stabilizer has finite index in it, then `H x ↦ x⁻¹ p x` is proper. -/
theorem isProperMap_cosetOrbit_of_isClosed [SigmaCompactSpace A] [T2Space X]
    [LocallyCompactSpace X] (B : Langlands.Endoscopy.TwistedSpace A X) (hB : B.IsTopological)
    (p : X) {H : Subgroup A} (h : H ≤ B.centralizer p)
    (hfin : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))))
    (hclosed : IsClosed (Set.range fun x => B.conj x p)) :
    IsProperMap (cosetOrbit B p h) := by
  have := hfin
  set C := B.centralizer p with hC
  have hf : Continuous fun x : A => B.conj x p :=
    (continuous_conj B hB).comp (continuous_id.prodMk continuous_const)
  have hmk : ∀ a b : A, a * b⁻¹ ∈ H →
      (Quotient.mk _ a : LeftQuotient H) = Quotient.mk _ b := by
    intro a b hab
    apply Quotient.sound
    exact QuotientGroup.rightRel_apply.2 (by simpa using H.inv_mem hab)
  have hout : ∀ c : C,
      c.1 * ((Quotient.mk'' c : LeftQuotient (H.subgroupOf C)).out).1⁻¹ ∈ H := by
    intro c
    have := Quotient.mk_out' (s₁ := QuotientGroup.rightRel (H.subgroupOf C)) c
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at this
    simpa using this
  have hfeq : ∀ a b : A, B.conj a p = B.conj b p ↔ a * b⁻¹ ∈ C := conj_eq_conj_iff B p
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨(leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.2 hf, ?_, ?_⟩
  · intro K hK
    set S : Set A := (Quotient.mk (QuotientGroup.rightRel H)) ⁻¹' K with hS_def
    have hS : IsClosed S := hK.preimage continuous_quotient_mk'
    have hSinv : ∀ c a : A, c ∈ H → (c * a ∈ S ↔ a ∈ S) := by
      intro c a hc
      change Quotient.mk _ (c * a) ∈ K ↔ Quotient.mk _ a ∈ K
      rw [hmk (c * a) a (by simpa using hc)]
    set T : Set A := ⋃ q : LeftQuotient (H.subgroupOf C), {a | (q.out : C).1 * a ∈ S}
      with hT_def
    have hT : IsClosed T :=
      isClosed_iUnion_of_finite fun q => hS.preimage (continuous_const.mul continuous_id)
    have hTmem : ∀ a : A, ∀ c ∈ C, c * a ∈ S → a ∈ T := by
      intro a c hc hca
      refine Set.mem_iUnion.2 ⟨Quotient.mk'' ⟨c, hc⟩, ?_⟩
      change _ * a ∈ S
      have h1 := hout ⟨c, hc⟩
      have h2 : (c * ((Quotient.mk'' ⟨c, hc⟩ : LeftQuotient (H.subgroupOf C)).out).1⁻¹)⁻¹ *
          (c * a) = ((Quotient.mk'' ⟨c, hc⟩ : LeftQuotient (H.subgroupOf C)).out).1 * a := by
        group
      rw [← h2]
      exact (hSinv _ _ (H.inv_mem h1)).2 hca
    have hTf : ∀ a ∈ T, ∃ s ∈ S, B.conj s p = B.conj a p := by
      intro a ha
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 ha
      refine ⟨_, hq, ?_⟩
      have hc : B.conj (q.out : C).1 p = p := (q.out).2
      rw [B.conj_mul, hc]
    have hsat : ∀ a b : A, a ∈ T → B.conj b p = B.conj a p → b ∈ T := by
      intro a b ha hab
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 ha
      have hba : b * a⁻¹ ∈ C := (hfeq b a).1 hab
      refine hTmem b ((q.out : C).1 * (b * a⁻¹)⁻¹) (C.mul_mem (q.out).2 (C.inv_mem hba)) ?_
      have h3 : (q.out : C).1 * (b * a⁻¹)⁻¹ * b = (q.out : C).1 * a := by group
      rw [h3]
      exact hq
    have himage : cosetOrbit B p h '' K =
        Subtype.val '' (Set.rangeFactorization (fun x => B.conj x p) '' T) := by
      rw [Set.image_image]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨s, rfl⟩ := Quotient.exists_rep z
        refine ⟨s, hTmem s 1 C.one_mem (by rw [one_mul]; exact hz), rfl⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨s, hs, hsa⟩ := hTf a ha
        exact ⟨Quotient.mk _ s, hs, hsa⟩
    rw [himage]
    apply hclosed.isClosedEmbedding_subtypeVal.isClosedMap
    have hcompl : (Set.rangeFactorization (fun x => B.conj x p) '' T)ᶜ =
        Set.rangeFactorization (fun x => B.conj x p) '' Tᶜ := by
      ext y
      obtain ⟨b, rfl⟩ := Set.rangeFactorization_surjective y
      constructor
      · intro hy
        exact ⟨b, fun hb => hy ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨b', hb', hbb'⟩ ⟨a, ha, hab⟩
        have e1 : B.conj b' p = B.conj a p :=
          (congrArg Subtype.val hbb').trans (congrArg Subtype.val hab).symm
        exact hb' (hsat a b' ha e1)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpenMap_conj_rangeFactorization B hB p hclosed _ hT.isOpen_compl
  · intro y
    apply Set.Finite.isCompact
    rcases (cosetOrbit B p h ⁻¹' {y}).eq_empty_or_nonempty with he | ⟨z0, hz0⟩
    · rw [he]
      exact Set.finite_empty
    · obtain ⟨x0, rfl⟩ := Quotient.exists_rep z0
      refine (Set.finite_range fun q : LeftQuotient (H.subgroupOf C) =>
        (Quotient.mk _ ((q.out : C).1 * x0) : LeftQuotient H)).subset ?_
      intro z hz
      obtain ⟨b, rfl⟩ := Quotient.exists_rep z
      have hb : B.conj b p = B.conj x0 p :=
        (show B.conj b p = y from hz).trans (show B.conj x0 p = y from hz0).symm
      have hc : b * x0⁻¹ ∈ C := (hfeq b x0).1 hb
      refine ⟨Quotient.mk'' ⟨b * x0⁻¹, hc⟩, hmk _ _ ?_⟩
      have h1 := H.inv_mem (hout ⟨b * x0⁻¹, hc⟩)
      convert h1 using 1
      group

end Topology

end TwistedSpace

end Langlands.Endoscopy.SimultaneousTransfer
