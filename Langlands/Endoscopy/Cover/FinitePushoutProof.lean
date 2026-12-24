import Langlands.Endoscopy.Cover.FinitePushout

/-! # Topology of the finite pushout and descent of characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

variable {K P G : Type*} [CommGroup K] [Group P] [Group G]
  [TopologicalSpace K] (D : GroupExtension K P G)
  (hD : D.inl.range ≤ Subgroup.center P) {m : ℕ} (χ : K →ₜ* rootsOfUnity m ℂ)

private theorem finite_agree (k : K) :
    toFinitePushout D hD χ (D.inl k) = (finiteExtension D hD χ).inl (χ k) :=
  (DFunLike.congr_fun (centralPushout_agree D hD (centreCharacter χ)) k).symm

private theorem finite_central :
    (finiteExtension D hD χ).inl.range ≤ Subgroup.center _ := by
  rintro _ ⟨d, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨⟨b,p⟩, rfl⟩ := QuotientGroup.mk'_surjective
    (centralPushoutRelation D hD (centreCharacter χ)) z
  let q := centralPushoutQuotient D hD (centreCharacter χ)
  change q (b,p) * q (d,1) = q (d,1) * q (b,p)
  rw [← map_mul, ← map_mul]
  exact congrArg q (Prod.ext (mul_comm b d) ((mul_one p).trans (one_mul p).symm))

private theorem finite_characters [TopologicalSpace P]
    (hu : Continuous (toFinitePushout D hD χ)) :
    ∃ e : GenuineCharacter (finiteExtension D hD χ).inl ≃
        CharacterOver D.inl ((rootsOfUnity m ℂ).subtype.comp χ.toMonoidHom),
      ∀ θ p, (e θ).val p = θ.val (toFinitePushout D hD χ p) := by
  let R := finiteExtension D hD χ
  let u : P →ₜ* FinitePushout D hD χ := ⟨toFinitePushout D hD χ, hu⟩
  let res : GenuineCharacter R.inl →
      CharacterOver D.inl ((rootsOfUnity m ℂ).subtype.comp χ.toMonoidHom) := fun θ =>
    ⟨θ.val.comp u, fun k => (congrArg θ.val (finite_agree D hD χ k)).trans (θ.property (χ k))⟩
  refine ⟨Equiv.ofBijective res ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro α β h
    have he : α.val.toMonoidHom = β.val.toMonoidHom := by
      apply centralPushout_hom_ext D hD (centreCharacter χ)
      · exact MonoidHom.ext fun d => (α.property d).trans (β.property d).symm
      · exact MonoidHom.ext fun p => DFunLike.congr_fun (congrArg Subtype.val h) p
    exact Subtype.ext (DFunLike.ext _ _ fun z => DFunLike.congr_fun he z)
  · intro θ
    let f := centralPushoutLift D hD (centreCharacter χ) (rootsOfUnity m ℂ).subtype
      θ.val.toMonoidHom (fun _ _ => Commute.all _ _)
      (MonoidHom.ext fun k => (θ.property k).symm)
    have hf : Continuous f := by
      apply (QuotientGroup.isQuotientMap_mk (centralPushoutRelation D hD
        (centreCharacter χ))).continuous_iff.mpr
      change Continuous (fun z : rootsOfUnity m ℂ × P => (z.1 : ℂˣ) * θ.val z.2)
      exact (continuous_subtype_val.comp continuous_fst).mul (θ.val.continuous.comp continuous_snd)
    refine ⟨⟨⟨f, hf⟩, ?_⟩, ?_⟩
    · intro d
      change (d : ℂˣ) * θ.val 1 = (d : ℂˣ)
      rw [map_one, mul_one]
    · apply Subtype.ext
      apply DFunLike.ext
      intro p
      change ((1 : rootsOfUnity m ℂ) : ℂˣ) * θ.val p = θ.val p
      exact one_mul _

/-- Finite central pushouts are covers, and genuine characters descend and lift uniquely. -/
theorem finitePushout : FinitePushoutStatement := by
  intro K P G _ _ _ _ _ _ _ _ _ _ _ _ _ _ D hD h m _ χ
  let R := finiteExtension D hD χ
  let N := centralPushoutRelation D hD (centreCharacter χ)
  have hclosed : IsClosed (N : Set (rootsOfUnity m ℂ × P)) := by
    change IsClosed (Set.range fun k : K => ((χ k)⁻¹, D.inl k))
    exact (isCompact_range (χ.continuous.inv.prodMk h.isClosedEmbedding.continuous)).isClosed
  have hT : T2Space (FinitePushout D hD χ) := inferInstance
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := N)
  have ho : IsOpenQuotientMap R.rightHom :=
    hq.of_comp_iff.mp (h.isOpenQuotientMap.comp isOpenQuotientMap_snd)
  have hi : Continuous R.inl := hq.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : Continuous (toFinitePushout D hD χ) :=
    hq.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨inferInstance, hT, inferInstance, finite_central D hD χ,
    ⟨hi.isClosedEmbedding R.inl_injective, ho,
      MonoidHom.mulExact_iff.mpr R.range_inl_eq_ker_rightHom.symm⟩, ?_, hu,
    finite_agree D hD χ, finite_characters D hD χ hu⟩
  have hd : IsDiscrete (R.rightHom.ker : Set (FinitePushout D hD χ)) := by
    rw [← R.range_inl_eq_ker_rightHom]
    exact (Set.finite_range R.inl).isDiscrete
  exact (ho.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap

end Langlands.Endoscopy.Cover
