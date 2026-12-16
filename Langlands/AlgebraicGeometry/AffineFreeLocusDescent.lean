import Langlands.AlgebraicGeometry.AffineFreeLocus

/-! # Descent of invariant maps on the principal open -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineFreeLocus

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {G : Type v} [Group G]
  (ρ : G →* (B →ₐ[A] B)) (d : A)

private lemma awayMap_eq (a : A) :
    Localization.awayMap (algebraMap A B) d (algebraMap A (Localization.Away d) a) =
      algebraMap B (Localization.Away (algebraMap A B d)) (algebraMap A B a) := by
  simp [Localization.awayMap, IsLocalization.Away.map]

/-- Clearing an invariant denominator reduces invariance to the numerator. -/
theorem fixed_mem_range [IsDomain B] [FaithfulSMul A B] (hd : d ≠ 0)
    (hfix : ∀ b : B, (∀ g, ρ g b = b) → ∃ a, algebraMap A B a = b)
    (σ : G → Localization.Away (algebraMap A B d) →+* Localization.Away (algebraMap A B d))
    (hσ : ∀ g b, σ g (algebraMap B _ b) = algebraMap B _ (ρ g b))
    (s : Localization.Away (algebraMap A B d)) (hs : ∀ g, σ g s = s) :
    s ∈ (Localization.awayMap (algebraMap A B) d).range := by
  let e := algebraMap A B d
  have he : e ≠ 0 := fun h =>
    hd (FaithfulSMul.algebraMap_injective A B (h.trans (map_zero _).symm))
  have hj := IsLocalization.injective (Localization.Away e)
    (powers_le_nonZeroDivisors_of_noZeroDivisors he)
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj e s
  obtain ⟨a, ha⟩ := hfix b fun g => by
    apply hj
    rw [← hσ, ← hb, map_mul, hs, map_pow, hσ, show ρ g e = e from (ρ g).commutes d]
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp
    (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away d) d n)
  let i := Localization.awayMap (algebraMap A B) d
  refine ⟨algebraMap A (Localization.Away d) a * t, ?_⟩
  have ht' := congrArg i ht
  simp only [i, map_mul, map_pow, awayMap_eq, map_one] at ht'
  rw [map_mul, awayMap_eq, ha, ← hb, mul_assoc, ht', mul_one]

/-- A homomorphism with image in the range of an injection factors uniquely. -/
private lemma factor {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (i : R →+* S) (hi : Function.Injective i) (f : T →+* S)
    (hf : ∀ t, f t ∈ i.range) : ∃! g : T →+* R, i.comp g = f := by
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let g := e.symm.toRingHom.comp (f.codRestrict i.range hf)
  have hg : i.comp g = f := by
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict i.range hf t))
  refine ⟨g, hg, fun g' h => RingHom.ext fun t => hi ?_⟩
  exact DFunLike.congr_fun (h.trans hg.symm) t

/-- The canonical affine presentation of a principal open. -/
abbrev chart (d : A) : (base d).toScheme ≅ Spec (.of (Localization.Away d)) :=
  basicOpenIsoSpecAway (R := .of A) d

@[reassoc] lemma chart_inv_ι (d : A) :
    (chart d).inv ≫ (base d).ι = Spec.map (CommRingCat.ofHom
      (algebraMap A (Localization.Away d))) := by
  rw [Iso.inv_comp_eq]
  exact (basicOpenIsoSpecAway_hom_SpecMap (R := .of A) d).symm

@[reassoc] lemma chart_cover : (chart (algebraMap A B d)).inv ≫ cover B d =
    Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap A B) d)) ≫ (chart d).inv := by
  have e : CommRingCat.ofHom (algebraMap A (Localization.Away d)) ≫
      CommRingCat.ofHom (Localization.awayMap (algebraMap A B) d) =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom
        (algebraMap B (Localization.Away (algebraMap A B d))) := by
    ext a
    exact awayMap_eq d a
  rw [← cancel_mono (base d).ι, Category.assoc, Category.assoc, chart_inv_ι, cover,
    morphismRestrict_ι, ← Spec.map_comp, e, Spec.map_comp]
  exact chart_inv_ι_assoc _ _

lemma chart_act (g : G) :
    ∃ σ : Localization.Away (algebraMap A B d) →+* Localization.Away (algebraMap A B d),
      (∀ b, σ (algebraMap B _ b) = algebraMap B _ (ρ g b)) ∧
      (chart (algebraMap A B d)).inv ≫ act ρ d g⁻¹ =
        Spec.map (CommRingCat.ofHom σ) ≫ (chart (algebraMap A B d)).inv := by
  let e := chart (algebraMap A B d)
  obtain ⟨σ, hσ⟩ := Spec.map_surjective (e.inv ≫ act ρ d g⁻¹ ≫ e.hom)
  refine ⟨σ.hom, ?_, ?_⟩
  case refine_2 =>
    change e.inv ≫ act ρ d g⁻¹ = Spec.map σ ≫ e.inv
    rw [hσ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h : CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap A B d))) ≫ σ =
      CommRingCat.ofHom (ρ g).toRingHom ≫
        CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap A B d))) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hσ, Category.assoc, Category.assoc]
    rw [show e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B _)) = (source B d).ι from
      basicOpenIsoSpecAway_hom_SpecMap (R := .of B) (algebraMap A B d), act_ι, inv_inv]
    exact chart_inv_ι_assoc _ _
  exact fun b => congrArg (fun f => f.hom b) h

/-- The restriction corepresents invariant maps to affine schemes. -/
theorem desc_affine [IsDomain B] [FaithfulSMul A B] (hd : d ≠ 0)
    (hfix : ∀ b : B, (∀ g, ρ g b = b) → ∃ a, algebraMap A B a = b)
    {Y : Scheme.{u}} [IsAffine Y] (m : (source B d).toScheme ⟶ Y)
    (hm : ∀ g, act ρ d g ≫ m = m) :
    ∃! n : (base d).toScheme ⟶ Y, cover B d ≫ n = m := by
  let e := chart (algebraMap A B d)
  let i := Localization.awayMap (algebraMap A B) d
  have hi : Function.Injective i := by
    apply Localization.awayMap_injective_iff.mpr
    intro a ha
    have haz := FaithfulSMul.algebraMap_injective A B (ha.trans (map_zero _).symm)
    exact ⟨0, by simp [haz]⟩
  obtain ⟨f, hf⟩ := Spec.map_surjective (e.inv ≫ m ≫ Y.isoSpec.hom)
  choose σ hσ he using chart_act ρ d
  have hinv (g : G) : f ≫ CommRingCat.ofHom (σ g) = f := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf, ← Category.assoc, ← he, Category.assoc, ← Category.assoc (act _ _ _),
      hm]
  obtain ⟨j, hj, hu⟩ := factor i hi f.hom fun t =>
    fixed_mem_range ρ d hd hfix σ hσ _ fun g => congrArg (fun l => l.hom t) (hinv g)
  let n := (chart d).hom ≫ Spec.map (CommRingCat.ofHom j) ≫ Y.isoSpec.inv
  have hn : (chart d).inv ≫ n ≫ Y.isoSpec.hom = Spec.map (CommRingCat.ofHom j) := by
    simp [n]
  have eq (k : (base d).toScheme ⟶ Y) : cover B d ≫ k = m ↔
      i.comp (Spec.preimage ((chart d).inv ≫ k ≫ Y.isoSpec.hom)).hom = f.hom := by
    rw [← cancel_epi e.inv, ← cancel_mono Y.isoSpec.hom]
    have h : (Spec.preimage ((chart d).inv ≫ k ≫ Y.isoSpec.hom) ≫ CommRingCat.ofHom i = f) ↔
        i.comp (Spec.preimage ((chart d).inv ≫ k ≫ Y.isoSpec.hom)).hom = f.hom :=
      ⟨fun a => congrArg CommRingCat.Hom.hom a, fun a => CommRingCat.hom_ext a⟩
    rw [← h, ← Spec.map_injective.eq_iff, Spec.map_comp, Spec.map_preimage, hf,
      Category.assoc, Category.assoc, Category.assoc, chart_cover_assoc]
  refine ⟨n, (eq n).mpr ?_, fun k hk => ?_⟩
  · rw [hn, Spec.preimage_map]
    exact hj
  · have h := hu _ ((eq k).mp hk)
    rw [← cancel_epi (chart d).inv, ← cancel_mono Y.isoSpec.hom, Category.assoc,
      Category.assoc, hn, ← h]
    exact (Spec.map_preimage _).symm

end Langlands.AlgebraicGeometry.AffineFreeLocus
