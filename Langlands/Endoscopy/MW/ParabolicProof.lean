import Langlands.Endoscopy.MW.Parabolic
import Langlands.GroupScheme.Rational.ParabolicNormalizerProof
import Langlands.GroupScheme.RelativeLevi.FieldNormalizer
import Langlands.GroupScheme.Rational.RationalLeviConjugacyProof
import Langlands.GroupScheme.Rational.LeviAmbientTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Normalizers of twisted parabolic pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer SubgroupFunctor

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {T : Over (Spec (CommRingCat.of F))}

namespace ParabolicPair

/-- Conjugation by a rational point in the chart acts via `adjointAt`. -/
theorem twistedNormalizer_base_iff (D : SubgroupFunctor G) (z : rationalPoints G) :
    z ∈ twistedNormalizer θ D (Over.mk (𝟙 _)) ↔
      ∀ U (x : U ⟶ G.X), x ≫ (adjointAt θ z).hom.hom.hom ∈ D.carrier U ↔
        x ∈ D.carrier U := by
  have he (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X) :
      x ≫ (adjointAt θ z).hom.hom.hom =
        G.constantPoint z U * (x ≫ θ.hom.hom.hom) * (G.constantPoint z U)⁻¹ := by
    rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  constructor
  · intro h U x
    have hh := h U (Over.homMk U.hom (by simp)) x
    rw [comp_eq_constantPoint _ z] at hh
    rw [he]
    exact hh
  · intro h U a x
    rw [comp_eq_constantPoint a z, ← he]
    exact h U x

private theorem comp_surj (e : G ≅ G) (x : T ⟶ G.X) :
    ∃ y : T ⟶ G.X, y ≫ e.hom.hom.hom = x := by
  exact ⟨x ≫ e.inv.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom,
    Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]⟩

theorem twistedNormalizer_range_iff (i : H ⟶ G) [Mono i.hom.hom] (z : rationalPoints G) :
    z ∈ twistedNormalizer θ (range i) (Over.mk (𝟙 _)) ↔
      ∃ β : H ≅ H, β.hom ≫ i = i ≫ (adjointAt θ z).hom := by
  rw [twistedNormalizer_base_iff]
  let e := adjointAt θ z
  have he : IsIso e.hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
  constructor
  · intro h
    have hi : (range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
    have hj : (range i).IsRepresentedBy (i ≫ e.hom) := by
      refine ⟨by rw [Grp.comp_hom_hom]; infer_instance, ?_⟩
      ext U x
      obtain ⟨y, rfl⟩ := comp_surj e x
      rw [show e = adjointAt θ z from rfl, h, mem_range, mem_range]
      simp only [Grp.comp_hom_hom, ← Category.assoc, show adjointAt θ z = e from rfl,
        cancel_mono]
    exact ⟨hj.isoOfIsRepresentedBy hi, hj.isoOfIsRepresentedBy_hom_comp hi⟩
  · rintro ⟨β, hβ⟩ U x
    have hr : range (i ≫ e.hom) = range i := by rw [← show β.hom ≫ i = i ≫ e.hom from hβ,
      range_iso_comp]
    change x ≫ e.hom.hom.hom ∈ _ ↔ _
    conv_lhs => rw [← hr]
    simp only [mem_range, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

theorem mem_twistedNormalizer_iff {D : SubgroupFunctor G} {z : rationalPoints G}
    (hz : z ∈ twistedNormalizer θ D (Over.mk (𝟙 _))) (p : T ⟶ G.X) :
    p ∈ twistedNormalizer θ D T ↔
      p * (G.constantPoint z T)⁻¹ ∈ D.normalizer.carrier T := by
  have hz' := (twistedNormalizer_base_iff D z).mp hz
  have he (U : Over (Spec (CommRingCat.of F))) (a : U ⟶ T) (x : U ⟶ G.X) :
      (a ≫ (p * (G.constantPoint z T)⁻¹)) * (x ≫ (adjointAt θ z).hom.hom.hom) *
        (a ≫ (p * (G.constantPoint z T)⁻¹))⁻¹ =
        (a ≫ p) * (x ≫ θ.hom.hom.hom) * (a ≫ p)⁻¹ := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, constantPoint_naturality, adjointAt,
      Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    group
  constructor
  · intro hp U a y hy
    let q := a ≫ (p * (G.constantPoint z T)⁻¹)
    have h (w : U ⟶ G.X) : q * w * q⁻¹ ∈ D.carrier U ↔ w ∈ D.carrier U := by
      obtain ⟨x, rfl⟩ := comp_surj (adjointAt θ z) w
      unfold q
      rw [he, hz']
      exact hp U a x
    refine ⟨(h y).mpr hy, (h _).mp ?_⟩
    change q * (q⁻¹ * y * q) * q⁻¹ ∈ D.carrier U
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  · intro hp U a x
    rw [← he, ← hz' U x]
    constructor
    · intro h
      have hh := (hp U a _ h).2
      simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using hh
    · exact fun h => (hp U a _ h).1

variable (A : ParabolicPair G)

theorem mono_i : Mono A.i.hom.hom := by
  have : IsClosedImmersion A.i.hom.hom.left := A.parabolic.isClosedSubgroup
  exact Over.mono_of_mono_left _

theorem mono_m : Mono A.m.hom.hom := by
  have : IsClosedImmersion A.l.hom.hom.left := A.levi.isClosedSubgroup
  have : Mono A.l.hom.hom := Over.mono_of_mono_left _
  have := A.mono_i
  rw [m, Grp.comp_hom_hom]
  infer_instance

theorem exists_origin_of_parabolic (h : (A.parabolicPoints θ (Over.mk (𝟙 _))).Nonempty) :
    Nonempty (A.Origin θ) := by
  have := A.mono_i
  obtain ⟨p, hp⟩ := h
  obtain ⟨δ, hδ⟩ := (twistedNormalizer_range_iff A.i p).mp hp
  obtain ⟨U, r, hr, -⟩ := A.levi.exists_unipotentRadical
  obtain ⟨q, ⟨β, hβ⟩, -⟩ := rationalLeviConjugacy F G A.reductive A.P A.i A.parabolic
    A.M A.M (A.l ≫ δ.hom) A.l (A.levi.comp_iso δ) A.levi U r hr
  let u := q ≫ r.hom.hom
  refine ⟨⟨(u ≫ A.i.hom.hom) * p, δ ≪≫ A.P.innerIso u, β, ?_, ?_⟩⟩
  · rw [Iso.trans_hom, Category.assoc, innerIso_hom_comp, ← Category.assoc, hδ,
      adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom]
    simp only [Category.assoc]
  · rw [Iso.trans_hom, ← Category.assoc]
    exact hβ.symm

theorem origin_iff (z : rationalPoints G) :
    z ∈ A.leviPoints θ (Over.mk (𝟙 _)) ↔ ∃ o : A.Origin θ, o.z = z := by
  have := A.mono_i
  have := A.mono_m
  rw [leviPoints, parabolicPoints, Set.mem_inter_iff, twistedNormalizer_range_iff,
    twistedNormalizer_range_iff]
  constructor
  · rintro ⟨⟨δ, hδ⟩, β, hβ⟩
    refine ⟨⟨z, δ, β, hδ, ?_⟩, rfl⟩
    apply (show (range A.i).IsRepresentedBy A.i from ⟨inferInstance, rfl⟩).hom_ext
    rw [Category.assoc, Category.assoc, hδ, ← Category.assoc A.l A.i]
    exact hβ
  · rintro ⟨o, rfl⟩
    refine ⟨⟨o.actP, o.restrictP⟩, o.actM, ?_⟩
    rw [m, ← Category.assoc, o.restrictM, Category.assoc, o.restrictP, Category.assoc]

theorem mem_m_iff (x : T ⟶ A.P.X) :
    x ≫ A.i.hom.hom ∈ (range A.m).carrier T ↔ x ∈ (range A.l).carrier T := by
  have := A.mono_i
  simp only [mem_range, m, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- The joint normalizer is the Levi itself, even on nonreduced tests. -/
theorem joint_iff (x : T ⟶ G.X) :
    x ∈ (range A.i).normalizer.carrier T ∧ x ∈ (range A.m).normalizer.carrier T ↔
      x ∈ (range A.m).carrier T := by
  rw [parabolicSelfNormalizer F G A.reductive A.P A.i A.parabolic]
  constructor
  · rintro ⟨⟨y, rfl⟩, hm⟩
    have hy : y ∈ (range A.l).normalizer.carrier T := by
      intro V a b hb
      have hh := hm V a _ ((A.mem_m_iff b).mpr hb)
      rw [← A.mem_m_iff, ← A.mem_m_iff]
      simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
      exact hh
    obtain ⟨U, r, hr, hiso⟩ := A.levi.exists_unipotentRadical
    have := hiso
    rw [RelativeLevi.normalizer_eq_of_field_radical A.i A.l r A.reductive A.parabolic hr.1] at hy
    exact (A.mem_m_iff y).mpr hy
  · intro hx
    refine ⟨?_, (range A.m).le_normalizer T hx⟩
    rw [mem_range] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y ≫ A.l.hom.hom, by rw [m, Grp.comp_hom_hom, Category.assoc]⟩

theorem parabolic_iff (o : A.Origin θ) (p : T ⟶ G.X) :
    p ∈ A.parabolicPoints θ T ↔ p * (G.constantPoint o.z T)⁻¹ ∈ (range A.i).carrier T := by
  have hz := (A.origin_iff o.z).mpr ⟨o, rfl⟩
  rw [parabolicPoints, mem_twistedNormalizer_iff hz.1,
    parabolicSelfNormalizer F G A.reductive A.P A.i A.parabolic]

theorem levi_iff (o : A.Origin θ) (p : T ⟶ G.X) :
    p ∈ A.leviPoints θ T ↔ p * (G.constantPoint o.z T)⁻¹ ∈ (range A.m).carrier T := by
  have hz := (A.origin_iff o.z).mpr ⟨o, rfl⟩
  rw [leviPoints, Set.mem_inter_iff, parabolicPoints, mem_twistedNormalizer_iff hz.1,
    mem_twistedNormalizer_iff hz.2, A.joint_iff]

private theorem chart (i : H ⟶ G) [Mono i.hom.hom] (z : rationalPoints G) (β : H ≅ H)
    (hβ : β.hom ≫ i = i ≫ (adjointAt θ z).hom)
    (X : ∀ T : Over (Spec (CommRingCat.of F)), Set (T ⟶ G.X))
    (hX : ∀ T (p : T ⟶ G.X), p ∈ X T ↔ p * (G.constantPoint z T)⁻¹ ∈ (range i).carrier T) :
    IsSpaceChart θ β i z X := by
  refine ⟨?_, ?_, ?_⟩
  · intro T p
    rw [hX, mem_range]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · change translateInclusion i z x = p
        rw [translateInclusion, hx, inv_mul_cancel_right]
      · intro y hy
        apply (cancel_mono i.hom.hom).mp
        rw [hx, ← hy, translateInclusion, mul_inv_cancel_right]
    · rintro ⟨x, rfl, _⟩
      exact ⟨x, by rw [translateInclusion, mul_inv_cancel_right]⟩
  · intro T U a x
    rw [translateInclusion, translateInclusion, MonObj.comp_mul, Category.assoc,
      constantPoint_naturality]
  · intro T g x h
    rw [translateInclusion, translateInclusion, MonObj.mul_comp, MonObj.mul_comp,
      Category.assoc, ← Grp.comp_hom_hom, hβ, Grp.comp_hom_hom, ← Category.assoc,
      adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem charts (o : A.Origin θ) :
    IsSpaceChart θ o.actP A.i o.z (A.parabolicPoints θ) ∧
    IsSpaceChart θ o.actM A.m o.z (A.leviPoints θ) := by
  have := A.mono_i
  have := A.mono_m
  refine ⟨chart A.i o.z o.actP o.restrictP _ (fun _ => A.parabolic_iff o),
    chart A.m o.z o.actM ?_ _ (fun _ => A.levi_iff o)⟩
  rw [m, ← Category.assoc, o.restrictM, Category.assoc, o.restrictP, Category.assoc]

theorem ordinary (T : Over (Spec (CommRingCat.of F))) :
    A.parabolicPoints (Iso.refl G) T = (range A.i).carrier T ∧
    A.leviPoints (Iso.refl G) T = (range A.m).carrier T := by
  let o : A.Origin (Iso.refl G) :=
    ⟨1, Iso.refl A.P, Iso.refl A.M,
      by simp [adjointAt, G.innerIso_one_hom], by simp⟩
  have ho : G.constantPoint o.z T = 1 := G.constantPoint_one T
  constructor
  · ext p
    rw [A.parabolic_iff o, ho, inv_one, mul_one]
    rfl
  · ext p
    rw [A.levi_iff o, ho, inv_one, mul_one]
    rfl

end ParabolicPair

theorem parabolicSpaces : ParabolicSpacesStatement.{u} := by
  intro F _ G A θ
  exact ⟨A.exists_origin_of_parabolic, A.origin_iff, A.charts, A.ordinary⟩

end Langlands.Endoscopy.MW
