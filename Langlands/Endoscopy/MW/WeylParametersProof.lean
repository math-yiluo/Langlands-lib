import Langlands.Endoscopy.MW.WeylParameters
import Langlands.Endoscopy.MW.LeviWeylProof
import Langlands.Endoscopy.MW.SplitCenterProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Functoriality of twisted Levi parameters under rational Weyl transport -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace
open scoped CategoryTheory.MonObj Pointwise

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

namespace LeviSpace
open SubgroupFunctor

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A B H : LeviSpace θ} {g h : rationalPoints G}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false

private theorem cancel_m {K : GroupScheme (Spec (CommRingCat.of F))} {a b : K ⟶ A.M}
    (he : a ≫ A.m = b ≫ A.m) : a = b := by
  have := A.mono_m
  apply Grp.hom_ext
  apply (cancel_mono A.m.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]

theorem inclusion_ext (C : A.Center) {a b : S ⟶ C.torus}
    (he : CommGroupScheme.groupHom a ≫ A.inclusion C =
      CommGroupScheme.groupHom b ≫ A.inclusion C) : a = b := by
  apply C.hom_ext
  apply cancel_m (A := A)
  simpa only [Category.assoc, inclusion] using he

theorem Transports.exists_iso (hg : A.Transports B g) :
    ∃ e : A.M ≅ B.M, e.hom ≫ B.m = A.m ≫ (G.innerIso g).hom := by
  have := A.mono_m
  have hi : IsIso (G.innerIso g).hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso (G.innerIso g)).hom)
  have hA : (range B.m).IsRepresentedBy (A.m ≫ (G.innerIso g).hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, hg.range_eq⟩
  have hB : (range B.m).IsRepresentedBy B.m := ⟨B.mono_m, rfl⟩
  exact ⟨hA.isoOfIsRepresentedBy hB, hA.isoOfIsRepresentedBy_hom_comp hB⟩

private theorem central_conj {f : S.toGrp ⟶ A.M} (hf : IsCentral f) (hg : g ∈ A.points) :
    (f ≫ A.m) ≫ (G.innerIso g).hom = f ≫ A.m := by
  obtain ⟨p, rfl⟩ := mem_range.mp hg
  have hp : f ≫ (A.M.innerIso p).hom = f := by
    apply hom_ext_points
    intro T x
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      ← (commute_of_mem_center (hf T x) (A.M.constantPoint p T)).eq, mul_inv_cancel_right]
  rw [Category.assoc, ← innerIso_hom_comp, ← Category.assoc, hp]

private theorem restrict_act (A : LeviSpace θ) :
    A.origin.actM.hom ≫ A.m = A.m ≫ (adjointAt θ A.origin.z).hom := by
  rw [ParabolicPair.m, ← Category.assoc, A.origin.restrictM, Category.assoc,
    A.origin.restrictP, Category.assoc]

/-- Invariance of a central map can be tested with any rational origin. -/
theorem fixed_iff {f : S.toGrp ⟶ A.M} (hf : IsCentral f)
    {z : rationalPoints G} (hz : z ∈ A.leviPoints θ (Over.mk (𝟙 _))) :
    f ≫ A.origin.actM.hom = f ↔ (f ≫ A.m) ≫ (adjointAt θ z).hom = f ≫ A.m := by
  rw [A.levi_iff A.origin, constantPoint_rationalPoint] at hz
  have hc := central_conj (A := A) hf hz
  have he : (adjointAt θ z).hom =
      (adjointAt θ A.origin.z).hom ≫ (G.innerIso (z * A.origin.z⁻¹)).hom := by
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
      ← innerIso_mul_hom, inv_mul_cancel_right]
  conv_rhs => rhs; rw [← hc]
  rw [he, ← Category.assoc, cancel_mono]
  rw [Category.assoc, ← restrict_act, ← Category.assoc]
  exact ⟨fun h => by rw [h], fun h => cancel_m (A := A) h⟩

private theorem adjoint_transport (θ : G ≅ G) (g z : rationalPoints G) :
    (adjointAt θ z).hom ≫ (G.innerIso g).hom =
      (G.innerIso g).hom ≫ (adjointAt θ (twistedConjugate θ g z)).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    ← innerIso_mul_hom, ← Category.assoc, innerIso_hom_comp, Category.assoc,
    ← innerIso_mul_hom, twistedConjugate, constantPoint_rationalPoint, inv_mul_cancel_right]

theorem inclusion_fixed (C : A.Center) :
    A.inclusion C ≫ (adjointAt θ A.origin.z).hom = A.inclusion C := by
  rw [inclusion, Category.assoc, ← restrict_act, ← Category.assoc, C.fixed]

theorem Transports.exists_center_map (hg : A.Transports B g) (C : A.Center) (D : B.Center) :
    ∃ a : C.torus ⟶ D.torus, CommGroupScheme.groupHom a ≫ B.inclusion D =
      A.inclusion C ≫ (G.innerIso g).hom := by
  obtain ⟨e, he⟩ := hg.exists_iso
  have hf := C.central.2.comp_iso e
  have hcomp : (C.i ≫ e.hom) ≫ B.m = A.inclusion C ≫ (G.innerIso g).hom := by
    rw [Category.assoc, he, inclusion, Category.assoc C.i]
  have hz := ((transports_iff A B g).mp hg).2
  have hfix : (C.i ≫ e.hom) ≫ B.origin.actM.hom = C.i ≫ e.hom := by
    apply (fixed_iff (A := B) hf hz).mpr
    rw [hcomp, Category.assoc, ← adjoint_transport, ← Category.assoc, inclusion_fixed]
  obtain ⟨a, ha⟩ := D.universal _ _ C.central.1.1 hf hfix
  exact ⟨a, by rw [inclusion, ← Category.assoc, ha, hcomp]⟩

private theorem compose_over {C : A.Center} {D : B.Center} {E : H.Center}
    {a : C.torus ⟶ D.torus} {b : D.torus ⟶ E.torus}
    (ha : CommGroupScheme.groupHom a ≫ B.inclusion D = A.inclusion C ≫ (G.innerIso g).hom)
    (hb : CommGroupScheme.groupHom b ≫ H.inclusion E = B.inclusion D ≫ (G.innerIso h).hom) :
    CommGroupScheme.groupHom (a ≫ b) ≫ H.inclusion E =
      A.inclusion C ≫ (G.innerIso (h * g)).hom := by
  change CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom b ≫ H.inclusion E = _
  rw [hb, ← Category.assoc, ha, Category.assoc, innerIso_mul_hom]

private theorem inverse_over {C : A.Center} {D : B.Center}
    {a : C.torus ⟶ D.torus} {b : D.torus ⟶ C.torus}
    (ha : CommGroupScheme.groupHom a ≫ B.inclusion D = A.inclusion C ≫ (G.innerIso g).hom)
    (hb : CommGroupScheme.groupHom b ≫ A.inclusion C = B.inclusion D ≫ (G.innerIso h).hom)
    (hi : h * g = 1) : a ≫ b = 𝟙 _ := by
  apply inclusion_ext C
  rw [compose_over ha hb, hi, innerIso_one_hom, Category.comp_id]
  exact (Category.id_comp _).symm

theorem Transports.exists_center_iso (hg : A.Transports B g) (C : A.Center) (D : B.Center) :
    ∃ e : C.torus ≅ D.torus, ∀ h ∈ A.coset g,
      CommGroupScheme.groupHom e.hom ≫ B.inclusion D = A.inclusion C ≫ (G.innerIso h).hom := by
  obtain ⟨a, ha⟩ := hg.exists_center_map C D
  obtain ⟨b, hb⟩ := hg.inv.exists_center_map D C
  refine ⟨⟨a, b, inverse_over ha hb (inv_mul_cancel g), inverse_over hb ha (mul_inv_cancel g)⟩,
    fun h hh => ?_⟩
  have hc : A.inclusion C ≫ (G.innerIso (g⁻¹ * h)).hom = A.inclusion C :=
    central_conj (A := A) C.central.2 hh
  change CommGroupScheme.groupHom a ≫ _ = _
  rw [ha]
  conv_lhs => lhs; rw [← hc]
  rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left]

private theorem real_id (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    cocharacterMapReal (𝟙 S) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r ν
  rw [cocharacterMapReal_tmul, Category.comp_id]
  rfl

private theorem real_comp {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : S ⟶ T) (b : T ⟶ U) :
    cocharacterMapReal (a ≫ b) = (cocharacterMapReal b).comp (cocharacterMapReal a) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r ν
  simp only [cocharacterMapReal_tmul, LinearMap.comp_apply, Category.assoc]

private def realIso {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : S ≅ T) : V S ≃ₗ[ℝ] V T :=
  LinearEquiv.ofLinearMap (cocharacterMapReal e.hom) (cocharacterMapReal e.inv)
    (by rw [← real_comp, e.inv_hom_id, real_id])
    (by rw [← real_comp, e.hom_inv_id, real_id])

namespace ParameterMap

variable {C : A.Center} {D : B.Center} {E : H.Center} {s t : Set (rationalPoints G)}

private theorem unique_of_mem (hg : g ∈ s) (p q : ParameterMap C D s) : p = q := by
  have he : p.torusIso = q.torusIso :=
    Iso.ext (inclusion_ext D ((p.conjugates g hg).trans (q.conjugates g hg).symm))
  have hl : p.linear = q.linear := by
    apply LinearEquiv.toLinearMap_injective
    rw [p.induced, q.induced, he]
  cases p
  cases q
  cases he
  cases hl
  rfl

private theorem mem_coset (A : LeviSpace θ) (g : rationalPoints G) : g ∈ A.coset g := by
  change g⁻¹ * g ∈ A.points
  rw [inv_mul_cancel]
  exact A.points.one_mem

theorem exists_unique (C : A.Center) (D : B.Center) (hs : s ∈ A.weyl B) :
    Nonempty (ParameterMap C D s) ∧ Subsingleton (ParameterMap C D s) := by
  obtain ⟨g, hg, rfl⟩ := hs
  obtain ⟨e, he⟩ := hg.exists_center_iso C D
  exact ⟨⟨⟨e, realIso e, he, rfl⟩⟩, ⟨unique_of_mem (mem_coset A g)⟩⟩

theorem identity (p : ParameterMap C C ↑A.points) :
    p.torusIso = Iso.refl _ ∧ p.linear = LinearEquiv.refl ℝ _ := by
  have he : p.torusIso = Iso.refl _ := by
    apply Iso.ext
    apply inclusion_ext C
    rw [p.conjugates 1 A.points.one_mem, innerIso_one_hom, Category.comp_id]
    exact (Category.id_comp _).symm
  refine ⟨he, LinearEquiv.toLinearMap_injective ?_⟩
  rw [p.induced, he, Iso.refl_hom, real_id]
  rfl

theorem composition (hs : s ∈ A.weyl B) (ht : t ∈ B.weyl H)
    (p : ParameterMap C D s) (q : ParameterMap D E t) (r : ParameterMap C E (t * s)) :
    r.torusIso = p.torusIso ≪≫ q.torusIso ∧ r.linear = p.linear.trans q.linear := by
  obtain ⟨g, _, rfl⟩ := hs
  obtain ⟨h, _, rfl⟩ := ht
  have he : r.torusIso = p.torusIso ≪≫ q.torusIso := by
    apply Iso.ext
    apply inclusion_ext E
    rw [Iso.trans_hom, compose_over (p.conjugates g (mem_coset A g))
      (q.conjugates h (mem_coset B h))]
    exact r.conjugates _ ⟨h, mem_coset B h, g, mem_coset A g, rfl⟩
  refine ⟨he, LinearEquiv.toLinearMap_injective ?_⟩
  change r.linear.toLinearMap = q.linear.toLinearMap.comp p.linear.toLinearMap
  rw [r.induced, p.induced, q.induced, he, Iso.trans_hom, real_comp]

end ParameterMap

theorem weyl_mul {s t : Set (rationalPoints G)} (hs : s ∈ A.weyl B) (ht : t ∈ B.weyl H) :
    t * s ∈ A.weyl H := by
  obtain ⟨g, hg, rfl⟩ := hs
  obtain ⟨h, hh, rfl⟩ := ht
  exact ⟨_, hh.mul hg, hg.coset_mul h⟩

end LeviSpace

theorem weylParameters : WeylParametersStatement.{u} := by
  intro F _ G θ A
  exact ⟨SplitCenter.exists_of_reductive A.origin.actM A.levi.isConnectedReductive,
    fun _ C D _ => LeviSpace.ParameterMap.exists_unique C D,
    fun _ => LeviSpace.ParameterMap.identity,
    fun _ _ _ _ _ _ _ hs ht =>
      ⟨LeviSpace.weyl_mul hs ht, LeviSpace.ParameterMap.composition hs ht⟩⟩

end Langlands.Endoscopy.MW
