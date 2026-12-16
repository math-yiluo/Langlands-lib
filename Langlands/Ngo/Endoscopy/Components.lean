import Langlands.Ngo.Endoscopy.Normalizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Components of the full centralizer of a dual torus element -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme SemidirectProduct

/-- An embedding identifying the dual endoscopic group with the actual neutral
component, with the prescribed map on the torus. -/
def IsDualNeutralEmbedding (D : BasedDatum.{0,0,0}) (κ : DualTorus D)
    (b : (kappaRootDatum D κ).Base) (i : complexDual (kappaDatum D κ b) ⟶ complexDual D) : Prop :=
  dualTorusInclusion (kappaDatum D κ b) ≫ i = dualTorusInclusion D ∧
  ∃ (C : GroupScheme (Spec (CommRingCat.of ℂ))) (j : C ⟶ complexDual D),
    (dualCentralizer D κ).IsRepresentedBy j ∧ IsClosedSubgroup j ∧
    ∃ hs : Smooth C.X.hom, ∃ ha : IsAffineHom C.X.hom,
      letI := hs
      letI := ha
      ∃ e : complexDual (kappaDatum D κ b) ≅ identityComponent C,
        i = e.hom ≫ identityComponentι C ≫ j

variable (D : BasedDatum.{0,0,0}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)

theorem DualCentralizerStatement.exists_neutral (h : DualCentralizerStatement)
    (hb : IsKappaBase D κ b) :
    ∃ i, IsDualNeutralEmbedding D κ b i := by
  obtain ⟨C, j, hj, hc⟩ := dualCentralizer_representable D κ
  obtain ⟨hs, ha, _, e, he⟩ := h D κ b hb C j hj hc
  exact ⟨_, he, C, j, hj, hc, hs, ha, e, rfl⟩

/-- Map the complex points of the neutral model into the first factor. -/
def dualNeutralPoints (i : complexDual (kappaDatum D κ b) ⟶ complexDual D) :
    DualPoints (kappaDatum D κ b) →* ExtendedDual D :=
  inl.comp {
    toFun := fun x => x ≫ i.hom.hom
    map_one' := by simp
    map_mul' := fun _ _ => MonObj.mul_comp _ _ _ }

/-- The subgroup of the full centralizer belonging to the neutral component. -/
def dualNeutralSubgroup (i : complexDual (kappaDatum D κ b) ⟶ complexDual D) :
    Subgroup (extendedCentralizer D κ) :=
  (dualNeutralPoints D κ b i).range.comap (extendedCentralizer D κ).subtype

/-- The quotient is normalized by the representatives preserving positive roots. -/
def IsDualComponentQuotient (D : BasedDatum.{0,0,0}) (κ : DualTorus D)
    (b : (kappaRootDatum D κ).Base) (i : complexDual (kappaDatum D κ b) ⟶ complexDual D)
    (q : extendedNormalizer D →* ExtendedWeyl D)
    (π : extendedCentralizer D κ →* KappaPi0 D κ b) : Prop :=
  π.ker = dualNeutralSubgroup D κ b i ∧
    ∀ (n : extendedNormalizer D) (hn : n.val ∈ extendedCentralizer D κ) (p : KappaPi0 D κ b),
      q n = kappaTheta D κ b p → π ⟨n.val, hn⟩ = p

/-- The comparison with the extended Weyl stabilizer on any compatible models. -/
def DualComponentsStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base),
    IsKappaBase D κ b →
    ∀ (i : complexDual (kappaDatum D κ b) ⟶ complexDual D), IsDualNeutralEmbedding D κ b i →
    ∀ (q : extendedNormalizer D →* ExtendedWeyl D), IsDualWeylQuotient D q →
    ∃ π, IsDualComponentQuotient D κ b i q π

variable {D κ b} {i : complexDual (kappaDatum D κ b) ⟶ complexDual D}
  {q : extendedNormalizer D →* ExtendedWeyl D} {π : extendedCentralizer D κ →* KappaPi0 D κ b}
  (hπ : IsDualComponentQuotient D κ b i q π) (hq : IsDualWeylQuotient D q)

theorem IsDualNeutralEmbedding.mem_centralizer (hi : IsDualNeutralEmbedding D κ b i)
    (x : DualPoints (kappaDatum D κ b)) :
    dualNeutralPoints D κ b i x ∈ extendedCentralizer D κ := by
  obtain ⟨_, C, j, hj, _, hs, ha, e, rfl⟩ := hi
  have hm : x ≫ (e.hom ≫ identityComponentι C ≫ j).hom.hom ∈
      (dualCentralizer D κ).carrier _ := by
    rw [← hj.2, SubgroupFunctor.mem_range]
    exact ⟨x ≫ e.hom.hom.hom ≫ (identityComponentι C).hom.hom, by
      simp only [Category.assoc]
      rfl⟩
  rw [dualCentralizer, mem_pointCentralizer, toUnit_unique (toUnit _) (𝟙 _),
    Category.id_comp] at hm
  rw [extendedCentralizer, Subgroup.mem_centralizer_singleton_iff]
  exact (map_mul (inl (φ := dualPointAction D)) _ _).symm.trans
    ((congrArg (inl (φ := dualPointAction D)) hm).trans (map_mul _ _ _))

include hq in
theorem IsDualWeylQuotient.lift_positive (p : KappaPi0 D κ b) :
    ∃ n : extendedNormalizer D, n.val ∈ extendedCentralizer D κ ∧ q n = kappaTheta D κ b p := by
  obtain ⟨n, hn⟩ := hq.1 (kappaTheta D κ b p)
  refine ⟨n, (hq.mem_centralizer κ n).mpr ?_, hn⟩
  rw [hn]
  exact p.val.property

include hπ hq in
theorem IsDualComponentQuotient.surjective : Function.Surjective π := by
  intro p
  obtain ⟨n, hn, he⟩ := hq.lift_positive p
  exact ⟨⟨n.val, hn⟩, hπ.2 n hn p he⟩

include hπ in
theorem IsDualComponentQuotient.normal : (dualNeutralSubgroup D κ b i).Normal := by
  rw [← hπ.1]
  infer_instance

/-- The isomorphism on the actual quotient by the points of the neutral component. -/
def IsDualComponentQuotient.equiv (hπ : IsDualComponentQuotient D κ b i q π)
    (hq : IsDualWeylQuotient D q) :
    letI := hπ.normal
    (extendedCentralizer D κ ⧸ dualNeutralSubgroup D κ b i) ≃* KappaPi0 D κ b :=
  letI := hπ.normal
  (QuotientGroup.quotientMulEquivOfEq hπ.1.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π (hπ.surjective hq))

include hπ hq in
theorem IsDualComponentQuotient.unique {π' : extendedCentralizer D κ →* KappaPi0 D κ b}
    (hπ' : IsDualComponentQuotient D κ b i q π') : π = π' := by
  apply MonoidHom.ext
  intro z
  obtain ⟨n, hn, he⟩ := hq.lift_positive (π z)
  let u : extendedCentralizer D κ := ⟨n.val, hn⟩
  have h : z * u⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show π u = π z from hπ.2 n hn _ he, mul_inv_cancel]
  rw [hπ.1, ← hπ'.1, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
  exact (h.trans (hπ'.2 n hn _ he)).symm

include hπ hq in
theorem IsDualComponentQuotient.outer (z : extendedCentralizer D κ) :
    kappaOG D κ b (π z) = z.val.right := by
  obtain ⟨n, hn, he⟩ := hq.lift_positive (π z)
  let u : extendedCentralizer D κ := ⟨n.val, hn⟩
  have h : z * u⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show π u = π z from hπ.2 n hn _ he, mul_inv_cancel]
  rw [hπ.1] at h
  obtain ⟨x, hx⟩ := h
  have hr := congrArg (fun y : ExtendedDual D => y.right) hx
  change (1 : basedAutomorphisms D.datum D.base) = z.val.right * n.val.right⁻¹ at hr
  change (kappaTheta D κ b (π z)).right = _
  rw [← he, hq.2.2.1]
  exact (mul_inv_eq_one.mp hr.symm).symm

end Langlands.Ngo
