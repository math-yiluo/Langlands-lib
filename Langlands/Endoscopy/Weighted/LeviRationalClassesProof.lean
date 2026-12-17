import Langlands.Endoscopy.Weighted.LeviRationalClasses
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.GroupScheme.Dynamic.FlagQuotientProof
import Langlands.GroupScheme.Dynamic.LimitMap

/-! # Rational classes in the stable orbit of a Levi element -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisCocycle StableOrbit TwistedConjugacy
open Langlands.AlgebraicGeometry.PointTopology (RingPoint ringTestMap exists_affineOpenPoint
  openOver openOverι openPointLift openPointMap_injective openPointMap_lift)
open Langlands.AlgebraicGeometry.LangWeil.SpaceFamily (exists_desc_of_aut_invariant spec_hom_ext)

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  {M : GroupScheme (Spec (CommRingCat.of k))}

/-- A Galois-fixed point of a scheme over the ground field descends on an affine open. -/
private theorem descendPoint {Q : Over (Spec (CommRingCat.of k))} (w : cover k L ⟶ Q)
    (hw : ∀ σ : L ≃ₐ[k] L, arrow k L σ ≫ w = w) :
    ∃ y : RingPoint k Q k, ringTestMap k (Algebra.ofId k L) ≫ y = w := by
  obtain ⟨U, z, hz⟩ := exists_affineOpenPoint k Q L w
  let : IsAffine (openOver k Q U.val).left := U.property
  have hz' : z ≫ openOverι k Q U.val = w := hz
  have hfix (σ : L ≃ₐ[k] L) : arrow k L σ ≫ z = z := by
    apply openPointMap_injective k Q L U.val
    refine (Category.assoc (arrow k L σ) z (openOverι k Q U.val)).trans ?_
    refine (congrArg (arrow k L σ ≫ ·) hz').trans ?_
    exact (hw σ).trans hz'.symm
  obtain ⟨a, ha⟩ := exists_desc_of_aut_invariant (κ := k) (Ω := L) z.left
    (fun σ => congrArg CommaMorphism.left (hfix σ))
  have hover : a ≫ (openOver k Q U.val).hom = 𝟙 _ := by
    apply spec_hom_ext (Ω := L)
    rw [← Category.assoc, ha, Category.comp_id]
    exact Over.w z
  have hk : a ≫ (openOver k Q U.val).hom = Spec.algebraMap k k := by
    change _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, hover]
  let p : RingPoint k (openOver k Q U.val) k := Over.homMk a hk
  have hp : ringTestMap k (Algebra.ofId k L) ≫ p = z := Over.OverMorphism.ext ha
  refine ⟨p ≫ openOverι k Q U.val, ?_⟩
  rw [← Category.assoc, hp, hz']

/-- A fixed flag has a rational representative, obtained from a local section at
its descended point. -/
private theorem liftCoset (hM : IsConnectedReductive M)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M)
    (g : M.affinePoints (CommAlgCat.of k L))
    (hg : ∀ σ : L ≃ₐ[k] L, g⁻¹ * (σ • g) ∈ leviPoints L χ) :
    ∃ b : fixedGroup (L ≃ₐ[k] L) (M.affinePoints (CommAlgCat.of k L)),
      b.val⁻¹ * g ∈ (Dynamic.parabolic χ).carrier (cover k L) := by
  obtain ⟨Q, π, -, hfib, hsec⟩ := dynamicFlagQuotientExistence k M hM χ
  have hw (σ : L ≃ₐ[k] L) : arrow k L σ ≫ g ≫ π = g ≫ π := by
    rw [← Category.assoc, eq_comm, hfib]
    exact Dynamic.centralizer_le_parabolic χ _ (hg σ)
  obtain ⟨y, hy⟩ := descendPoint (g ≫ π) hw
  obtain ⟨U, s, hU, hs⟩ := hsec y
  let z := openPointLift k Q k U y hU
  let d : RingPoint k M.X k := z ≫ s
  have hd : d ≫ π = y := by
    refine (Category.assoc z s π).trans ?_
    exact (congrArg (z ≫ ·) hs).trans (openPointMap_lift k Q k U y hU)
  refine ⟨⟨GaloisPoint.extend k L M d, fun σ => GaloisPoint.conjugate_extend k L M σ d⟩, ?_⟩
  apply (hfib _ _ _).mp
  change (ringTestMap k (Algebra.ofId k L) ≫ d) ≫ π = g ≫ π
  rw [Category.assoc, hd, hy]

/-- If the difference cocycle of `g` takes values in the Levi, a rational
left translate of `g` belongs to the Levi. -/
private theorem translateToLevi (hM : IsConnectedReductive M)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M)
    (g : M.affinePoints (CommAlgCat.of k L))
    (hg : ∀ σ : L ≃ₐ[k] L, g⁻¹ * (σ • g) ∈ leviPoints L χ) :
    ∃ a : fixedGroup (L ≃ₐ[k] L) (M.affinePoints (CommAlgCat.of k L)),
      a.val * g ∈ leviPoints L χ := by
  have := hM.isAffineHom
  obtain ⟨b, hb⟩ := liftCoset hM χ g hg
  obtain ⟨r, hr⟩ := Dynamic.exists_hasLimit χ hb
  have hdiff (σ : L ≃ₐ[k] L) :
      (b.val⁻¹ * g)⁻¹ * (σ • (b.val⁻¹ * g)) = g⁻¹ * (σ • g) := by
    rw [smul_mul', smul_inv', b.property σ, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]
  have hrσ (σ : L ≃ₐ[k] L) : r⁻¹ * (σ • r) = g⁻¹ * (σ • g) := by
    have h : Dynamic.HasLimit χ ((b.val⁻¹ * g)⁻¹ * (σ • (b.val⁻¹ * g))) (r⁻¹ * (σ • r)) :=
      (hr.inv χ).mul χ (hr.comp χ (arrow k L σ))
    rw [hdiff] at h
    exact h.unique χ (Dynamic.hasLimit_of_mem_centralizer χ (hg σ))
  have ha (σ : L ≃ₐ[k] L) : σ • (r * g⁻¹) = r * g⁻¹ := by
    rw [smul_mul', smul_inv', inv_mul_eq_iff_eq_mul.mp (hrσ σ), mul_assoc,
      mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨⟨r * g⁻¹, ha⟩, ?_⟩
  change r * g⁻¹ * g ∈ leviPoints L χ
  rw [inv_mul_cancel_right]
  exact hr.mem_centralizer χ

/-- Waldspurger §5.4 (4) in the group-action formulation. -/
theorem leviRationalClasses : LeviRationalClassesStatement.{u, v} := by
  intro k L _ _ _ _ M hM χ X _ _ _ x hstab
  let := leviGaloisAction L χ
  constructor
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro p q h
    simp only [leviClassMap, Quotient.map_mk, Quotient.eq] at h
    obtain ⟨a, ha⟩ := h
    change a.val • q.val = p.val at ha
    obtain ⟨r, hr⟩ := p.property.1
    obtain ⟨s, hs⟩ := q.property.1
    change r.val • x.val = p.val at hr
    change s.val • x.val = q.val at hs
    have hfix : r.val⁻¹ * (a.val * s.val) ∈ isotropy (M.affinePoints (CommAlgCat.of k L)) x := by
      change (r.val⁻¹ * (a.val * s.val)) • x.val = x.val
      rw [mul_smul, mul_smul, hs, ha, ← hr, inv_smul_smul]
    have hmem := mul_mem (mul_mem r.property (hstab hfix)) (inv_mem s.property)
    rw [mul_inv_cancel_left, mul_inv_cancel_right] at hmem
    let aR : fixedGroup (L ≃ₐ[k] L) (leviPoints L χ) :=
      ⟨⟨a.val, hmem⟩, fun σ => Subtype.ext (a.property σ)⟩
    exact Quotient.sound ⟨aR, ha⟩
  · intro c
    refine Quotient.inductionOn c ?_
    intro p
    obtain ⟨g, hg⟩ := p.property.1
    change g • x.val = p.val at hg
    let t : Transporter (M.affinePoints (CommAlgCat.of k L)) x :=
      ⟨g, by rw [hg]; exact p.property.2⟩
    obtain ⟨a, ha⟩ := translateToLevi hM χ g
      (fun σ => hstab ((transporterCocycle _ x t).val σ).property)
    have hfixed : a.val • p.val ∈ MulAction.fixedPoints (L ≃ₐ[k] L) X := by
      intro σ
      rw [smul_distrib_smul, a.property σ, p.property.2 σ]
    have horbit : a.val • p.val ∈ MulAction.orbit (leviPoints L χ) x.val := by
      refine ⟨⟨a.val * g, ha⟩, ?_⟩
      change (a.val * g) • x.val = _
      rw [mul_smul, hg]
    exact ⟨Quotient.mk _ ⟨a.val • p.val, horbit, hfixed⟩, Quotient.sound ⟨a, rfl⟩⟩

end Langlands.Endoscopy.Weighted
