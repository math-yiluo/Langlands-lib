import Langlands.Endoscopy.LieGlobal.LieLocalization
import Langlands.Endoscopy.LieGlobal.JointDescentProof
import Langlands.Stabilization.Elliptic.FirstObstructionDescent
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Comparing the rational images using common conjugators -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global GroupScheme Stabilization.Elliptic Stabilization.TwistedElliptic

universe u

set_option backward.isDefEq.respectTransparency false

namespace LieLocalization

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

local notation "K" => AlgebraicClosure k
local notation "A" => Adeles k
local notation "B" => GeomAdeles k
local notation "l" => (Algebra.TensorProduct.includeLeft : K →ₐ[k] B)
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[k] B)

variable {X : Additive (lieKernel G (AlgebraicClosure k))}
  {t : Lie.AffinePoints G (AlgebraicClosure k)} {Y : Additive (lieKernel G (Adeles k))}
  {y : AdelicGroupPoints k G}

private theorem fixed_ring (b : B) :
    b ∈ Set.range j ↔ ∀ σ : K ≃ₐ[k] K, Adelic.sigma σ b = b := by
  refine ⟨?_, exists_adele_of_fixed b⟩
  rintro ⟨a, rfl⟩ σ
  simp [Adelic.sigma]

private theorem change_coeff (σ : K ≃ₐ[k] K) :
    lieKernelMapLinear G (Adelic.sigma σ) (lieKernelMapLinear G l X) =
      lieKernelMapLinear G l (lieKernelMapLinear G σ.toAlgHom X) := by
  apply Additive.toMul.injective
  simp only [lieKernelMapLinear_toMul, ← lieKernelMap_comp, Adelic.sigma,
    Algebra.TensorProduct.map_comp_includeLeft]

set_option maxHeartbeats 800000 in
theorem point [LocallyOfFiniteType G.X.hom] (hp : StableLiePair X t)
    {g : Lie.AffinePoints G B} (hg : CarriesToAdelicLie X Y g) :
    ∃ y : AdelicGroupPoints k G, ∀ c, CarriesToAdelicLie X Y c ↔
      c * Adelic.diagonal G t * c⁻¹ = Adelic.extend G y := by
  have h := jointDescent _ _ hp.2.1
  have hpair (σ : K ≃ₐ[k] K) :
      ∃ h : Lie.AffinePoints G B,
        lieKernelMapLinear G (Adelic.sigma σ) (lieKernelMapLinear G l X) =
          adjoint G B h (lieKernelMapLinear G l X) ∧
        Lie.affineMap G (Adelic.sigma σ) (Adelic.diagonal G t) =
          h * Adelic.diagonal G t * h⁻¹ := by
    obtain ⟨c, hc, ht⟩ := hp.2.2 σ
    refine ⟨Adelic.diagonal G c, ?_, ?_⟩
    · rw [change_coeff, hc, adjoint_naturality]
      rfl
    · refine (Adelic.action_diagonal G σ t).trans ?_
      rw [ht, map_mul, map_mul, map_inv]
  unfold CarriesToAdelicLie at hg
  obtain ⟨y, hy⟩ := (h.2 j (Algebra.TensorProduct.includeRight_injective
    (algebraMap k K).injective) Adelic.sigma fixed_ring hpair g).mp ⟨Y, hg.symm⟩
  refine ⟨y, fun c => ?_⟩
  unfold CarriesToAdelicLie Adelic.extend
  rw [← hg, hy]
  exact h.1 c g

omit [IsAffine G.X.left] in
theorem overAdeles {g : Lie.AffinePoints G B}
    (hg : g * Adelic.diagonal G t * g⁻¹ = Adelic.extend G y) :
    fromAdeles k G (ConjClasses.mk y) = fromClosure k G (ConjClasses.mk t) := by
  let e : B →ₐ[k] GeometricAdeles k := (Algebra.TensorProduct.comm k K A).toAlgHom
  have h := congrArg (Lie.affineMap G e) hg
  unfold Adelic.diagonal Adelic.extend at h
  rw [map_mul, map_mul, map_inv, ← Lie.affineMap_comp, ← Lie.affineMap_comp] at h
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨Lie.affineMap G e g, h⟩)).symm

omit [IsAffine G.X.left] [NumberField k] in
private theorem section_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (s : SectionPoints k G) :
    Lie.affineMap G f (extendSection k G R s) = extendSection k G S s := by
  simp only [Lie.affineMap_apply, extendSection, MonoidHom.coe_mk, OneHom.coe_mk,
    CategoryTheory.CartesianMonoidalCategory.comp_toUnit_assoc]

private theorem rational [LocallyOfFiniteType G.X.hom] (hp : StableLiePair X t)
    (h : Lie.AffinePoints G K) :
    (∃ Z, lieKernelMapLinear G (Algebra.ofId k K) Z = adjoint G K h X) ↔
      ∃ s, extendSection k G K s = h * t * h⁻¹ := by
  have e := (jointDescent _ _ hp.1).2 (Algebra.ofId k K) (algebraMap k K).injective
    (fun σ : K ≃ₐ[k] K => σ.toAlgHom) InfiniteGalois.mem_range_algebraMap_iff_fixed hp.2.2 h
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := e.mp hx
    obtain ⟨s, hs⟩ := exists_extendSection_eq_affineMap k G K z
    exact ⟨s, hs.trans hz⟩
  · rintro ⟨s, hs⟩
    exact e.mpr ⟨extendSection k G k s, (section_map _ s).trans hs⟩

omit [NumberField k] in
private theorem ad_mul {R : Type u} [CommRing R] [Algebra k R]
    (a b : Lie.AffinePoints G R) (W : Additive (lieKernel G R)) :
    adjoint G R (a * b) W = adjoint G R a (adjoint G R b W) := by
  rw [map_mul, Module.End.mul_apply]

set_option maxHeartbeats 800000 in
private theorem carries_product {h : Lie.AffinePoints G K} {Z : Additive (lieKernel G k)}
    (hh : adjoint G K h X = lieKernelMapLinear G (Algebra.ofId k K) Z)
    (u : AdelicGroupPoints k G) :
    CarriesToAdelicLie X Y (Adelic.extend G u * Adelic.diagonal G h) ↔
      adjoint G A u (lieKernelMapLinear G (Algebra.ofId k A) Z) = Y := by
  unfold CarriesToAdelicLie Adelic.extend Adelic.diagonal
  rw [ad_mul, ← adjoint_naturality, hh,
    Lie.lieKernelMapLinear_base, ← Lie.lieKernelMapLinear_base G j,
    ← adjoint_naturality]
  exact (Lie.lieKernelMapLinear_injective_of_injective G j
    (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective)).eq_iff

private theorem conjugates_product {h : Lie.AffinePoints G K} {s : SectionPoints k G}
    (hh : h * t * h⁻¹ = extendSection k G K s) (u : AdelicGroupPoints k G) :
    let g := Adelic.extend G u * Adelic.diagonal G h
    g * Adelic.diagonal G t * g⁻¹ = Adelic.extend G y ↔
      u * extendSection k G A s * u⁻¹ = y := by
  have hdiag : Adelic.diagonal G (h * t * h⁻¹) = Adelic.extend G (extendSection k G A s) := by
    rw [hh]
    exact (section_map l s).trans (section_map j s).symm
  have hi : Function.Injective (Adelic.extend G) :=
    CocharacterDatum.affineMap_injective j
      (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective)
  dsimp only
  rw [← hi.eq_iff (a := u * extendSection k G A s * u⁻¹) (b := y),
    map_mul, map_mul, map_inv, ← hdiag]
  simp only [mul_inv_rev, map_mul, map_inv, mul_assoc]

set_option maxHeartbeats 800000 in
theorem image [LocallyOfFiniteType G.X.hom] (hp : StableLiePair X t)
    (e : ∀ c, CarriesToAdelicLie X Y c ↔ c * Adelic.diagonal G t * c⁻¹ = Adelic.extend G y)
    (hy : fromAdeles k G (ConjClasses.mk y) = fromClosure k G (ConjClasses.mk t)) :
    InLieLocalization X Y ↔
      ⟨ConjClasses.mk y, hy⟩ ∈ Set.range (localize k G (ConjClasses.mk t)) := by
  constructor
  · rintro ⟨Z, h, u, hh, hu⟩
    obtain ⟨s, hs⟩ := (rational hp h).mp ⟨Z, hh.symm⟩
    have hc : ConjClasses.mk (extendSection k G K s) = ConjClasses.mk t :=
      (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, hs.symm⟩)).symm
    have hu' := (conjugates_product (y := y) hs.symm u).mp
      ((e _).mp ((carries_product hh u).mpr hu))
    exact ⟨rationalClass k G _ s hc, Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨u, hu'⟩))⟩
  · rintro ⟨⟨c, hc⟩, he⟩
    obtain ⟨s, rfl⟩ := c.exists_rep
    change ConjClasses.mk (extendSection k G K s) = ConjClasses.mk t at hc
    have ha : ConjClasses.mk (extendSection k G A s) = ConjClasses.mk y :=
      congrArg Subtype.val he
    obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc.symm)
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ha)
    obtain ⟨Z, hZ⟩ := (rational hp h).mpr ⟨s, hh.symm⟩
    exact ⟨Z, h, u, hZ.symm, (carries_product hZ.symm u).mp
      ((e _).mpr ((conjugates_product hh u).mpr hu))⟩

end LieLocalization

theorem lieLocalization : LieLocalizationStatement.{u} := by
  rintro k _ _ G _ _ X t hp Y ⟨g, hg⟩
  obtain ⟨y, e⟩ := LieLocalization.point hp hg
  have hy := LieLocalization.overAdeles ((e g).mp hg)
  refine ⟨y, ⟨e, hy, LieLocalization.image hp e hy⟩, ?_⟩
  intro y' h'
  apply CocharacterDatum.affineMap_injective
    (Algebra.TensorProduct.includeRight : Adeles k →ₐ[k] GeomAdeles k)
    (Algebra.TensorProduct.includeRight_injective (algebraMap k (AlgebraicClosure k)).injective)
  exact ((h'.1 g).mp hg).symm.trans ((e g).mp hg)

end Langlands.Endoscopy.LieGlobal
