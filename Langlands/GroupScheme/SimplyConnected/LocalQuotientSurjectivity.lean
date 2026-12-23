import Langlands.GroupScheme.Rational.FiniteSeparableQuotientLifts
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingProof
import Langlands.GroupScheme.CocycleKernelTwist

/-! # Rational points of a quotient by a simply connected kernel over a local field -/

noncomputable section

universe u

namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LocalQuotientSurjectivity

variable {k : Type u} [Field k]

/-- Morphisms into the trivial field cover are unique. -/
theorem cover_self_ext {W : Over (Spec (CommRingCat.of k))}
    (a b : W ⟶ GaloisCocycle.cover k k) : a = b := by
  apply Over.OverMorphism.ext
  have : IsIso (GaloisCocycle.cover k k).hom := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
    infer_instance
  exact (cancel_mono (GaloisCocycle.cover k k).hom).mp (a.w.trans b.w.symm)

/-- Every rational point of the target of a smooth surjective homomorphism lifts to a point
over a finite Galois extension. -/
theorem exists_galois_lift {G Q : GroupScheme (Spec (CommRingCat.of k))} (q : G ⟶ Q)
    [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (y : Q.affinePoints (CommAlgCat.of k k)) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (_ : IsGalois k E) (g : G.affinePoints (CommAlgCat.of k E)),
      G.affinePointsTarget q (CommAlgCat.of k E) g = GaloisPoint.extend k E Q y := by
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.snd q.hom.hom.left y.left)
  let : Smooth T.hom := inferInstanceAs (Smooth (pullback.snd q.hom.hom.left y.left))
  let : Surjective T.hom := inferInstanceAs (Surjective (pullback.snd q.hom.hom.left y.left))
  let : Nonempty T.left := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
    obtain ⟨z, _⟩ := (inferInstance : Surjective T.hom).surj x
    exact ⟨z⟩
  obtain ⟨M, _, _, hfin, hsep, ⟨w⟩⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteSeparable_point_of_smooth (F := k) T
  let : FiniteDimensional k M := hfin
  let : Algebra.IsSeparable k M := hsep
  let s := ringTestMap k (Algebra.ofId k M)
  have hleft : w.left ≫ pullback.snd q.hom.hom.left y.left = s.left := Over.w w
  let g : ringTest k M ⟶ G.X := Over.homMk (w.left ≫ pullback.fst q.hom.hom.left y.left) (by
    rw [Category.assoc, ← Over.w q.hom.hom, pullback.condition_assoc,
      Over.w y, ← Category.assoc, hleft]
    exact Over.w s)
  obtain ⟨E, hfinE, hgal, ⟨j⟩⟩ := exists_finite_galois_algHom k M
  let : FiniteDimensional k E := hfinE
  let : IsGalois k E := hgal
  let t := ringTestMap k j
  refine ⟨E, inferInstance, inferInstance, hfinE, hgal, t ≫ g, ?_⟩
  have hg : g ≫ q.hom.hom = s ≫ y := by
    apply Over.OverMorphism.ext
    change (w.left ≫ pullback.fst q.hom.hom.left y.left) ≫ q.hom.hom.left = s.left ≫ y.left
    rw [Category.assoc, pullback.condition, ← Category.assoc, hleft]
  rw [affinePointsTarget_apply, Category.assoc, hg, ← Category.assoc]
  change (t ≫ s) ≫ y = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k E)).op ≫ y
  rw [cover_self_ext (t ≫ s)]

/-- A homomorphism commutes with the action of coefficient automorphisms on points. -/
theorem affinePointsTarget_conjugate {E : Type u} [Field E] [Algebra k E]
    {G Q : GroupScheme (Spec (CommRingCat.of k))} (q : G ⟶ Q) (σ : E ≃ₐ[k] E)
    (g : G.affinePoints (CommAlgCat.of k E)) :
    G.affinePointsTarget q (CommAlgCat.of k E) (GaloisPoint.conjugate k E G σ g) =
      GaloisPoint.conjugate k E Q σ (G.affinePointsTarget q (CommAlgCat.of k E) g) := by
  simp only [affinePointsTarget_apply, GaloisPoint.conjugate, affinePointMap_apply,
    Category.assoc]

/-- A homomorphism commutes with extension of coefficients from the base field. -/
theorem affinePointsTarget_extend {E : Type u} [Field E] [Algebra k E]
    {G Q : GroupScheme (Spec (CommRingCat.of k))} (q : G ⟶ Q)
    (x : G.affinePoints (CommAlgCat.of k k)) :
    G.affinePointsTarget q (CommAlgCat.of k E) (GaloisPoint.extend k E G x) =
      GaloisPoint.extend k E Q (G.affinePointsTarget q (CommAlgCat.of k k) x) := by
  simp only [affinePointsTarget_apply, GaloisPoint.extend, affinePointMap_apply,
    Category.assoc]

end LocalQuotientSurjectivity

open LocalQuotientSurjectivity in
/-- **Surjectivity on rational points over a nonarchimedean local field.** If `q : G → Q` is a
smooth surjective homomorphism of affine group schemes over a nonarchimedean local field `k`
whose kernel is simply connected, then `q` is surjective on `k`-points. -/
theorem affinePointsTarget_surjective_of_simplyConnected_kernel
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {G Q : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine Q.X.left]
    (q : G ⟶ Q) [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (hK : IsSimplyConnected (kernel q)) :
    Function.Surjective (G.affinePointsTarget q (CommAlgCat.of k k)) := by
  intro y
  obtain ⟨E, _, _, _, _, g, hg⟩ := exists_galois_lift q y
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k E))
  let incl := affinePointsTarget (kernel q) (kernelι q) (CommAlgCat.of k E)
  have hincl : Function.Injective incl := fun a b h => (cancel_mono (kernelι q).hom.hom).mp h
  have hinclq : ∀ a, G.affinePointsTarget q (CommAlgCat.of k E) (incl a) = 1 := fun a =>
    (kernelPointsEquiv q T a).property
  have hker : ∀ σ : E ≃ₐ[k] E, G.affinePointsTarget q (CommAlgCat.of k E)
      (g * (GaloisPoint.conjugate k E G σ g)⁻¹) = 1 := by
    intro σ
    rw [map_mul, map_inv, affinePointsTarget_conjugate, hg, GaloisPoint.conjugate_extend,
      mul_inv_cancel]
  have hlift : ∀ σ : E ≃ₐ[k] E, ∃ a, incl a = g * (GaloisPoint.conjugate k E G σ g)⁻¹ :=
    fun σ => ⟨(kernelPointsEquiv q T).symm ⟨_, hker σ⟩,
      congrArg Subtype.val ((kernelPointsEquiv q T).apply_symm_apply ⟨_, hker σ⟩)⟩
  choose c hc using hlift
  have hcoc : ∀ σ τ : E ≃ₐ[k] E,
      c (σ * τ) = c σ * GaloisPoint.conjugate k E (kernel q) σ (c τ) := by
    intro σ τ
    apply hincl
    rw [map_mul, affinePointsTarget_conjugate, hc, hc, hc, GaloisPoint.conjugate_mul, map_mul,
      map_inv]
    group
  let : IsAffineHom (kernel q).X.hom := hK.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff (GaloisCocycle.ofValues c hcoc)).mp
    (localSimplyConnectedCocycleVanishing k (kernel q) hK E (GaloisCocycle.ofValues c hcoc))
  have hfix : (incl f)⁻¹ * g ∈ GaloisPoint.fixedSubgroup k E G := by
    rw [GaloisPoint.mem_fixedSubgroup]
    intro σ
    have h1 := congrArg incl (hf σ)
    rw [GaloisCocycle.value_ofValues, hc, map_mul, map_inv, affinePointsTarget_conjugate] at h1
    rw [map_mul, map_inv]
    calc (GaloisPoint.conjugate k E G σ (incl f))⁻¹ * GaloisPoint.conjugate k E G σ g
        = (incl f)⁻¹ * (incl f * (GaloisPoint.conjugate k E G σ (incl f))⁻¹) *
            GaloisPoint.conjugate k E G σ g := by group
      _ = (incl f)⁻¹ * (g * (GaloisPoint.conjugate k E G σ g)⁻¹) *
            GaloisPoint.conjugate k E G σ g := by rw [h1]
      _ = (incl f)⁻¹ * g := by group
  obtain ⟨x, hx⟩ := (GaloisPoint.mem_range_extend_iff k E G _).mpr hfix
  refine ⟨x, GaloisPoint.extend_injective k E Q ?_⟩
  rw [← affinePointsTarget_extend, hx, map_mul, map_inv, hinclq, inv_one, one_mul, hg]

end Langlands.GroupScheme
