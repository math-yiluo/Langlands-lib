import Langlands.Endoscopy.LocalDuality.EllipticProjection
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Lifting torsion classes through an elliptic maximal torus -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation
open scoped _root_.CategoryTheory.MonObj

universe u

/-- If the action descends from a finite group and the only fixed vector is
zero, each invariant homomorphism has torsion image. -/
private theorem torsion_of_finite_descent {D Γ M N P : Type*} [Group D] [Fintype D]
    [Group Γ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : Representation ℤ D M) (τ : Representation ℤ Γ N)
    (r : Γ → D) (hr : Function.Surjective r) (e : M →+ N) (he : Function.Surjective e)
    (heq : ∀ σ x, e (ρ (r σ) x) = τ σ (e x))
    (hfix : ∀ y, (∀ σ, τ σ y = y) → y = 0)
    (f : N →ₗ[ℤ] P) (hf : ∀ σ y, f (τ σ y) = f y) (y : N) :
    f y ∈ Submodule.torsion ℤ P := by
  obtain ⟨x, rfl⟩ := he y
  have hz : e (ρ.norm x) = 0 := by
    apply hfix
    intro σ
    rw [← heq, ρ.self_norm_apply]
  have h (g : D) : f (e (ρ g x)) = f (e x) := by
    obtain ⟨σ, rfl⟩ := hr g
    rw [heq, hf]
  refine ⟨⟨(Fintype.card D : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card D : ℤ) • f (e x) = 0
  simpa only [Representation.norm, LinearMap.sum_apply, map_sum, h, Finset.sum_const,
    Finset.card_univ, map_zero, natCast_zsmul] using congrArg f hz

/-- Right exactness on representatives. If the kernel of an equivariant
surjection has torsion image in coinvariants, every lift of torsion is torsion. -/
private theorem torsion_of_projection {Γ M N : Type*} [Group Γ] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ Γ M) (τ : Representation ℤ Γ N)
    (p : M →ₗ[ℤ] N) (hp : Function.Surjective p) (heq : ∀ σ x, p (ρ σ x) = τ σ (p x))
    (hker : ∀ z, p z = 0 → Coinvariants.mk ρ z ∈ Submodule.torsion ℤ _)
    (x : M) (hx : Coinvariants.mk τ (p x) ∈ Submodule.torsion ℤ _) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ := by
  have hle : Coinvariants.ker τ ≤ (Coinvariants.ker ρ).map p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨σ, y⟩, rfl⟩
    obtain ⟨z, rfl⟩ := hp y
    exact ⟨ρ σ z - z, Coinvariants.sub_mem_ker σ z, (map_sub p _ _).trans
      (congrArg (· - p z) (heq σ z))⟩
  obtain ⟨n, hn⟩ := hx
  have hn' : Coinvariants.mk τ (p ((n.val : ℤ) • x)) = 0 := by
    rw [map_smul, map_smul]
    exact hn
  obtain ⟨w, hw, hw'⟩ := hle ((Coinvariants.mk_eq_zero τ).mp hn')
  have ht := hker ((n.val : ℤ) • x - w) (by rw [map_sub, hw', sub_self])
  rw [map_sub, (Coinvariants.mk_eq_zero ρ).mpr hw, sub_zero, map_smul] at ht
  obtain ⟨m, hm⟩ := ht
  refine ⟨m * n, ?_⟩
  change (m.val * n.val) • Coinvariants.mk ρ x = 0
  rw [mul_smul]
  exact hm

section Projection

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

/-- Ellipticity kills the norm from a finite Galois splitting field of the
preimage torus, so the coroot image becomes torsion in coinvariants. -/
private theorem coroot_torsion (hell : IsEllipticChoice F K a) (ν : a.scLattice K) :
    Coinvariants.mk (torusAction F K a.torus) (a.corootMap K ν) ∈ Submodule.torsion ℤ _ := by
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F a.scTorus.toGrp a.scPreimage_isTorus
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let i : E →ₐ[F] K := IsSepClosed.lift
  let : Algebra E K := i.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  refine torsion_of_finite_descent (torusAction F E a.scTorus) (torusAction F K a.scTorus)
    (AlgEquiv.restrictNormalHom E) (AlgEquiv.restrictNormalHom_surjective K)
    (cocharacterLattice.towerExtension F E K a.scTorus)
    (cocharacterLattice.towerExtension_bijective F E K a.scTorus hs).2 ?_ hell
    ((Coinvariants.mk (torusAction F K a.torus)).comp (a.corootMap K)) ?_ ν
  · exact fun σ => cocharacterLattice.towerExtension_galois F E K a.scTorus hs
      (σ.restrictNormal E) σ (fun x => (σ.restrictNormal_commutes E x).symm)
  · intro σ x
    change Coinvariants.mk (torusAction F K a.torus) (a.corootMap K
      (cocharacterLattice.galoisRepresentation F K a.scTorus σ x)) = _
    rw [← a.corootMap_galois K σ x]
    exact Coinvariants.mk_self_apply (torusAction F K a.torus) σ _

/-- Lift through the cocharacter lattice of the given torus, transporting the
quotient to the presentation used by `ReductiveClasses`. -/
private theorem exists_torus_lift (hfund : TorusFundamentalStatement.{u})
    (hG : IsConnectedReductive G) (hell : IsEllipticChoice F K a)
    (b : ReductiveClasses F K G hG) :
    ∃ c : TorusClasses F K a.torus,
      reductiveClassesMap F K a.isMaximal.1.isConnectedReductive_of_fieldSplitting hG a.inclusion
        (torusToReductive F K a.torus a.isMaximal.1 c) = b := by
  let d := chosenChoice F G hG
  let p := (a.comparison K d).comp (a.projection K)
  have hc := ((algebraicFundamentalGroupComparison F K G hG).1 a d).2.2
  have hp : Function.Surjective p := hc.1.2.comp (a.corootImage K).mkQ_surjective
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (fundamentalGroupGalois F G K hG) b.toAdd.val
  obtain ⟨x, rfl⟩ := hp y
  have ht : Coinvariants.mk (torusAction F K a.torus) x ∈ Submodule.torsion ℤ _ := by
    refine torsion_of_projection (torusAction F K a.torus) (fundamentalGroupGalois F G K hG)
      p hp (fun σ z => hc.2.1 σ (a.projection K z)) ?_ x ?_
    · intro z hz
      have hzero : a.projection K z = 0 := hc.1.1 (hz.trans (map_zero (a.comparison K d)).symm)
      obtain ⟨ν, rfl⟩ := (Submodule.Quotient.mk_eq_zero (a.corootImage K)).mp hzero
      exact coroot_torsion F K a hell ν
    · rw [hy]
      exact b.toAdd.property
  refine ⟨Multiplicative.ofAdd ⟨Coinvariants.mk (torusAction F K a.torus) x, ht⟩, ?_⟩
  have hmap := (hfund F K a.torus a.isMaximal.1).2.2 G hG a (𝟙 a.torus) x
  rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
    Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at hmap
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact (congrArg (Coinvariants.mk (fundamentalGroupGalois F G K hG)) hmap).trans hy

end Projection

/-- Surjectivity on torsion coinvariants for an elliptic maximal torus, and
local realization by a class from such a torus in a quasi-split group. -/
theorem ellipticProjection : EllipticProjectionStatement.{u} := by
  intro hfund
  constructor
  · intro F K _ _ _ _ G hG a hell b
    obtain ⟨c, hc⟩ := exists_torus_lift F K a hfund hG hell b
    exact ⟨torusToReductive F K a.torus a.isMaximal.1 c, hc⟩
  · intro hex hdual hinv F K _ _ _ _ _ _ _ G hG b
    obtain ⟨a, hell⟩ := hex F K G hG
    obtain ⟨c, hc⟩ := exists_torus_lift F K a hfund hG.isConnectedReductive hell b
    obtain ⟨d, hd, _⟩ := (hdual F K a.torus a.isMaximal.1).1.2.2.1
    obtain ⟨x, rfl⟩ := d.surjective c
    have hx := (hinv F K).2 a.torus a.isMaximal.1 d hd x
    refine ⟨schemeH1Map F K a.inclusion x, ?_⟩
    rw [← hc]
    exact ((hinv F K).1 a.torus.toGrp a.isMaximal.1.isConnectedReductive_of_fieldSplitting).2.2
      G hG.isConnectedReductive a.inclusion x _ hx

end Langlands.Endoscopy.LocalDuality
