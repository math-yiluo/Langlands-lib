import Langlands.Stabilization.Geometric.UnipotentProducts

/-! # Recovering transfer coordinates by evaluating tensors -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F}

namespace CoefficientCase

/-- Extend one ordinary coordinate on a fixed part to the test dual. -/
def coordinate (A : CoefficientCase.{u,v,w,r} F) (p : A.ζ.Part A.V) (μ : A.D.Γ) :
    (A.T.space →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  ((Finsupp.lapply μ).comp ((Finsupp.lmapDomain ℂ ℂ (Sigma.mk p : A.D.gamma p → A.D.Γ)).comp
    (A.D.A p).repr.toLinearMap)).exists_extend.choose

theorem coordinate_apply (p : A.ζ.Part A.V) (μ : A.D.Γ) (d : A.D.U p) :
    A.coordinate p μ d.val =
      Finsupp.mapDomain (Sigma.mk p : A.D.gamma p → A.D.Γ) ((A.D.A p).repr d) μ :=
  DFunLike.congr_fun ((Finsupp.lapply μ).comp
    ((Finsupp.lmapDomain ℂ ℂ (Sigma.mk p : A.D.gamma p → A.D.Γ)).comp
      (A.D.A p).repr.toLinearMap)).exists_extend.choose_spec d

theorem coordinate_invariant (p : A.ζ.Part A.V) (μ : A.D.Γ) (i : A.D.gamma p) :
    A.coordinate p μ (A.D.invariant ⟨p,i⟩) = if (⟨p,i⟩ : A.D.Γ) = μ then 1 else 0 := by
  change A.coordinate p μ (A.D.A p i).val = _
  rw [coordinate_apply, Module.Basis.repr_self, Finsupp.mapDomain_single, Finsupp.single_apply]

theorem coordinate_endoscopic (δ : A.D.ΔE) (μ : A.D.Γ) :
    A.coordinate δ.1 μ (A.D.endoscopic δ) = A.D.transfer δ μ := by
  change A.coordinate δ.1 μ (A.D.B δ.1 δ.2).val = _
  rw [coordinate_apply, DistributionBasis.transfer, Finsupp.embDomain_eq_mapDomain]
  rfl

namespace Enlargement

variable [DecidableEq (Place F)] {S : Finset (Place F)} (Y : A.Enlargement S)

/-- The ordinary basis of each part containing an extended product is
made of products, with the prescribed original part. -/
def OrdinaryProducts : Prop :=
  ∀ (δ : A.D.ΔE) (l : Y.I.Stable) (j : Y.D.gamma (Y.I.productE δ l).1),
    ∃ (i : A.D.gamma δ.1) (k : A.Z.unramifiedClasses A.V S),
      Y.I.product ⟨δ.1, i⟩ k = ⟨(Y.I.productE δ l).1, j⟩

variable {Y}

/-- The extra-place orbital integrals allow recovery of each entry of
a finitely supported orbital sum. -/
def orbitalCoordinate (h : LinearIndependent ℂ Y.P.orbital)
    (k : A.Z.unramifiedClasses A.V S) : (Y.P.tests →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.lapply k).comp ((Finsupp.linearCombination ℂ Y.P.orbital).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)).choose

theorem orbitalCoordinate_sum (h : LinearIndependent ℂ Y.P.orbital)
    (k : A.Z.unramifiedClasses A.V S) (c : A.Z.unramifiedClasses A.V S →₀ ℂ) :
    orbitalCoordinate (Y := Y) h k (Finsupp.linearCombination ℂ Y.P.orbital c) = c k := by
  let e := (Finsupp.linearCombination ℂ Y.P.orbital).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  change e.choose (Finsupp.linearCombination ℂ Y.P.orbital c) k = _
  rw [← LinearMap.comp_apply e.choose, e.choose_spec, LinearMap.id_apply]

theorem orbitalCoordinate_orbital (h : LinearIndependent ℂ Y.P.orbital)
    (k t : A.Z.unramifiedClasses A.V S) :
    orbitalCoordinate (Y := Y) h k (Y.P.orbital t) = if t = k then 1 else 0 := by
  simpa only [Finsupp.linearCombination_single, one_smul, Finsupp.single_apply] using
    orbitalCoordinate_sum (Y := Y) h k (Finsupp.single t 1)

theorem orbitalCoordinate_stable (h : LinearIndependent ℂ Y.P.orbital)
    (k : A.Z.unramifiedClasses A.V S) (l : Y.I.Stable) :
    orbitalCoordinate (Y := Y) h k (Y.I.stableOrbital l) = Y.I.transferRow l k := by
  have he : Y.I.stableOrbital l = Finsupp.linearCombination ℂ Y.P.orbital (Y.I.transferRow l) := by
    ext g
    rw [Y.I.transfer_law, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      LinearMap.sum_apply]
    rfl
  rw [he, orbitalCoordinate_sum]

/-- Extract the component at `k` after restricting a distribution to tensor tests. -/
def slice (h : LinearIndependent ℂ Y.P.orbital) (k : A.Z.unramifiedClasses A.V S) :
    (Y.T.space →ₗ[ℂ] ℂ) →ₗ[ℂ] A.T.space →ₗ[ℂ] ℂ :=
  (LinearMap.llcomp ℂ A.T.space _ ℂ (orbitalCoordinate (Y := Y) h k)).comp
    ((LinearMap.lcomp ℂ _ Y.P.tensor).comp (LinearMap.llcomp ℂ Y.P.tests Y.T.space ℂ))

theorem slice_invariant (h : LinearIndependent ℂ Y.P.orbital)
    (k t : A.Z.unramifiedClasses A.V S) (μ : A.D.Γ) :
    slice (Y := Y) h k (Y.D.invariant (Y.I.product μ t)) =
      (if t = k then (1 : ℂ) else 0) • A.D.invariant μ := by
  ext f
  have he : (Y.D.invariant (Y.I.product μ t)).comp (Y.P.tensor f) =
      A.D.invariant μ f • Y.P.orbital t := by
    ext g
    have e := Y.P.pair_apply μ t f g
    rw [Y.I.pair_eq, Finsupp.sum_single_index (by simp), one_mul] at e
    exact e
  change orbitalCoordinate (Y := Y) h k ((Y.D.invariant _).comp (Y.P.tensor f)) = _
  rw [he, map_smul, orbitalCoordinate_orbital, smul_eq_mul, mul_comm]
  rfl

theorem slice_endoscopic (h : LinearIndependent ℂ Y.P.orbital)
    (k : A.Z.unramifiedClasses A.V S) (δ : A.D.ΔE) (l : Y.I.Stable) :
    slice (Y := Y) h k (Y.D.endoscopic (Y.I.productE δ l)) =
      Y.I.transferRow l k • A.D.endoscopic δ := by
  ext f
  have he : (Y.D.endoscopic (Y.I.productE δ l)).comp (Y.P.tensor f) =
      A.D.endoscopic δ f • Y.I.stableOrbital l := by
    ext g
    exact Y.I.productE_apply δ l f g
  change orbitalCoordinate (Y := Y) h k ((Y.D.endoscopic _).comp (Y.P.tensor f)) = _
  rw [he, map_smul, orbitalCoordinate_stable, smul_eq_mul, mul_comm]
  rfl

/-- On a part covered by ordinary products, extracting the two coordinates
separately gives the ordinary product coordinate. -/
theorem OrdinaryProducts.coordinate (hp : Y.OrdinaryProducts) (h : LinearIndependent ℂ Y.P.orbital)
    (δ : A.D.ΔE) (l : Y.I.Stable) (μ : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (d : Y.D.U (Y.I.productE δ l).1) :
    A.coordinate δ.1 μ (slice (Y := Y) h k d.val) =
      Y.productCoordinates (Y.I.productE δ l).1 d (μ,k) := by
  let q := (Y.I.productE δ l).1
  suffices ((A.coordinate δ.1 μ).comp (slice (Y := Y) h k)).comp (Y.D.U q).subtype =
      (Finsupp.lapply (μ,k)).comp (Y.productCoordinates q) from DFunLike.congr_fun this d
  apply (Y.D.A q).ext
  intro j
  obtain ⟨i, t, he⟩ := hp δ l j
  change A.coordinate δ.1 μ (slice (Y := Y) h k (Y.D.invariant ⟨q,j⟩)) =
    Y.productCoordinates q (Y.D.A q j) (μ,k)
  change Y.I.product ⟨δ.1, i⟩ t = ⟨q, j⟩ at he
  rw [← he, slice_invariant, map_smul, coordinate_invariant]
  simp only [productCoordinates, LinearMap.comp_apply, Finsupp.lcomapDomain_apply,
    Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply, LinearEquiv.coe_coe,
    Module.Basis.repr_self, Finsupp.mapDomain_single, Finsupp.single_apply, ← he]
  have iff : Y.I.product ⟨δ.1, i⟩ t = Y.I.product μ k ↔
      (⟨δ.1,i⟩ : A.D.Γ) = μ ∧ t = k := by
    constructor
    · intro hprod
      have hpair : ((⟨δ.1,i⟩ : A.D.Γ),t) = (μ,k) := Y.I.product_injective hprod
      exact Prod.mk.inj hpair
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [iff]
  by_cases ht : t = k <;> simp [ht]

theorem OrdinaryProducts.transfer (hp : Y.OrdinaryProducts) (h : LinearIndependent ℂ Y.P.orbital) :
    Y.ProductTransfer := by
  intro δ l μ k
  let d := Y.I.productE δ l
  have he := hp.coordinate h δ l μ k (Y.D.B d.1 d.2)
  change A.coordinate δ.1 μ (slice (Y := Y) h k (Y.D.endoscopic (Y.I.productE δ l))) = _ at he
  rw [slice_endoscopic, map_smul, coordinate_endoscopic, smul_eq_mul, mul_comm,
    productCoordinates_basis] at he
  exact he.symm

theorem OrdinaryProducts.stable_ne_zero (hp : Y.OrdinaryProducts)
    (h : LinearIndependent ℂ Y.P.orbital) (δ : A.D.ΔE) (l : Y.I.Stable) :
    ∃ g, Y.I.stableOrbital l g ≠ 0 := by
  by_contra! hz
  have he : Y.I.stableOrbital l = 0 := LinearMap.ext hz
  let d := Y.I.productE δ l
  apply (Y.D.B d.1).ne_zero d.2
  apply (Y.D.A d.1).repr.injective
  rw [map_zero]
  ext j
  have hv : (Y.D.A d.1).repr (Y.D.B d.1 d.2) j = Y.D.transfer d ⟨d.1,j⟩ :=
    (Finsupp.embDomain_apply_self _ _ _).symm
  obtain ⟨i, t, ht⟩ := hp δ l j
  have ht' : Y.I.transferRow l t = 0 := by
    rw [← orbitalCoordinate_stable (Y := Y) h, he, map_zero]
  change Y.I.product ⟨δ.1, i⟩ t = ⟨d.1, j⟩ at ht
  rw [hv, ← ht, hp.transfer h δ l, ht', mul_zero]
  rfl

end Enlargement
end CoefficientCase
end Langlands.Stabilization.Geometric
