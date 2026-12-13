import Langlands.BaseChange.Unitary.SimilitudeFibreDescent
import Langlands.BaseChange.Unitary.SimilitudeUnitHilbert
import Langlands.BaseChange.Unitary.SimilitudePointDescent
import Langlands.GroupScheme.AffinePointFiniteCoordinates

/-! # Descent of conjugators with split torus centralizer -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

local notation "Ω" => AlgebraicClosure F
local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k Ω
local notation "lift" => geometricPointMap (k := k) (F := F)
local notation "act" => geometricCoefficientAction (k := k) (F := F)

theorem geometricCoefficientAction_mul (s t : Ω ≃ₐ[F] Ω) (x : G.affinePoints Q) :
    act G (s * t) x = act G s (act G t x) := by
  apply (GaloisPoint.coordinates k G Ω).injective
  ext a
  rw [geometricCoefficientAction_coordinates, geometricCoefficientAction_coordinates,
    geometricCoefficientAction_coordinates]
  rfl

variable [LocallyOfFiniteType G.X.hom] [CharZero F] (E : Type) [Field E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- The orbit map of any geometric point factors through a finite Galois group. -/
theorem geometricCoefficientAction_finite (x : G.affinePoints Q) :
    ∃ N : FiniteGaloisIntermediateField E Ω, ∀ s t : Ω ≃ₐ[E] Ω,
      s.restrictNormal N = t.restrictNormal N →
        act G (s.restrictScalars F) x = act G (t.restrictScalars F) x := by
  let : IsGalois E Ω := IsGalois.tower_top_of_isGalois F E Ω
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k (AffineCoordinateRing k G.X))
  let a (i : Fin n) := GaloisPoint.coordinates k G Ω x (f (MvPolynomial.X i))
  let N := FiniteGaloisIntermediateField.adjoin E (Set.range a)
  refine ⟨N, fun s t hst => ?_⟩
  apply (GaloisPoint.coordinates k G Ω).injective
  suffices ∀ u v : AffineCoordinateRing k G.X →ₐ[k] Ω,
      (∀ i, u (f (MvPolynomial.X i)) = v (f (MvPolynomial.X i))) → u = v by
    apply this
    intro i
    rw [geometricCoefficientAction_coordinates, geometricCoefficientAction_coordinates]
    let b : N := ⟨a i, FiniteGaloisIntermediateField.subset_adjoin E (Set.range a) ⟨i, rfl⟩⟩
    exact (s.restrictNormal_commutes N b).symm.trans
      ((congrArg (fun r : N ≃ₐ[E] N => algebraMap N Ω (r b)) hst).trans
        (t.restrictNormal_commutes N b))
  intro u v huv
  have h : u.comp f = v.comp f := MvPolynomial.algHom_ext huv
  ext z
  obtain ⟨y, rfl⟩ := hf z
  exact DFunLike.congr_fun h y

variable {G E} {I : Type}

/-- Coordinatewise action on a split torus. -/
def splitUnitAction {L K : Type} [Field L] [Field K] [Algebra K L]
    (s : L ≃ₐ[K] L) (a : I → Lˣ) : I → Lˣ := fun i => Units.map s.toMonoidHom (a i)

set_option maxHeartbeats 800000 in
/-- Hilbert 90 adjusts a geometric conjugator to one defined over the splitting field. -/
theorem exists_conjugator_over_splittingField {θ : G.affinePoints Q →* G.affinePoints Q}
    (hrθ : ∀ s y, act G s (θ y) = θ (act G s y))
    {b x : G.affinePoints P} (i : (I → Ωˣ) →* G.affinePoints Q) (hi : Function.Injective i)
    (hiC : ∀ y, y ∈ Set.range i ↔ y ∈ twistedCentralizer θ (lift G b))
    (hiR : ∀ (s : Ω ≃ₐ[E] Ω) a, i (splitUnitAction s a) = act G (s.restrictScalars F) (i a))
    (c : G.affinePoints Q) (hc : twistedConj θ c (lift G b) = lift G x) :
    ∃ d : G.affinePoints Q, twistedConj θ d (lift G b) = lift G x ∧
      ∀ s : Ω ≃ₐ[E] Ω, act G (s.restrictScalars F) d = d := by
  let : IsGalois E Ω := IsGalois.tower_top_of_isGalois F E Ω
  let r (s : Ω ≃ₐ[E] Ω) := act G (s.restrictScalars F)
  have hz (s : Ω ≃ₐ[E] Ω) : r s c / c ∈ Set.range i := by
    apply (hiC _).mpr
    apply div_mem_twistedCentralizer_of_eq
    have h := congrArg (r s) hc
    simp only [twistedConj, r, map_mul, map_inv, hrθ] at h
    rw [geometricCoefficientAction_lift, geometricCoefficientAction_lift] at h
    rw [hc]
    exact h
  choose z hz using hz
  obtain ⟨N, hN⟩ := geometricCoefficientAction_finite G E c
  have hmul (s t : Ω ≃ₐ[E] Ω) : z (s * t) = splitUnitAction s (z t) * z s := by
    apply hi
    rw [hz, map_mul, hiR, hz, hz, map_div]
    change r (s * t) c / c = r s (r t c) / r s c * (r s c / c)
    rw [div_mul_div_cancel]
    exact congrArg (· / c) (geometricCoefficientAction_mul G (s.restrictScalars F)
      (t.restrictScalars F) c)
  have hres (s t : Ω ≃ₐ[E] Ω) (h : s.restrictNormal N = t.restrictNormal N) : z s = z t := by
    apply hi
    rw [hz, hz]
    exact congrArg (· / c) (hN s t h)
  choose a ha using fun j : I => exists_unit_coboundary_of_restriction (N := N)
    (fun s => z s j) (fun s t => congrArg (fun w : I → Ωˣ => (w j : Ω)) (hmul s t))
    (fun s t h => congrFun (hres s t h) j)
  refine ⟨(i a)⁻¹ * c, ?_, fun s => ?_⟩
  · have hm := (twistedCentralizer θ (lift G b)).inv_mem ((hiC _).mp ⟨a, rfl⟩)
    rw [← twistedConj_mul, show twistedConj θ (i a)⁻¹ (lift G b) = lift G b from hm, hc]
  · have he : splitUnitAction s a = z s * a := funext fun j => Units.ext (ha j s)
    rw [map_mul, map_inv, ← hiR, he, map_mul, hz, mul_inv_rev]
    change ((i a)⁻¹ * (r s c / c)⁻¹) * r s c = _
    rw [inv_div, mul_assoc, div_mul_cancel]

variable [Normal F E] [FiniteDimensional F E] [Finite I]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1000000 in
/-- A single geometric twisted orbit with a torus centralizer has finitely many
rational orbits over a characteristic-zero nonarchimedean local field. -/
theorem nonempty_similitudeFibreRepresentatives_of_split
    {θ : G.affinePoints P →* G.affinePoints P} {τ : G.affinePoints Q →* G.affinePoints Q}
    (hjθ : ∀ x, lift G (θ x) = τ (lift G x)) (hrτ : ∀ s y, act G s (τ y) = τ (act G s y))
    (b : G.affinePoints P) (i : (I → Ωˣ) →* G.affinePoints Q) (hi : Function.Injective i)
    (hiC : ∀ y, y ∈ Set.range i ↔ y ∈ twistedCentralizer τ (lift G b))
    (hiR : ∀ (s : Ω ≃ₐ[E] Ω) a, i (splitUnitAction s a) = act G (s.restrictScalars F) (i a))
    {p : G.affinePoints P → Prop}
    (hc : ∀ x : Subtype p, ∃ c, twistedConj τ c (lift G b) = lift G x.val) :
    Nonempty (SimilitudeFibreRepresentatives θ p) := by
  classical
  let : IsGalois E Ω := IsGalois.tower_top_of_isGalois F E Ω
  let π : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  let m : (I → Eˣ) →* (I → Ωˣ) :=
    { toFun := fun a j => Units.map (algebraMap E Ω) (a j)
      map_one' := funext fun _ => map_one _
      map_mul' := fun a b => funext fun j => map_mul _ (a j) (b j) }
  refine nonempty_similitudeFibreRepresentatives_of_descent (lift G)
    (geometricPointMap_injective G) hjθ π
    (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := Ω))
    (act G) (geometricCoefficientAction_mul G) hrτ (mem_range_geometricPointMap_iff G)
    b (i.comp m) (hi.comp ?_) ?_ ?_ ?_
  · intro a b hab
    exact funext fun j => Units.ext ((algebraMap E Ω).injective
      (congrArg (fun w : I → Ωˣ => (w j : Ω)) hab))
  · intro y
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(hiC _).mp ⟨m a, rfl⟩, fun s hs => ?_⟩
      obtain ⟨t, rfl⟩ := exists_restrictScalars_of_restrictNormal_eq_one (N := E) hs
      rw [MonoidHom.comp_apply, ← hiR]
      exact congrArg i (funext fun j => Units.ext (t.commutes (a j)))
    · rintro ⟨hy, hfix⟩
      obtain ⟨a, rfl⟩ := (hiC y).mpr hy
      have ha (j : I) (s : Ω ≃ₐ[E] Ω) : s (a j : Ω) = a j := by
        have h := hfix (s.restrictScalars F) (restrictNormal_restrictScalars_eq_one s)
        rw [← hiR] at h
        exact congrArg Units.val (congrFun (hi h) j)
      choose d hd using fun j => exists_unit_of_galois_fixed (a j) (ha j)
      exact ⟨d, congrArg i (show m d = a from funext fun j => Units.ext (hd j))⟩
  · exact PowerClassFinite.pi fun _ => PowerClassFinite.finiteAlgebra Fintype.card_ne_zero F E
  · intro x
    obtain ⟨c, h⟩ := hc x
    obtain ⟨d, hd, hd'⟩ := exists_conjugator_over_splittingField hrτ i hi hiC hiR c h
    refine ⟨d, hd, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := exists_restrictScalars_of_restrictNormal_eq_one (N := E) hs
    exact hd' t

end Langlands.BaseChange.Unitary
