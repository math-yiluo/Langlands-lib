import Langlands.Endoscopy.Weighted.ArithmeticTorusHelpers
import Langlands.Geometry.Building.Kottwitz.TorusMapDescentProof
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # Changing an inertia trivialization in the arithmetic torus formula -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Representation

universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "Ω" => SeparableClosure F
local notation "U" => UnramifiedClosure F
local notation "P" => affinePoints T.toGrp (CommAlgCat.of F Ω)
local notation "τ" => torusAction F Ω T

private theorem descend [IsAffine T.X.left] (v : P)
    (hv : ∀ i : separableInertia F, i.val • v = v) :
    ∃ u : torusKPoints F F T, GaloisPoint.relativeExtend F U Ω T.toGrp u = v := by
  let c := GaloisPoint.coordinates F T.toGrp Ω v
  have hc : ∀ a, c a ∈ inertiaFixedField F := by
    intro a
    apply (mem_inertiaFixedField_iff F _).mpr
    intro i hi
    change i (GaloisPoint.coordinates F T.toGrp Ω v a) = _
    rw [← GaloisPoint.coordinates_conjugate]
    exact congrArg (fun x => GaloisPoint.coordinates F T.toGrp Ω x a) (hv ⟨i, hi⟩)
  let f := c.codRestrict (inertiaFixedField F).toSubalgebra hc
  refine ⟨(GaloisPoint.coordinates F T.toGrp U).symm f, ?_⟩
  apply (GaloisPoint.coordinates F T.toGrp Ω).injective
  ext a
  rw [GaloisPoint.coordinates_relativeExtend, Equiv.apply_symm_apply]
  rfl

private def toFull : inertiaCoinvariants F U Ω τ →ₗ[ℤ] Coinvariants τ :=
  Coinvariants.lift ((τ).comp (relativeInertia F U Ω).subtype) (Coinvariants.mk τ) (by
    intro g
    apply LinearMap.ext
    intro x
    exact Coinvariants.mk_self_apply τ g.val x)

private theorem conjugate_value (hT : IsTorus T.toGrp) (Fr : Gal(Ω/F))
    (u : torusKPoints F F T) :
    toFull F T (torusKottwitz F F T hT
      (GaloisPoint.conjugate F U T.toGrp (Fr.restrictNormal U) u)).toAdd =
    toFull F T (torusKottwitz F F T hT u).toAdd := by
  rw [(torusKottwitzDescent F T hT).1]
  change toFull F T (inertiaGammaRepresentation F U Ω τ (Fr.restrictNormal U)
    (torusKottwitz F F T hT u).toAdd) = _
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ((τ).comp (relativeInertia F U Ω).subtype)
    (torusKottwitz F F T hT u).toAdd
  rw [← hx, inertiaGammaRepresentation_restrict]
  exact Coinvariants.mk_self_apply τ Fr x

/-- Two trivializations of the same restriction differ by an unramified
point, so all resulting representatives agree in full coinvariants. -/
theorem change_trivialization (hT : IsTorus T.toGrp) (Fr : Gal(Ω/F))
    (z : Cocycle Gal(Ω/F) P) (b c : P)
    (hb : ∀ i : separableInertia F, z.val i.val = b * (i.val • b)⁻¹)
    (hc : ∀ i : separableInertia F, z.val i.val = c * (i.val • c)⁻¹)
    (t : torusKPoints F F T) (y : geometricCocharacters F Ω T)
    (ht : HasUnramifiedValue F T hT Fr z b t y) :
    (∃ a x, HasUnramifiedValue F T hT Fr z c a x) ∧
    ∀ a x, HasUnramifiedValue F T hT Fr z c a x → Coinvariants.mk τ x = Coinvariants.mk τ y := by
  let : IsAffine T.X.left := torusIsAffine F T hT
  have hfix : ∀ i : separableInertia F, i.val • (b⁻¹ * c) = b⁻¹ * c := by
    intro i
    rw [smul_mul', smul_inv']
    have he := (hb i).symm.trans (hc i)
    calc
      _ = b⁻¹ * (b * (i.val • b)⁻¹) * (i.val • c) := by group
      _ = _ := by rw [he]; group
  obtain ⟨u, hu⟩ := descend F T _ hfix
  let j := GaloisPoint.relativeExtend F U Ω T.toGrp
  let u' := GaloisPoint.conjugate F U T.toGrp (Fr.restrictNormal U) u
  let a₀ := u⁻¹ * t * u'
  have hj : j t = b⁻¹ * z.val Fr * (Fr • b) := ht.1
  have hj' : j u' = Fr • j u := GaloisPoint.relativeExtend_conjugate F U Ω T.toGrp Fr u
  have ha₀ : j a₀ = c⁻¹ * z.val Fr * (Fr • c) := by
    change j u = b⁻¹ * c at hu
    rw [show a₀ = u⁻¹ * t * u' from rfl, map_mul, map_mul, map_inv, hj', hj, hu,
      smul_mul', smul_inv']
    group
  let k := torusKottwitz F F T hT
  constructor
  · obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ((τ).comp (relativeInertia F U Ω).subtype)
      (k a₀).toAdd
    exact ⟨a₀, x, ha₀, hx.symm⟩
  intro a x ha
  have he : a = a₀ := GaloisPoint.relativeExtend_injective F U Ω T.toGrp (ha.1.trans ha₀.symm)
  have hconj : toFull F T (k u').toAdd = toFull F T (k u).toAdd := conjugate_value F T hT Fr u
  change toFull F T (inertiaProjection F U Ω τ x) = toFull F T (inertiaProjection F U Ω τ y)
  rw [← ha.2, ← ht.2, he]
  change toFull F T (k (u⁻¹ * t * u')).toAdd = toFull F T (k t).toAdd
  rw [map_mul k, map_mul k, map_inv k]
  change toFull F T (-(k u).toAdd + (k t).toAdd + (k u').toAdd) = _
  rw [map_add, map_add, map_neg, hconj]
  abel

end Langlands.Endoscopy.Weighted.ArithmeticComparison
