import Langlands.Endoscopy.Weighted.DiagramOrbitRefinement
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.RegularLieRepresentativesProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbitsProof

/-! # Refining the rational orbits in the shifted diagram class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality RationalLie MulAction
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramOrbitRefinementProof

/-- Invert an equivariant injection on its image and use a fixed point elsewhere. -/
private theorem equivariant_inverse {R A B : Type*} [Group R] [MulAction R A] [MulAction R B]
    (f : A → B) (hinj : Function.Injective f) (heq : ∀ (r : R) y, f (r • y) = r • f y)
    (a : A) (ha : ∀ r : R, r • a = a) :
    ∃ pr : B → A, (∀ (r : R) x, pr (r • x) = r • pr x) ∧ Function.LeftInverse pr f := by
  let pr := Function.extend f id (fun _ => a)
  have hleft : Function.LeftInverse pr f := hinj.extend_apply id _
  refine ⟨pr, ?_, hleft⟩
  intro r x
  by_cases hx : ∃ y, f y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [← heq, hleft, hleft]
  · have hrx : ¬∃ y, f y = r • x := by
      rintro ⟨y, hy⟩
      exact hx ⟨r⁻¹ • y, by rw [heq, hy, inv_smul_smul]⟩
    rw [show pr (r • x) = a from Function.extend_apply' id _ _ hrx,
      show pr x = a from Function.extend_apply' id _ _ hx, ha]

/-- The image subgroup and the group acting through it have the same orbits. -/
private theorem representatives_of_range {R S W J : Type*} [Group R] [Group S]
    [MulAction R W] [MulAction S W] (π : S →* R) (hπ : ∀ (s : S) (y : W), π s • y = s • y)
    {C : Set W} {X : J → W} (h : LieOrbitRepresentatives π.range C X) :
    LieOrbitRepresentatives S C X := by
  have horb (x y : W) : y ∈ orbit π.range x ↔ y ∈ orbit S x := by
    rw [mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, s, rfl⟩, hs⟩
      exact ⟨s, (hπ s x).symm.trans hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨⟨π s, s, rfl⟩, (hπ s x).trans hs⟩
  refine ⟨h.mem, ?_, fun i j hij => h.separates i j ((horb _ _).mpr hij)⟩
  intro y hy
  obtain ⟨i, hi⟩ := h.covers y hy
  exact ⟨i, (horb _ _).mp hi⟩

end DiagramOrbitRefinementProof

open DiagramOrbitRefinementProof

/-- The shifted rational class admits finite orbit representatives for the Levi,
refining to representatives for the adjoint action of its preimage in the cover. -/
theorem diagramOrbitRefinement : DiagramOrbitRefinementStatement := by
  intro F K _ _ _ _ _ _ _ _ m a h b g p n L I D u v w hreg Zbar hZbar Z hZ U V π hU
  obtain ⟨hregn, -, hshift⟩ := diagramLeviShift D u v w hreg Zbar hZbar hU
  obtain ⟨hcentral, hbij, hconj, φ, hφ, -⟩ := hshift Z hZ
  change Set.BijOn (D.shift Z) (I.classOf U) V at hbij
  have hV : ∀ r : rationalPoints n.group, ∀ x ∈ V, r • x ∈ V := by
    intro r x hx
    apply (hconj x hx _).mpr
    exact ⟨_, (GeometricLie.extend_smul K n.group r x).symm⟩
  obtain ⟨hfin, hcenter⟩ := leviCoverIndex D.f D.cover
  have htriv : ∀ r ∈ schemeCenterPoints n.group, ∀ x : n.lie, r • x = x := hcenter
  refine ⟨?_, hV, ⟨hfin, htriv⟩, ?_⟩
  · intro hqs
    obtain ⟨-, -, -, hinner⟩ := (diagramInnerClass I).2.2 u v w hreg
    obtain ⟨y, hy⟩ := (hinner hU).2.2.1 hqs
    exact ⟨D.shift Z y, hbij.mapsTo hy⟩
  let ψ := φ.comp (AffineWeil.sectionsCoeffEquiv F n.group).toMonoidHom
  let ρ : MulAction (rationalPoints n.group) p.lie := {
    smul r y := ψ r y
    one_smul y := by
      change ψ 1 y = y
      rw [map_one, Module.End.one_apply]
    mul_smul r s y := by
      change ψ (r * s) y = ψ r (ψ s y)
      rw [map_mul, Module.End.mul_apply] }
  have heq : ∀ (r : rationalPoints n.group) y, D.shift Z (r • y) = r • D.shift Z y :=
    fun r y => hφ (AffineWeil.sectionsCoeffEquiv F n.group r) y
  have hinj : Function.Injective (D.shift Z) :=
    fun _ _ he => (diagramLeviCover D.f D.cover).1.1 (add_right_cancel he)
  have hπ : ∀ (s : rationalPoints p.group) (y : p.lie), π s • y = s • y := by
    intro s y
    apply hinj
    rw [heq]
    change adjoint n.group F (AffineWeil.sectionsCoeffEquiv F n.group (π s))
      (Lie.targetMapLinear D.f F y + Z) = Lie.targetMapLinear D.f F (s • y) + Z
    rw [map_add, DiagramLeviShiftProof.adjoint_central hcentral, GeometricLie.target_smul]
    rfl
  obtain ⟨pr, hpr, hleft⟩ := equivariant_inverse (D.shift Z) hinj heq 0 (fun r => map_zero (ψ r))
  have hprinj : Set.InjOn pr V :=
    (Set.LeftInvOn.injOn hleft.rightInvOn_range).mono hbij.subset_range
  have hprV : pr '' V = I.classOf U := by
    rw [← hbij.image_eq, hleft.image_image]
  refine ⟨ρ, pr, hπ, heq, hpr, hleft, hprinj, hprV, ?_⟩
  intro x hx X
  obtain ⟨hI, hX⟩ := regularLieRepresentatives (K := K) n.group x
    (regularToralStabilizer n.pin _ hregn x hx).1
  have hclass : V = {y | LieConjugateOver K x y} := Set.ext (hconj x hx)
  rw [← hclass] at hX
  obtain ⟨hsc, htrans, hfinite⟩ := simplyConnectedOrbits π V pr X hV hpr hprinj hX
  rw [hprV] at hsc
  exact ⟨hI, hX, hfinite _ htriv hfin hI, htrans, representatives_of_range π hπ hsc⟩

end Langlands.Endoscopy.Weighted
