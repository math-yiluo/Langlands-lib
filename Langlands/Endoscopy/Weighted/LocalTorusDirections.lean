import Langlands.Endoscopy.Weighted.IntegralLeviFaces
import Langlands.Endoscopy.Weighted.LocalModelDirections
import Langlands.Endoscopy.Weighted.ScalarIntegralTorus
import Langlands.GroupScheme.Dynamic.CentralizerRootsProof
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # Integral directions of the common rational torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard InvariantCut
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)
local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange b

/-- Evaluate on the geometric character lattice of the common torus. -/
def direction (ν : cocharacterLattice C.P.torus) : Direction ρ where
  z := ((latticePairing ((CommGroupScheme.baseChange b).obj C.P.torus)).flip
    (cocharacterLattice.baseChange b C.P.torus ν)).comp
    C.L.weight.toLinearMap
  fixed g x := by
    obtain ⟨σ, rfl⟩ := π.surj g
    have h := latticePairing_galoisRepresentation F K C.P.torus σ (C.L.weight x)
      (cocharacterLattice.baseChange b C.P.torus ν)
    rw [cocharacterLattice.galoisRepresentation_baseChange] at h
    change latticePairing ((CommGroupScheme.baseChange b).obj C.P.torus)
      (C.L.weight ((ρ (π.proj σ)).weightEquiv x)) _ = _
    rw [← C.levi.action]
    exact h

theorem direction_apply (ν : cocharacterLattice C.P.torus) (x : D.X) :
    (C.direction ν).z x =
      latticePairing ((CommGroupScheme.baseChange b).obj C.P.torus) (C.L.weight x)
        (cocharacterLattice.baseChange b C.P.torus ν) := rfl

theorem direction_bijective : Function.Bijective C.direction := by
  constructor
  · intro ν ν' he
    have := C.P.isSplitTorus.isPerfPair_latticePairing
    apply cocharacterLattice.algebraBaseChange_injective F K C.P.torus
    apply (latticePairing ((CommGroupScheme.baseChange b).obj C.P.torus)).flip.toPerfPair.injective
    apply LinearMap.ext
    intro χ
    obtain ⟨x, rfl⟩ := C.L.weight.surjective χ
    exact congrArg (fun d : Direction ρ => d.z x) he
  · rintro ⟨z, hz⟩
    obtain ⟨ν, hν⟩ := LocalModel.exists_direction_of_weight (π := π) (ρ := ρ)
      C.P.isSplitTorus C.L.weight C.levi.action z hz
    refine ⟨ν, ?_⟩
    have he : (C.direction ν).z = z := LinearMap.ext hν
    cases he
    rfl

/-- Rational cocharacters correspond to all invariant integral functionals,
including on the central summand. -/
def directionEquiv : cocharacterLattice C.P.torus ≃ Direction ρ :=
  Equiv.ofBijective C.direction C.direction_bijective

/-- The geometric ambient torus expressed in Levi coordinates. -/
theorem geometric_maximal :
    IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj C.P.torus)
      ((B).map (C.P.inclusion ≫ C.i)) := by
  rw [C.commutes, Functor.map_comp]
  exact IsMaximalTorus.iso_comp (T' := (CommGroupScheme.baseChange b).obj C.P.torus)
    (T := (CommGroupScheme.baseChange b).obj C.Q.torus)
    ((B).mapIso (CommGroupScheme.groupIso C.torus)) C.Q.isMaximalTorus

theorem ambient_roots :
    roots (T := ((CommGroupScheme.baseChange b).obj C.P.torus)) ((B).map (C.P.inclusion ≫ C.i)) =
      Set.range (fun i => C.L.weight (D.datum.root i)) := by
  rw [C.commutes, Functor.map_comp]
  let f := (CommGroupScheme.baseChange b).map C.torus.hom
  change roots (CommGroupScheme.groupHom f ≫ C.Q.toSplitPinning.inclusion) = _
  ext ψ
  rw [mem_roots_comp_iff C.Q.isSplitTorus C.P.isSplitTorus,
    ← C.Q.toSplitPinning.isRootDatum.2.1]
  constructor
  · rintro ⟨-, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨(C.A.index a).val, (C.lattice _).symm.trans (by rw [C.A.root])⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := C.A.index.surjective ⟨i, Set.mem_univ _⟩
    refine ⟨(map_ne_zero_iff C.L.weight C.L.weight.injective).mpr (D.datum.ne_zero _),
      _, ⟨a, rfl⟩, ?_⟩
    rw [← C.A.root, ha]
    exact C.lattice _

theorem levi_root_iff (i : D.I) :
    C.L.weight (D.datum.root i) ∈ roots (T := (CommGroupScheme.baseChange b).obj C.P.torus)
      ((B).map C.P.inclusion) ↔ i ∈ S := by
  rw [← C.P.isRootDatum.2.1]
  constructor
  · rintro ⟨a, ha⟩
    have h := D.datum.root.injective (C.L.weight.injective ((C.L.root a).trans ha))
    exact h ▸ (C.L.index a).property
  · intro hi
    obtain ⟨a, ha⟩ := C.L.index.surjective ⟨i, hi⟩
    exact ⟨a, (C.L.root a).symm.trans (by rw [ha])⟩

/-- Cocharacter of the ambient group obtained from the common torus. -/
def torusMap (ν : cocharacterLattice C.P.torus) : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G :=
  CommGroupScheme.groupHom ν ≫ (C.P.inclusion ≫ C.i)

theorem zeros_of_centralizer (ν : cocharacterLattice C.P.torus)
    (h : (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy C.i) :
    (C.direction ν).zeros = S := by
  have hc := h.baseChange b
  rw [torusMap, ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hc
  have hi : IsClosedSubgroup C.i := by
    let A := C.parabolics.chart 0
    exact A.inclusion ▸ A.levi.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  have hr := dynamicCentralizerRoots K _ C.Q.isConnectedReductive _ C.P.isSplitTorus _
    C.geometric_maximal (cocharacterLattice.baseChange b C.P.torus ν) _ ((B).map C.i)
    (hi.baseChange b) hc C.P.isConnectedReductive ((B).map C.P.inclusion)
    ((B).map_comp C.P.inclusion C.i).symm
  ext i
  rw [← C.levi_root_iff, hr, C.ambient_roots]
  exact ⟨fun hz => ⟨⟨i, rfl⟩, hz⟩, fun hz => hz.2⟩

end Langlands.Endoscopy.Weighted.LocalLevi
