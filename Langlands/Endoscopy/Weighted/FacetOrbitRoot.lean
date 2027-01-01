import Langlands.Endoscopy.Weighted.FacetOrbitRegular
import Langlands.Endoscopy.Weighted.FacetPairedCoboundary
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift
import Langlands.Endoscopy.Weighted.FacetOriginPinning
import Langlands.Endoscopy.Weighted.KostantBinaryAction
import Langlands.Endoscopy.Weighted.OriginAdjointPolynomial

/-! # Tame root elements from the adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Orbit

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalSplitCell Geometry.Building.SplitIntegralPinning
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pin" => C.p.toSplitPinning

attribute [local instance] affineBaseChange
local instance {E : Type*} [Field E] : IsAffineHom (Ga E).X.hom := VectorGroup.isAffineHom_groupScheme _ 1

open private PinnedOrbit.exists_smul_of_line from Langlands.Endoscopy.Weighted.FacetHyperspecialRoots

/-- Normalize an additive parametrization by the root vector of the chart. -/
theorem root_map (C : Chart R P) (a : R) :
    ∃ w : Ga K ⟶ extG C.G,
      VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion w (C.L.weight (D.datum.root a)) ∧
      Lie.targetMapLinear w K (gaEpsilon K) = C.raw a := by
  let p := C.p.toSplitPinning
  let i := C.L.index.symm a
  let W := p.linkedRootParametrization i
  have h : C.L.weight (D.datum.root a) = p.rootDatum.root i := by
    rw [← C.L.root, show C.L.index i = a from C.L.index.apply_symm_apply a]
  have hmem := C.mem a
  rw [h] at hmem ⊢
  have hne : Lie.targetMapLinear W.positive K (gaEpsilon K) ≠ 0 := by
    let : Mono W.positive.hom.hom := W.positive_represents.1
    rw [gaEpsilon_eq_standardEpsilon]
    exact (map_ne_zero_iff _ (Lie.targetMapLinear_injective W.positive K)).mpr
      (VectorGroup.standardEpsilon_ne_zero K)
  obtain ⟨c, hc⟩ := PinnedOrbit.exists_smul_of_line (PinnedOrbit.finrank_rootSpace (p := p) i)
    (LinkedRoots.tangent_mem W.positive_equivariant) hne hmem
  exact ⟨scaleHom c ≫ W.positive, isTorusEquivariant_scaleHom W.positive_equivariant c,
    (targetMap_scaleHom_comp_gaEpsilon _ _).trans hc.symm⟩

theorem displacement {a : R} {w : Ga K ⟶ extG C.G}
    (hw : VectorGroup.IsTorusEquivariant (pin).inclusion w (C.L.weight (D.datum.root a)))
    (he : Lie.targetMapLinear w K (gaEpsilon K) = C.raw a) (s : K) (X : ToralPoint D K) :
    adjoint C.G K (C.atChart (fieldRootPoint w s)⁻¹) (C.expand (X, 0)) =
      C.expand (X, 0) + (s * X (D.datum.root a)) • C.root a := by
  obtain ⟨ξ, hξ, h⟩ := C.toral X
  have hd := KostantRootMaps.root_displacement hw hξ s
  rw [he, C.L.coordinates_apply] at hd
  change C.expand (X, 0) = toLie C (toralVector (pin) ξ) at h
  rw [h]
  change adjoint C.G K (C.pinningToChart (AffineWeil.sectionsCoeffEquiv K _ _)) _ = _
  rw [← toLie_adjoint, hd, map_add, map_smul]
  rfl

/-- A tame torus point which acts nontrivially on one given root. -/
theorem separating_point (hC : C.Realizes t) (a : R) :
    ∃ b : Lie.AffinePoints (pin).torus.toGrp K,
      (∀ σ ∈ B.tameField.fixingSubgroup, σ • C.point b = C.point b) ∧
      (Lie.characterValue (C.L.weight (D.datum.root a)) b : K) ∈ B.tameField ∧
      (Lie.characterValue (C.L.weight (D.datum.root a)) b : K) ≠ 1 := by
  have hv : TamePoint (ringChar k) (toralCoroot ℚ a) := by
    intro χ
    rw [toralCoroot_apply, Rat.den_intCast]
    simpa using (LiftGrade.tame_zero (k := k))
  obtain ⟨b, hb⟩ := C.exists_powerShift hv
  refine ⟨b, fun _ hσ => hb.wild_fixed hC hσ, ?_⟩
  obtain ⟨h, he⟩ := hb (D.datum.root a)
  rw [he]
  refine ⟨B.power_mem _ _, fun e => ?_⟩
  have hd := B.addValuation_power _ h
  rw [e, AddValuation.map_one, toralCoroot_apply, D.datum.root_coroot_two] at hd
  norm_num at hd

private theorem conj_fixed {X : ToralPoint D K} {u : GeometricLie.Points K C.G}
    (hX : RegularLift P X) (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) {σ : Gal(K/F)} (hσ : σ ∈ B.tameField.fixingSubgroup)
    (hu : σ • adjoint C.G K u (C.expand (X, 0)) = adjoint C.G K u (C.expand (X, 0)))
    {b : Lie.AffinePoints (pin).torus.toGrp K} (hb : σ • C.point b = C.point b) :
    σ • (u * C.point b * u⁻¹) = u * C.point b * u⁻¹ := by
  rw [PositionDescent.smul_adjoint, hX.fixed hC σ hσ] at hu
  have h : adjoint C.G K (u⁻¹ * (σ • u)) (C.expand (X, 0)) = C.expand (X, 0) := by
    rw [map_mul, Module.End.mul_apply, hu, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  obtain ⟨c, hc⟩ := hX.torus hp hr h
  have eq : σ • u = u * C.point c := inv_mul_eq_iff_eq_mul.mp hc
  rw [smul_mul', smul_mul', smul_inv', hb, eq, mul_inv_rev, mul_assoc u (C.point c),
    ← C.point_mul, mul_comm c b, C.point_mul, ← mul_assoc u, mul_assoc, mul_inv_cancel_left]

/-- Tameness of a normalized root point follows from its displacement on a
regular toral vector and conjugation of a separating torus point. -/
theorem root_fixed {a : R} {X : ToralPoint D K} {w : Ga K ⟶ extG C.G}
    (hX : RegularLift P X) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.Realizes t)
    (hw : VectorGroup.IsTorusEquivariant (pin).inclusion w (C.L.weight (D.datum.root a)))
    (he : Lie.targetMapLinear w K (gaEpsilon K) = C.raw a)
    {s : K} (hs : s ∈ B.tameField) (σ : Gal(K/F)) (hσ : σ ∈ B.tameField.fixingSubgroup) :
    σ • C.atChart (fieldRootPoint w s)⁻¹ = C.atChart (fieldRootPoint w s)⁻¹ := by
  obtain ⟨b, hb, ht, hne⟩ := separating_point hC a
  let z := (Lie.characterValue (C.L.weight (D.datum.root a)) b : K)
  let r := s / (1 - z)
  have hr' : r ∈ B.tameField := B.tameField.div_mem hs (B.tameField.sub_mem B.tameField.one_mem ht)
  have hf := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
  have hu : σ • adjoint C.G K (C.atChart (fieldRootPoint w r)⁻¹) (C.expand (X, 0)) =
      adjoint C.G K (C.atChart (fieldRootPoint w r)⁻¹) (C.expand (X, 0)) := by
    rw [displacement hw he, LiftGrade.smul_add' C.G, hX.fixed hC σ hσ, LiftGrade.smul_scalar C.G,
      hf _ (B.tameField.mul_mem hr' (hX.tame _)), hC.tame σ (fun x => hf _ x.property)]
  have hc := conj_fixed hX hp hr hC hσ hu (hb σ hσ)
  have hh : C.atChart (fieldRootPoint w r)⁻¹ * C.point b * (C.atChart (fieldRootPoint w r)⁻¹)⁻¹ =
      C.atChart (fieldRootPoint w s)⁻¹ * C.point b := by
    have hval : -r - z * -r = -s := by
      dsimp [r]
      field_simp [sub_ne_zero.mpr (Ne.symm hne : (1 : K) ≠ z)]
      ring
    have h := Cameral.Wall.conj_torus (pin) hw b (-r)
    rw [hval] at h
    rw [KostantRootMaps.fieldRootPoint_inv, KostantRootMaps.fieldRootPoint_inv]
    have hc' := congrArg C.pinningToChart h
    rw [map_mul, map_mul, map_inv, map_mul] at hc'
    unfold Chart.atChart
    simp only [MulEquiv.trans_apply, KostantRootMaps.fieldRootPoint_coeff]
    exact hc'
  rw [hh, smul_mul', hb σ hσ] at hc
  exact mul_right_cancel hc

/-- Positive root elements are in the unipotent group for the chosen cocharacter. -/
theorem root_unipotent {a : R} {w : Ga K ⟶ extG C.G}
    (hw : VectorGroup.IsTorusEquivariant (pin).inclusion w (C.L.weight (D.datum.root a)))
    (ν : cocharacterLattice (pin).torus)
    (ha : 0 < latticePairing (pin).torus (C.L.weight (D.datum.root a)) ν) (s : K) :
    (fieldRootPoint w s)⁻¹ ∈ (Dynamic.unipotent
      (CommGroupScheme.groupHom ν ≫ (pin).inclusion)).carrier (Over.mk (𝟙 _)) := by
  rw [KostantRootMaps.fieldRootPoint_inv]
  apply RelativeRoot.subgroup_le_dynamicUnipotent (pin).inclusion ν ha _
  apply MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant _ _ _ hw _
  exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩

end Langlands.Endoscopy.Weighted.Facet.Orbit
