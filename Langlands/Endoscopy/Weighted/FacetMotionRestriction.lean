import Langlands.Endoscopy.Weighted.FacetMotionTransfer
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof

/-! # Separating the subgroup embedding from the cocharacter conditions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k} {S₀ : SplitChart R₀ k}
    {h : R ⊆ R₀} {W : Words I} {N : ℕ} {j : C.G ⟶ C₀.G} {f : S.G ⟶ S₀.G}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F

namespace SplitChart

/-- A cocharacter evaluated in the torus of the split chart. -/
def directionPoint (S : SplitChart R k) (l : D.X →ₗ[ℤ] ℤ) (s : kbarˣ) :
    Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar :=
  let v : cocharacterLattice S.p.toSplitPinning.torus :=
    (S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
      (l.comp S.L.weight.symm.toLinearMap)).choose
  (Gm.algebraPointsEquiv (R := CommRingCat.of kbar) kbar).symm s ≫
    (CommGroupScheme.groupHom v).hom.hom

omit [Finite k] in
theorem characterValue_directionPoint (S : SplitChart R k) (l : D.X →ₗ[ℤ] ℤ)
    (s : kbarˣ) (χ : D.X) : Lie.characterValue (S.L.weight χ) (S.directionPoint l s) = s ^ l χ := by
  let v : cocharacterLattice S.p.toSplitPinning.torus :=
    (S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
      (l.comp S.L.weight.symm.toLinearMap)).choose
  have hp : latticePairing _ (S.L.weight χ) v = l χ := by
    have he := (S.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
      (l.comp S.L.weight.symm.toLinearMap)).choose_spec
    exact (LinearMap.congr_fun he (S.L.weight χ)).trans (congrArg l (S.L.weight.symm_apply_apply χ))
  unfold directionPoint
  dsimp only
  rw [CoordinateWeights.characterValue_cocharacter, hp]
  exact congrArg (· ^ l χ)
    ((Gm.algebraPointsEquiv (R := CommRingCat.of kbar) kbar).apply_symm_apply s)

/-- The conjugation condition on cocharacters over the algebraic closure
of the residue field. -/
def TransportsPair (S : SplitChart R k) (z : GeometricLie.Points kbar S.G)
    (l l' : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∀ s : kbarˣ, z * S.point (S.directionPoint l s) * z⁻¹ = S.point (S.directionPoint l' s)

omit [Finite k] in
theorem NormalizedBy.restrict (hs : S₀.NormalizedBy W) (hf : S₀.Restricts S h f) :
    S.NormalizedBy W := by
  obtain ⟨T, e, j, hw, hj⟩ := hs
  refine ⟨T, h.trans e, f ≫ j, hw, hf.closed.comp hj.closed, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb, eb⟩ := hj.torus a
    obtain ⟨c, hc, ec⟩ := hf.torus b
    refine ⟨c, ?_, fun χ => (ec χ).trans (eb χ)⟩
    change S.point c ≫ f.hom.hom ≫ j.hom.hom = T.point a
    rw [← Category.assoc, hc, hb]
  · intro X z
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hf.expand, hj.expand, insertRoots_trans]

/-- Choose a common split subchart using the closed subsystem of the generic
inclusion, with no need for words indexed by the enclosing root set. -/
theorem exists_restriction (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C₀.Restricts C h j) (hs : S₀.NormalizedBy W) (hsr : S₀.Rational) :
    ∃ (S : SplitChart R k) (f : S.G ⟶ S₀.G), S₀.Restricts S h f ∧ S.NormalizedBy W ∧ S.Rational := by
  have hc := hj.closedSubsystem hp hr
  obtain ⟨Q, hQ, hfg, n, hn⟩ := S₀.exists_diagonalizable (S₀.L.subsystemRootLattice R)
  have hN : IsMultiplicativeType (Diagonalizable.groupScheme (CommRingCat.of k) Q).toGrp :=
    ⟨k, inferInstance, inferInstance, Q, hQ, hfg, ⟨Diagonalizable.baseChangeIso _ Q⟩⟩
  have he : S₀.geometricCharacterKernel n = S₀.L.subsystemRootLattice R := by
    apply AddSubgroup.ext
    intro χ
    exact (S₀.mem_geometricCharacterKernel n χ).trans (hn χ)
  obtain ⟨H, hH, f, hS⟩ := S₀.exists_subsystem_of_characterKernel hc n hN he
  exact ⟨hS.chart, f, hS.restricts, hs.restrict hS.restricts, hS.rational hsr⟩

end SplitChart

namespace Chart.OriginModel

variable (M : C.OriginModel S) {x : GeometricLie.Points (SeparableClosure F) C.G} {z : GeometricLie.Points (AlgebraicClosure k) S.G}

/-- Reduction at the origin, with integrality included. -/
def ReducesPoint (x : GeometricLie.Points K C.G) (z : GeometricLie.Points kbar S.G) : Prop :=
  ∃ s : M.model.integralSections,
    (sectionsEquiv C.G).symm (M.model.integralPointMap s) = x ∧ M.reduce s = z

theorem reducesPoint_unique {y : GeometricLie.Points kbar S.G} (hx : M.ReducesPoint x z)
    (hy : M.ReducesPoint x y) : z = y := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', rfl⟩ := hy
  exact congrArg M.reduce (M.model.integralPointMap_injective
    ((sectionsEquiv C.G).symm.injective (hs.trans hs'.symm)))

theorem reducesPoint_conj {x' : GeometricLie.Points K C.G} {z' : GeometricLie.Points kbar S.G}
    (hx : M.ReducesPoint x z) (hy : M.ReducesPoint x' z') :
    M.ReducesPoint (x * x' * x⁻¹) (z * z' * z⁻¹) := by
  obtain ⟨s, rfl, rfl⟩ := hx
  obtain ⟨s', rfl, rfl⟩ := hy
  exact ⟨s * s' * s⁻¹, by simp only [map_mul, map_inv], by simp only [map_mul, map_inv]⟩

/-- A unit parameter and its residue give compatible cocharacter values. -/
theorem reducesPoint_direction (l : D.X →ₗ[ℤ] ℤ) (u : Oˣ) :
    M.ReducesPoint (C.point (C.directionPoint l (Units.map (sepClosureIntegers F).subtype.toMonoidHom u)))
      (S.point (S.directionPoint l (Units.map B.integerResidue.toMonoidHom u))) := by
  let a := C.directionPoint l (Units.map (sepClosureIntegers F).subtype.toMonoidHom u)
  let b := S.directionPoint l (Units.map B.integerResidue.toMonoidHom u)
  have hc (χ : D.X) : B.ReducesTo (Lie.characterValue (C.L.weight χ) a : K)
      (Lie.characterValue (S.L.weight χ) b : kbar) := by
    unfold a b
    rw [C.characterValue_directionPoint, S.characterValue_directionPoint, ← map_zpow, ← map_zpow]
    exact ⟨(u ^ l χ).val.property, rfl⟩
  obtain ⟨s, b', hs, hb, hr⟩ := M.torus a fun χ => (hc χ).choose
  have he : b' = b := S.torus_ext fun χ => Units.ext ((hb χ).choose_spec.symm.trans (hc χ).choose_spec)
  exact ⟨s, (MulEquiv.symm_apply_eq _).mpr hs, hr.trans (congrArg S.point he)⟩

theorem transportsPair_reduce (hx : M.ReducesPoint x z) {l l' : D.X →ₗ[ℤ] ℤ}
    (hl : C.TransportsPair x l l') : S.TransportsPair z l l' := by
  intro s
  have hs : Function.Surjective B.integerResidue :=
    B.extensionIntegersResidue.surjective.comp IsLocalRing.residue_surjective
  obtain ⟨a, ha⟩ := hs (s : kbar)
  have hu : IsUnit a := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit a).mp
    intro h
    apply s.ne_zero
    rw [← ha]
    change B.extensionIntegersResidue (IsLocalRing.residue O a) = 0
    rw [h, map_zero]
  have he : Units.map B.integerResidue.toMonoidHom hu.unit = s := Units.ext ha
  have hy := M.reducesPoint_conj hx (M.reducesPoint_direction l hu.unit)
  rw [hl _, he] at hy
  have hy' := M.reducesPoint_direction l' hu.unit
  rw [he] at hy'
  exact M.reducesPoint_unique hy hy'

end Chart.OriginModel

/-- Compatibility of integrality and reduction with inclusion of a full-rank
root subsystem. The generic and special charts carry the same labels. -/
def OriginRestrictionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {h : R ⊆ R₀} {C : Chart R P} {C₀ : Chart R₀ P} {j : C.G ⟶ C₀.G}
    {S : SplitChart R k} {S₀ : SplitChart R₀ k} {f : S.G ⟶ S₀.G},
    C₀.NormalizedBy W → C₀.Restricts C h j → S₀.NormalizedBy W → S₀.Rational → S₀.Restricts S h f →
  ∀ (M : C.OriginModel S) (M₀ : C₀.OriginModel S₀)
    (x : GeometricLie.Points (SeparableClosure F) C.G)
    (z : GeometricLie.Points (AlgebraicClosure k) S₀.G),
    M₀.ReducesPoint (x ≫ j.hom.hom) z ↔ ∃ y, M.ReducesPoint x y ∧ y ≫ f.hom.hom = z

/-- A point transporting cocharacters in the residue group has a lift
transporting the same cocharacters in the generic group. -/
def OriginTransporterLiftStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {C : Chart R P} {S : SplitChart R k},
    C.NormalizedBy W → S.NormalizedBy W → S.Rational →
  ∀ (M : C.OriginModel S) (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop),
    (∀ l l', L l l' → S.TransportsPair z l l') →
    ∃ x, M.ReducesPoint x z ∧ ∀ l l', L l l' → C.TransportsPair x l l'

/-- Subsystem compatibility in both fields and lifting cocharacter transporters
in the second field suffice for geometric lifting between the two fields. -/
theorem motionGeometricLift_of_restriction (hres : OriginRestrictionStatement.{i,x,y,r,u})
    (hres' : OriginRestrictionStatement.{i,x,y,r,u'})
    (hlift : OriginTransporterLiftStatement.{i,x,y,r,u'}) :
    MotionGeometricLiftStatement.{i,x,y,r,u,u'} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ F' _ _ _ _ A B P A' B' P' W h C C₀ E E₀ j j'
    hn hn' hn₀ hn₀' hj hj' S₀ hs₀ hsr₀ M₀ M₀' z L hx
  obtain ⟨S, f, hf, hs, hsr⟩ := SplitChart.exists_restriction hp hr hj hs₀ hsr₀
  obtain ⟨M⟩ := originModelExistence hp hr hn S hs
  obtain ⟨M'⟩ := originModelExistence hp hr hn' S hs
  obtain ⟨x, s, hsx, hsz, hxl⟩ := hx
  obtain ⟨y, hy, hyz⟩ := (hres hp hr hn₀ hj hs₀ hsr₀ hf M M₀ x z).mp ⟨s, hsx, hsz⟩
  obtain ⟨x', hx', hxl'⟩ := hlift hp hr hn' hs hsr M' y L fun l l' hll =>
    M.transportsPair_reduce hy (hxl l l' hll)
  obtain ⟨s', hsx', hsz'⟩ := (hres' hp hr hn₀' hj' hs₀ hsr₀ hf M' M₀' x' z).mpr ⟨y, hx', hyz⟩
  exact ⟨x', s', hsx', hsz', hxl'⟩

end Langlands.Endoscopy.Weighted.Facet
