import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.Endoscopy.Weighted.TameCentralizersProof
import Langlands.Endoscopy.Weighted.RootLeading

/-! # The discriminant factor at a matched ordinary class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {U : LocalLieFamily C e} {b : RegularParameter π ρ S}

local notation "K" => SeparableClosure F
local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)

local instance affineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((BG).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

local instance finiteExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType M.X.hom] : LocallyOfFiniteType ((BG).obj M).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

namespace LocalLieFamily.OrdinaryChart

variable {Z : ToralPoint D (SeparableClosure F)}
variable (A : U.OrdinaryChart b Z)

/-- Transport the Levi toral tangent into the torus of the ambient pinning. -/
def ambientTangent : lieKernel C.Q.toSplitPinning.torus.toGrp K :=
  Lie.targetMap ((BG).map (CommGroupScheme.groupHom C.torus.hom)) K A.z.ξ

theorem ambientTangent_coordinates :
    IsToralTangent A.ambientTangent (C.A.coordinates Z) := by
  intro χ
  obtain ⟨x, rfl⟩ := C.A.weight.surjective χ
  rw [C.A.coordinates_apply, ← C.L.coordinates_apply Z x, ← A.hz, A.z.tangent,
    ← C.lattice, Lie.characterValue_comp]
  rfl

theorem ambient_conjugate (a : (U.family.data b).C) :
    ∃ g : Points K C.G, adjoint C.G K g
      (extend K C.G ((U.family.data b).point a)).val =
      Lie.kernelBaseChangeLinearEquiv F K C.G K (toralVector C.Q.toSplitPinning A.ambientTangent) := by
  let : IsAffineHom ((BG).obj C.Q.torus.toGrp).X.hom := C.Q.isSplitTorus.isAffineHom
  obtain ⟨g, hg⟩ := conjugate_point K C.i (U.y b) (U.orbit b).A a 1 A.g
  rw [one_smul, A.hg, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
    ← Lie.kernelBaseChangeLinearEquiv_target F K K, C.commutes,
    Functor.map_comp, Lie.targetMapLinear_comp, LinearMap.comp_apply] at hg
  exact ⟨g, hg⟩

include A in
theorem discriminant (hr : ToralRegular Z) (a : (U.family.data b).C) :
    algebraMap F K (lieDiscriminant F ((U.family.data b).point a)) = Z.rootProduct := by
  obtain ⟨g, hg⟩ := A.ambient_conjugate a
  refine Eq.trans (discriminant_extend C.G K ((U.family.data b).point a)).symm ?_
  refine Eq.trans (discriminant_adjoint C.G K g
    (extend K C.G ((U.family.data b).point a)).val).symm ?_
  rw [hg]
  exact (LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F K C.G)
    (toralVector C.Q.toSplitPinning A.ambientTangent)).trans
    (discriminant_coordinates _ _ C.A A.ambientTangent_coordinates hr)

end LocalLieFamily.OrdinaryChart

variable {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {k : Type*} [Field k] [Finite k]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π' : UnramifiedQuotient L Γ}
  {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {l : ToralLabel D (AlgebraicClosure k)}
  {X : ToralPoint D P.tame.tameField} {Y : ToralPoint D Q.tame.tameField}

/-- The common label fixes the valuation of the product over the absolute roots,
including both members of each opposite pair. -/
theorem LabelField.rootProduct_valuation
    (hX : HasToralLabel P.grading.graded X l) (hY : HasToralLabel Q.grading.graded Y l) :
    LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
        (P.tame.geometricPoint X).rootProduct =
      LocalField.algebraicExtensionAddValuation L (SeparableClosure L)
        (Q.tame.geometricPoint Y).rootProduct := by
  let := Fintype.ofFinite D.I
  have h (i : D.I) :
      LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
          (P.tame.geometricPoint X (D.datum.root i)) =
        LocalField.algebraicExtensionAddValuation L (SeparableClosure L)
          (Q.tame.geometricPoint Y (D.datum.root i)) :=
    (P.grading.val_eq (X (D.datum.root i))).symm.trans
      ((congrArg (WithTop.map fun t : ℚ => (t : ℝ))
        (hX.2.sameGradedTerm hY.2 i (Set.mem_univ i)).1).trans
          (Q.grading.val_eq (Y (D.datum.root i))))
  suffices ∀ s : Finset D.I,
      LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
          (∏ i ∈ s, P.tame.geometricPoint X (D.datum.root i)) =
        LocalField.algebraicExtensionAddValuation L (SeparableClosure L)
          (∏ i ∈ s, Q.tame.geometricPoint Y (D.datum.root i)) from this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, AddValuation.map_one, AddValuation.map_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, AddValuation.map_mul,
      AddValuation.map_mul, h i, ih]

variable {C' : LocalLevi π' ρ S} {U' : LocalLieFamily C' e} {c : RegularParameter π' ρ S}

/-- The discriminant factor is common to all ordinary classes over either of
the two labelled stable parameters. -/
theorem LocalLieFamily.OrdinaryChart.discriminantFactor_eq
    (A : U.OrdinaryChart b (P.tame.geometricPoint X))
    (B : U'.OrdinaryChart c (Q.tame.geometricPoint Y))
    (hX : HasToralLabel P.grading.graded X l) (hY : HasToralLabel Q.grading.graded Y l)
    (a : (U.family.data b).C) (a' : (U'.family.data c).C) :
    lieDiscriminantFactor F ((U.family.data b).point a) =
      lieDiscriminantFactor L ((U'.family.data c).point a') := by
  have hr := (P.tame.geometricPoint_regular X).mpr hX.1
  have hs := (Q.tame.geometricPoint_regular Y).mpr hY.1
  have hx := A.discriminant hr a
  have hy := B.discriminant hs a'
  have hn := FML.ord_of_ne_zero F ((map_ne_zero (algebraMap F (SeparableClosure F))).mp
    (hx.trans_ne hr.rootProduct_ne_zero))
  have hm := FML.ord_of_ne_zero L ((map_ne_zero (algebraMap L (SeparableClosure L))).mp
    (hy.trans_ne hs.rootProduct_ne_zero))
  have hv := LabelField.rootProduct_valuation (P := P) (Q := Q) hX hY
  rw [← hx, ← hy, LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hn,
    LocalField.algebraicExtensionAddValuation_base_of_ord_eq L _ hm, WithTop.coe_inj,
    Int.cast_inj] at hv
  exact P.frame.sqrt_abs_eq Q.frame hn (hm.trans (congrArg _ hv.symm))

end Langlands.Endoscopy.Weighted
