import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Geometry.Building.KPLieGradedAction
import Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOrderProof
import Langlands.Geometry.Building.KPMoyPrasadModelProof

/-! # Lattices, strict lattices and graded actions at a Kaletha–Prasad point

For a point `p : C.KPPoint Bd hP v`, that is, a point `g • x` of the reduced
building whose Moy–Prasad lattices are the rational split-bound lattices of the
chart `C` at `v` and whose bounded stabilizer is the full fixer, this module
derives:

* `Chart.KPPoint.fixer_eq`: `C.fixer v` is the bounded stabilizer of `g • x`;
* `Chart.KPPoint.mem_lattice_iff` and `Chart.KPPoint.mem_strict_iff`: the
  coordinate lattices `f.lattice v d` and strict lattices `f.strict v d` are
  `Ad(g) 𝔤_{x,d}` and `Ad(g) 𝔤_{x,d+}`;
* `Chart.KPPoint.conj_mem_filtrationStabilizer`: conjugation by `g` carries the
  full fixer into the stabilizer of the lattices at `x`;
* `Chart.KPPoint.gradeEquiv`: an additive isomorphism of each common grade
  `t.grade v d` with the graded piece `𝔤_{x,d}/𝔤_{x,d+}`, carrying the
  leading-term action of the full fixer to the graded adjoint action
  (`Chart.KPPoint.gradeEquiv_gradeAct`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj RationalLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The constructed Moy–Prasad lattices are periodic: `𝔤_{x,r+1} = 𝔪 𝔤_{x,r}`. -/
theorem kpLieFiltration_isPeriodic {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (Bd : KPBuildingDatum G) (hP : Bd.base.SatisfiesApartmentAxioms) :
    (kpLieFiltration Bd hP).IsPeriodic :=
  (moyPrasadLiePeriodic F G Bd.base moyPrasadModel Langlands.Geometry.Building.centralizerModel
    affineRootGroupModel minimalCongruentOrder hP (minimalCongruentCentralizerOrder F G Bd.base)).2

namespace Chart.KPPoint

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {Bd : KPBuildingDatum C.G} {hP : Bd.base.SatisfiesApartmentAxioms}
  {v : ToralPoint D ℚ}

/-- The full fixer is the bounded stabilizer of the point, as subgroups. -/
theorem fixer_eq (p : C.KPPoint Bd hP v) :
    C.fixer v = Bd.base.compactStabilizer (p.g • Bd.base.apartmentMap p.x) :=
  Subgroup.ext p.fixer

/-- The coordinate lattice at depth `d` is `Ad(g) 𝔤_{x,d}`. -/
theorem mem_lattice_iff (p : C.KPPoint Bd hP v) (f : C.Coordinates) (d : ℚ)
    (X : RationalLie.Space C.G) :
    X ∈ f.lattice v d ↔ GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X) ∈
      (kpLieFiltration Bd hP).lieFiltrationReal p.x (d : ℝ) := by
  rw [← f.splitBound_iff v d X]
  exact p.lattice d X

/-- The strict coordinate lattice at depth `d` is `Ad(g) 𝔤_{x,d+}`. -/
theorem mem_strict_iff (p : C.KPPoint Bd hP v) (f : C.Coordinates) (d : ℚ)
    (X : RationalLie.Space C.G) :
    X ∈ f.strict v d ↔ GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X) ∈
      (kpLieFiltration Bd hP).lieFiltrationPlusReal p.x (d : ℝ) := by
  have hper := kpLieFiltration_isPeriodic Bd hP
  rw [(kpLieFiltration Bd hP).mem_lieFiltrationPlusReal hper]
  constructor
  · intro hX
    obtain ⟨δ, hδ, hXδ⟩ := f.exists_lattice_of_mem_strict hX
    refine ⟨((d + δ : ℚ) : ℝ), by exact_mod_cast lt_add_of_pos_right d hδ, ?_⟩
    exact (p.mem_lattice_iff f (d + δ) X).mp hXδ
  · rintro ⟨s, hds, hXs⟩
    obtain ⟨q, hdq, hqs⟩ := exists_rat_btwn hds
    have hXq : X ∈ f.lattice v q := (p.mem_lattice_iff f q X).mpr
      ((kpLieFiltration Bd hP).lieFiltrationReal_antitone hper p.x hqs.le hXs)
    have hδ : (0 : ℚ) < q - d := sub_pos.mpr (by exact_mod_cast hdq)
    have h := f.lattice_add_le_strict (v := v) (d := d) hδ
    rw [add_sub_cancel] at h
    exact h hXq

/-- Conjugation by `g` carries an element of the full fixer into the stabilizer
of the lattices `𝔤_{x,r}`, given the compatibility of the lattices with the
building quotient. -/
theorem conj_mem_filtrationStabilizer (p : C.KPPoint Bd hP v)
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible) {h : rationalPoints C.G}
    (hh : h ∈ C.fixer v) :
    p.g⁻¹ * h * p.g ∈ (kpLieFiltration Bd hP).filtrationStabilizer p.x := by
  have hfix : h • (p.g • Bd.base.apartmentMap p.x) = p.g • Bd.base.apartmentMap p.x :=
    ((ValuationBuildingData.mem_compactStabilizer _).mp ((p.fixer h).mp hh)).2
  have hk : (p.g⁻¹ * h * p.g) • Bd.base.apartmentMap p.x = Bd.base.apartmentMap p.x := by
    rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  have key : ∀ c : rationalPoints C.G, c • Bd.base.apartmentMap p.x = Bd.base.apartmentMap p.x →
      ∀ r : ℝ, ((kpLieFiltration Bd hP).lieFiltrationReal p.x r).map (GenericLie.adjoint 𝒪[F] c) =
        (kpLieFiltration Bd hP).lieFiltrationReal p.x r := by
    intro c hc r
    rw [← lieFiltrationOnBuilding_apartmentMap hL, map_adjoint_lieFiltrationOnBuilding, hc]
  have hk' : (p.g⁻¹ * h * p.g)⁻¹ • Bd.base.apartmentMap p.x = Bd.base.apartmentMap p.x := by
    rw [inv_smul_eq_iff, hk]
  intro r X hX
  rw [← lieFiltrationReal_coe] at hX ⊢
  refine ⟨?_, ?_⟩
  · rw [← key _ hk]
    exact Submodule.mem_map_of_mem hX
  · rw [← key _ hk']
    exact Submodule.mem_map_of_mem hX

variable (p : C.KPPoint Bd hP v) (f : C.Coordinates)

/-- The map from a coordinate lattice to the graded piece `𝔤_{x,d}/𝔤_{x,d+}`,
`X ↦ Ad(g⁻¹) X mod 𝔤_{x,d+}`. -/
def toGraded (d : ℚ) : f.lattice v d →+ (kpLieFiltration Bd hP).gradedLie p.x (d : ℝ) where
  toFun X := Submodule.Quotient.mk
    ⟨GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X.val),
      (p.mem_lattice_iff f d X.val).mp X.property⟩
  map_zero' := by
    rw [← Submodule.Quotient.mk_zero]
    congr 1
    apply Subtype.ext
    simp
  map_add' X Y := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    simp

theorem toGraded_apply (d : ℚ) (X : f.lattice v d) :
    p.toGraded f d X = Submodule.Quotient.mk
      ⟨GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X.val),
        (p.mem_lattice_iff f d X.val).mp X.property⟩ := rfl

theorem toGraded_surjective (d : ℚ) : Function.Surjective (p.toGraded f d) := by
  intro z
  obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let X : RationalLie.Space C.G :=
    GenericLie.equiv 𝒪[F] C.G (GenericLie.adjoint 𝒪[F] p.g Y.val)
  have hX : GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X) = Y.val := by
    simp only [X, LinearEquiv.symm_apply_apply, genericAdjoint_inv_apply]
  have hXmem : X ∈ f.lattice v d := (p.mem_lattice_iff f d X).mpr (hX ▸ Y.property)
  refine ⟨⟨X, hXmem⟩, ?_⟩
  rw [toGraded_apply]
  congr 1
  exact Subtype.ext hX

theorem toGraded_ker (d : ℚ) :
    (f.strict v d).comap (f.lattice v d).subtype = (p.toGraded f d).ker := by
  ext X
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, toGraded_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  exact p.mem_strict_iff f d X.val

variable {t : Transport R k} (hr : ∀ d, (f.leading v d).range = t.grade v d)

/-- The common grade `t.grade v d` is the graded piece `𝔤_{x,d}/𝔤_{x,d+}` of
the Moy–Prasad filtration at `x`, through `Ad(g⁻¹)`. -/
def gradeEquiv (d : ℚ) : t.grade v d ≃+ (kpLieFiltration Bd hP).gradedLie p.x (d : ℝ) :=
  (f.quotient v d t (hr d)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (p.toGraded_ker f d)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (p.toGraded_surjective f d)))

theorem gradeEquiv_reduce (d : ℚ) (X : f.lattice v d) :
    p.gradeEquiv f hr d (f.reduce v d t (hr d).le X) = p.toGraded f d X := by
  have hq : (f.quotient v d t (hr d)).symm (f.reduce v d t (hr d).le X) =
      (QuotientAddGroup.mk X : f.lattice v d ⧸ (f.strict v d).comap (f.lattice v d).subtype) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [gradeEquiv, AddEquiv.trans_apply, hq]
  rfl

/-- The leading-term action of the full fixer on the common grade corresponds
to the graded adjoint action of the conjugate `g⁻¹ h g` on `𝔤_{x,d}/𝔤_{x,d+}`. -/
theorem gradeEquiv_gradeAct (hL : (kpLieFiltration Bd hP).IsAdjointCompatible)
    (h : C.fixer v) (d : ℚ) (z : t.grade v d) :
    p.gradeEquiv f hr d (f.gradeAct hr h d z) =
      (kpLieFiltration Bd hP).gradedAdjoint p.x (d : ℝ)
        ⟨p.g⁻¹ * h.val * p.g, p.conj_mem_filtrationStabilizer hL h.property⟩
        (p.gradeEquiv f hr d z) := by
  obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (hr d) z
  rw [f.gradeAct_reduce hr h X, gradeEquiv_reduce, gradeEquiv_reduce, toGraded_apply,
    toGraded_apply]
  change _ = (kpLieFiltration Bd hP).gradedAdjointMap p.x (d : ℝ) _ _
  rw [gradedAdjointMap_mk]
  congr 1
  apply Subtype.ext
  change GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm (h.val • X.val)) =
    GenericLie.adjoint 𝒪[F] (p.g⁻¹ * h.val * p.g)
      (GenericLie.adjoint 𝒪[F] p.g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X.val))
  rw [genericEquiv_symm_smul, ← GenericLie.adjoint_mul, ← GenericLie.adjoint_mul]
  congr 1
  group

end Chart.KPPoint

end Langlands.Endoscopy.Weighted.Facet
