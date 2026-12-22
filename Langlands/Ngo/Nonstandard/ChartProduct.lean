import Langlands.Ngo.Nonstandard.StableChart
import Langlands.Ngo.Nonstandard.LocalGlobalization

/-! # From geometric charts and transverse torsors to the local comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ReductiveLieOrbit.PicardData Geometry.Perverse Support
universe u v i j y z p q s t l m w c

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (C F : Db ℓ X.left)

/-- Two arithmetic complexes on the good base. Test each of their perverse
families on geometric charts, and compare the ordinary lisse sheaves on a
smooth open via torsors with isogenous neutral components. -/
structure TransverseCharts where
  U : Scheme.{u}
  j : U ⟶ X.left
  [imm : IsOpenImmersion j]
  [irr : IrreducibleSpace U]
  [aff : IsAffine U]
  d : ℕ
  [smooth : SmoothOfRelativeDimension d (j ≫ X.hom)]
  E : Type u
  [field : Field E]
  base : IsFiniteOrGeometric E
  different : ringChar E ≠ ℓ
  D : SupportCover.{u,w} ℓ E j
  dense : ∀ i, DenseRange (D.g i).base
  left : ∀ i, HasStableChart.{u,c} (fun n =>
    (restrictHeart ℓ (D.p i) (D.hp i)).obj (perverseGrading X.hom C n))
  right : ∀ i, HasStableChart.{u,c} (fun n =>
    (restrictHeart ℓ (D.p i) (D.hp i)).obj (perverseGrading X.hom F n))
  left_lisse : LisseCohomology ℓ ((pull ℓ j).obj C)
  right_lisse : LisseCohomology ℓ ((pull ℓ j).obj F)
  transverse :
    letI : Smooth (j ≫ X.hom) := SmoothOfRelativeDimension.smooth d _
    ∀ y, TransverseAt (j ≫ X.hom) y (smoothMonodromy (j ≫ X.hom) ℓ)
      (ordinaryLisse _ left_lisse) (ordinaryLisse _ right_lisse)

attribute [local instance] TransverseCharts.imm TransverseCharts.irr TransverseCharts.aff
  TransverseCharts.smooth TransverseCharts.field

variable {X C F} (S : TransverseCharts.{u,w,c} X C F)
    (avg : CharacterAverageStatement.{u,c}) (symm : CharacterSymmetryStatement.{u,c})
    (supp : StableSupportMeetingStatement.{u,c})

/-- Supply the support inputs separately on the two sides of the comparison. -/
def TransverseCharts.goodOpen : GoodOpenData.{u,w} ℓ k where
  X := X
  C := C
  F := F
  U := S.U
  j := S.j
  d := S.d
  E := S.E
  base := S.base
  different := S.different
  D := S.D
  left_support := S.D.hasSupportedLift_of_charts S.base S.different S.dense avg symm supp S.left
  right_support := S.D.hasSupportedLift_of_charts S.base S.different S.dense avg symm supp S.right
  left_lisse := S.left_lisse
  right_lisse := S.right_lisse
  transverse := S.transverse

include S avg symm supp in
/-- Arithmetic comparison on the good base by the transverse argument of §8.8. -/
theorem TransverseCharts.comparison :
    GradedComparison (perverseGrading X.hom C) (perverseGrading X.hom F) :=
  (S.goodOpen avg symm supp).comparison

include S avg symm supp in
/-- When the complexes realize the stable grades on the base, this gives
the stable comparison there before any globalization. -/
theorem TransverseCharts.stableComparison {A : PerverseAction.{u,v} ℓ X}
    {B : PerverseAction.{u,i} ℓ X} (hc : A.Stable (perverseGrading X.hom C))
    (hf : B.Stable (perverseGrading X.hom F)) : StableComparison A B :=
  ⟨_, _, hc, hf, S.comparison avg symm supp⟩

end

namespace TracePair
attribute [local instance] field algebra finite left_qc right_qc left_lft right_lft
  left_compact right_compact left_sep right_sep isFinite onto prime different

variable {k : Type u} [Field k] {G H : CommGroupScheme (Spec (.of k))}
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {X Y : Over (Spec (.of k))} {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}
    (D : TracePair k G H a b)

local instance : Fintype D.E := Fintype.ofFinite _
local instance : Fact (ringChar D.E).Prime := ⟨CharP.char_is_prime D.E _⟩
local instance : Fact (ringChar (AlgebraicClosure D.E)).Prime := by
  rw [← Algebra.ringChar_eq D.E (AlgebraicClosure D.E)]
  infer_instance
local instance : Fact (ringChar (AlgebraicClosure D.E) ≠ D.ℓ) := by
  rw [← Algebra.ringChar_eq D.E (AlgebraicClosure D.E)]
  infer_instance

/-- Realize the two global actions at a common finite point on the good
base. The transverse torsor calculation need not hold at that point. -/
def HasCharts : Prop :=
  ∃ (Z : Over (Spec (.of D.E))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
    (_ : IsSeparated Z.hom) (C F : Db D.ℓ Z.left) (x : Z.left.finitePoints),
    Nonempty (TransverseCharts.{u,w,c} Z C F) ∧
    IsStableFiber D.ℓ Z x C D.L.seq.P D.L.action ∧ IsStableFiber D.ℓ Z x F D.R.seq.P D.R.action

variable {D}

theorem HasCharts.realized (h : D.HasCharts.{u,w,c}) (avg : CharacterAverageStatement.{u,c})
    (symm : CharacterSymmetryStatement.{u,c}) (supp : StableSupportMeetingStatement.{u,c}) :
    D.Realized.{u,w} := by
  obtain ⟨Z, _, _, _, C, F, x, ⟨S⟩, hl, hr⟩ := h
  exact ⟨S.goodOpen avg symm supp, x, hl, hr⟩

end TracePair

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Local integral and Picard models with chart presentations of the
paired global products over every sufficiently large residue degree. -/
def LocalPair.HasChartProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ D : TracePair P.k A.G B.G A.a B.a,
      D.degree = n ∧ D.HasCharts.{u,w,c}

/-- Forward reduction of §§8.8.3–8.8.7 with the support statements and
geometric constructions left explicit. -/
theorem nonstandard_of_chart_products
    (avg : CharacterAverageStatement.{u,c}) (symm : CharacterSymmetryStatement.{u,c})
    (supp : StableSupportMeetingStatement.{u,c})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasChartProducts.{u,v,i,j,y,z,p,q,s,t,l,m,w,c}) :
    NonstandardStatement.{u,v,i,j,y,z} := by
  apply nonstandard_of_supported_products.{u,v,i,j,y,z,p,q,s,t,l,m,w}
  intro P
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, n₀, hD⟩ := h P
  refine ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, n₀, ?_⟩
  intro n hn hlarge
  obtain ⟨D, he, geom⟩ := hD n hn hlarge
  exact ⟨D, he, geom.realized avg symm supp⟩

end Langlands.Ngo.Nonstandard
