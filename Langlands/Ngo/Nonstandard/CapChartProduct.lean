import Langlands.Ngo.Nonstandard.StableCapChart

/-! # Local comparison from paired cap charts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ReductiveLieOrbit.PicardData Geometry.Perverse Support
universe u v i j y z p q s t l m w c

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft

variable (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u})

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

/-- Both products occur at the same finite point of the base on which
one compares stable gradings using cap models. -/
def HasCapCharts : Prop :=
  ∃ (Z : Over (Spec (.of D.E))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
    (_ : IsSeparated Z.hom) (C F : Db D.ℓ Z.left) (x : Z.left.finitePoints),
    HasTransverseCapCharts.{u,c,w} Z C F ∧
    IsStableFiber D.ℓ Z x C D.L.seq.P D.L.action ∧ IsStableFiber D.ℓ Z x F D.R.seq.P D.R.action

variable {D}

include ceiling split geom strict cap filtration prod in
theorem HasCapCharts.charts (h : D.HasCapCharts.{u,w,c}) : D.HasCharts.{u,w,c} := by
  obtain ⟨Z, _, _, _, C, F, x, data, hl, hr⟩ := h
  exact ⟨Z, inferInstance, inferInstance, inferInstance, C, F, x,
    data.charts ceiling split geom strict cap filtration prod, hl, hr⟩

end TracePair

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Picard models with neutral kernels and paired realizations on cap
charts for every sufficiently large residue degree. -/
def LocalPair.HasCapProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ D : TracePair P.k A.G B.G A.a B.a,
      D.degree = n ∧ D.HasCapCharts.{u,w,c}

include ceiling split geom strict cap filtration prod in
/-- The geometric inputs for the forward passage to the local theorem. -/
theorem nonstandard_of_cap_products
    (avg : CharacterAverageStatement.{u,c}) (symm : CharacterSymmetryStatement.{u,c})
    (supp : StableSupportMeetingStatement.{u,c})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasCapProducts.{u,v,i,j,y,z,p,q,s,t,l,m,w,c}) :
    NonstandardStatement.{u,v,i,j,y,z} := by
  apply nonstandard_of_chart_products.{u,v,i,j,y,z,p,q,s,t,l,m,w,c} avg symm supp
  intro P
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, n₀, hD⟩ := h P
  refine ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, n₀, ?_⟩
  intro n hn hlarge
  obtain ⟨D, he, data⟩ := hD n hn hlarge
  exact ⟨D, he, data.charts ceiling split geom strict cap filtration prod⟩

end Langlands.Ngo.Nonstandard
