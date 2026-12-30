import Langlands.Ngo.Nonstandard.ComparisonSlice
import Langlands.Ngo.Nonstandard.PointwiseDefectComparison
import Langlands.Ngo.Nonstandard.CapChartProduct

/-! # From a geometric slice to the nonstandard local comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ReductiveLieOrbit.PicardData Geometry.Perverse Support Hitchin
universe u v i j y z p q s t l m

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft
  ComparisonSlice.lft ComparisonSlice.qc ComparisonSlice.sep ComparisonSlice.ring ComparisonSlice.algebra

section
variable {k : Type u} [Field k] {G H : CommGroupScheme (Spec (.of k))}
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {X Y : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y)

open CategoryTheory.Limits
variable (S : ComparisonSlice k) (E : Type u) [Field E] [Algebra k E]

local instance : LocallyOfFiniteType (S.extend E).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd S.Z.hom (Spec.algebraMap k E)))
local instance : QuasiCompact (S.extend E).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd S.Z.hom (Spec.algebraMap k E)))
local instance : IsSeparated (S.extend E).hom :=
  inferInstanceAs (IsSeparated (pullback.snd S.Z.hom (Spec.algebraMap k E)))

namespace TracePair
attribute [local instance] field algebra finite left_qc right_qc left_lft right_lft
  left_compact right_compact left_sep right_sep isFinite onto prime different

variable {a b} (T : TracePair k G H a b)

local instance : Fintype T.E := Fintype.ofFinite _
local instance : Fact (ringChar T.E).Prime := ⟨CharP.char_is_prime T.E _⟩
local instance : Fact (ringChar (AlgebraicClosure T.E)).Prime := by
  rw [← Algebra.ringChar_eq T.E (AlgebraicClosure T.E)]
  infer_instance
local instance : Fact (ringChar (AlgebraicClosure T.E) ≠ T.ℓ) := by
  rw [← Algebra.ringChar_eq T.E (AlgebraicClosure T.E)]
  infer_instance

/-- The two stable fibres occur at the image of the given slice parameter. -/
def IsSliceFiber {B : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 B.hom]
    (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ) (D : LineBundle B.left)
    (S : ComparisonSlice k) (f : S.A →ₐ[k] T.E) : Prop :=
  ∃ C F : Db T.ℓ (S.extend T.E).left,
    CameralChartData.HasPointwiseData.{u,u,u,u,u,u,u,u,u,u,u} J J' r r' D (S.extend T.E) C F ∧
    IsStableFiber T.ℓ (S.extend T.E) (S.point f) C T.L.seq.P T.L.action ∧
    IsStableFiber T.ℓ (S.extend T.E) (S.point f) F T.R.seq.P T.R.action

end TracePair

attribute [local instance] TracePair.field TracePair.algebra TracePair.finite
  TracePair.prime TracePair.different

/-- Fix the curve, the two cameral data and the defect bounds before
choosing an arbitrarily positive twist. One slice for that twist must
work for every finite field of definition of a parameter. -/
def HasSliceModels : Prop :=
  ∃ (B : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 B.hom)
    (_ : IsProper B.hom) (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ),
    ∀ N : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (N : ℤ) < Curve.degree B D) (S : ComparisonSlice k),
      ∀ (E : Type u) [Field E] [Algebra k E] [Finite E] (f : S.A →ₐ[k] E),
        ∃ (T : TracePair k G H a b) (e : E ≃ₐ[k] T.E),
          T.IsSliceFiber J J' r r' D S (e.toAlgHom.comp f)

/-- Choose the twist once, then produce paired cap charts over extensions
of every sufficiently large positive degree. -/
theorem HasSliceModels.capCharts [Finite k] (h : HasSliceModels a b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ T : TracePair k G H a b,
      T.degree = n ∧ T.HasCapCharts.{u,u,u} := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', slices⟩ := h
  obtain ⟨N, hN⟩ := CameralChartData.pointwiseThreshold.{u,u,u,u,u,u,u,u,u,u,u} J J' hx r r'
  obtain ⟨D, hD, hd, S, models⟩ := slices N
  obtain ⟨n₀, points⟩ := S.parameters
  refine ⟨n₀, ?_⟩
  intro n hn hlarge
  obtain ⟨E, _, _, _, deg, ⟨f⟩⟩ := points n hn hlarge
  obtain ⟨T, e, C, F, data, left, right⟩ := models E f
  let : Fintype T.E := Fintype.ofFinite _
  exact ⟨T, e.toLinearEquiv.finrank_eq.symm.trans deg, S.extend T.E, inferInstance,
    inferInstance, inferInstance, C, F, S.point (e.toAlgHom.comp f),
    hN D hD hd _ C F data, left, right⟩

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Picard models with neutral kernels and paired realizations on
geometrically integral comparison slices. -/
def LocalPair.HasSliceProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasSliceModels A.a B.a

theorem LocalPair.HasSliceProducts.capProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasSliceProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasCapProducts.{u,v,i,j,y,z,p,q,s,t,l,m,u,u} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.capCharts A.a B.a⟩

/-- Apply the slice construction to each local pair. -/
theorem nonstandard_of_slice_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasSliceProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_cap_products.{u,v,i,j,y,z,p,q,s,t,l,m,u,u} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).capProducts)

end Langlands.Ngo.Nonstandard
