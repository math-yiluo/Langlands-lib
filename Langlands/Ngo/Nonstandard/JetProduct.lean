import Langlands.Ngo.Nonstandard.CameralJetFiber
import Langlands.Ngo.Nonstandard.SliceProduct

/-! # Nonstandard comparison from open loci with prescribed cameral jets -/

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
open TensorProduct
attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
  CameralChartData.affine CameralChartData.finiteI CameralChartData.characters
  CameralChartData.cocharacters CameralChartData.group OpenParameter.lft OpenParameter.qc OpenParameter.sep

variable {B : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 B.hom]
    (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ) (D : LineBundle B.left)
    (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- Extend the target of the map from the allowed open to the parameter field. -/
abbrev parameterBase (E : Type u) [Field E] [Algebra k E] : Over (Spec (.of E)) :=
  Over.mk (pullback.snd Z.hom (Spec.algebraMap k E))

variable (E : Type u) [Field E] [Algebra k E]
local instance : LocallyOfFiniteType (parameterBase Z E).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd Z.hom (Spec.algebraMap k E)))
local instance : QuasiCompact (parameterBase Z E).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd Z.hom (Spec.algebraMap k E)))
local instance : IsSeparated (parameterBase Z E).hom :=
  inferInstanceAs (IsSeparated (pullback.snd Z.hom (Spec.algebraMap k E)))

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

/-- A trace pair realized above a specified map into the comparison base.
The rational point over the trace field must project to that map. -/
def IsParameterFiber (x : Spec (.of T.E) ⟶ Z.left) : Prop :=
  ∃ (p : (parameterBase Z T.E).hom.fieldPoints T.E) (C F : Db T.ℓ (parameterBase Z T.E).left),
    p.1 ≫ pullback.fst Z.hom (Spec.algebraMap k T.E) = x ∧
    CameralChartData.HasPointwiseData.{u,u,u,u,u,u,u,u,u,u,u} J J' r r' D
      (parameterBase Z T.E) C F ∧
    (let z : (parameterBase Z T.E).left.finitePoints :=
       ⟨_, (parameterBase Z T.E).hom.base_mem_finitePoints_of_fieldPoints T.E p
          (IsLocalRing.closedPoint _)⟩
     IsStableFiber T.ℓ (parameterBase Z T.E) z C T.L.seq.P T.L.action ∧
     IsStableFiber T.ℓ (parameterBase Z T.E) z F T.R.seq.P T.R.action)

/-- Recover the same rational point after restricting to a principal open. -/
theorem slice_of_parameter (P : OpenParameter k) (f : P.slice.A →ₐ[k] T.E)
    (h : T.IsParameterFiber J J' r r' D P.Z ((P.parameter f).1 ≫ P.i.left)) :
    T.IsSliceFiber J J' r r' D P.slice f := by
  obtain ⟨p, C, F, hx, data, stable⟩ := h
  have hp : p = P.sectionAt (P.parameter f) := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact hx.trans (pullback.lift_fst ..).symm
    · exact p.2.trans (P.sectionAt (P.parameter f)).2.symm
  subst p
  refine ⟨C, F, data, ?_⟩
  rw [← P.point_parameter]
  exact stable

end TracePair

attribute [local instance] TracePair.field TracePair.algebra TracePair.finite
  TracePair.prime TracePair.different

/-- Realizations are needed only at parameters of the allowed open whose
geometric sections have the indicated jets under every embedding. -/
def HasJetFibers {n N : ℕ} (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
    (w₀ : K.Index → k) (h : Function.Surjective K.ev)
    (O : (Spec (.of (MvPolynomial (K.fiber h w₀).σ k))).Opens)
    (i : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial (K.fiber h w₀).σ k)) ⟶ Z) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [Finite L] (v : L ⊗[k] K.V) (y : Spec (.of L) ⟶ O.toScheme),
    y ≫ O.ι = (K.fiber h w₀).vector v →
    (∀ e : L →ₐ[k] AlgebraicClosure k,
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp K.δ K.τ (K.sectionOver e v) =
        fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) →
    ∃ (T : TracePair k G H a b) (e : L ≃ₐ[k] T.E),
      T.IsParameterFiber J J' r r' D Z (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ y ≫ i.left)

/-- Fix the number and length of jets before choosing the line bundle.
An allowed geometric solution is required for arbitrarily positive square twists. -/
def HasJetModels : Prop :=
  ∃ (B : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 B.hom)
    (_ : IsProper B.hom) (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' n N : ℕ),
    ∀ d : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (d : ℤ) < Curve.degree B D) (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
      (w₀ : K.Index → k), ∀ h : Function.Surjective K.ev,
      ∃ (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
        (_ : IsSeparated Z.hom) (O : (Spec (.of (MvPolynomial (K.fiber h w₀).σ k))).Opens)
        (i : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial (K.fiber h w₀).σ k)) ⟶ Z),
        K.HasSection h w₀ O ∧ HasJetFibers a b J J' r r' D Z K w₀ h O i

/-- Interpolate first, then restrict the comparison map to a geometrically
integral affine slice in the prescribed fibre. -/
theorem HasJetModels.sliceModels (h : HasJetModels a b) : HasSliceModels a b := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', n, N, jets⟩ := h
  obtain ⟨d, hd⟩ := J.jetThreshold n N
  refine ⟨B, inferInstance, inferInstance, inferInstance, hx, J, J', r, r', ?_⟩
  intro m
  obtain ⟨D, sq, hD, K, w₀, allowed⟩ := jets (max m d.toNat)
  have hm : (m : ℤ) < Curve.degree B D := by omega
  have ht : d ≤ Curve.degree B D := by omega
  let surj := hd D ht K
  obtain ⟨Z, _, _, _, O, i, hs, fibers⟩ := allowed surj
  let A := K.fiber surj w₀
  let P := A.onOpen O (K.meets surj w₀ O hs) i
  refine ⟨D, sq, hm, P.slice, ?_⟩
  intro L _ _ _ f
  obtain ⟨v, hv, hy⟩ := A.onOpen_vector O (K.meets surj w₀ O hs) i (P.parameter f)
  obtain ⟨T, e, fiber⟩ := fibers L v _ hy (fun e => K.jet_sectionOver w₀ e v hv)
  refine ⟨T, e, T.slice_of_parameter J J' r r' D P _ ?_⟩
  have he : (P.parameter (e.toAlgHom.comp f)).1 =
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ (P.parameter f).1 := by
    change Spec.map _ ≫ P.inclusion = _ ≫ Spec.map _ ≫ P.inclusion
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [he, Category.assoc]
  change T.IsParameterFiber J J' r r' D Z (_ ≫ _ ≫ A.map.resLE O _ le_rfl ≫ i.left)
  rw [← Category.assoc (P.parameter f).1]
  exact fiber

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Picard models with neutral kernels and realizations of the paired
stable fibres on the prescribed jet locus. -/
def LocalPair.HasJetProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasJetModels A.a B.a

theorem LocalPair.HasJetProducts.sliceProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasJetProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasSliceProducts.{u,v,i,j,y,z,p,q,s,t,l,m} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.sliceModels A.a B.a⟩

/-- Pass from the prescribed jet locus to the local comparison. -/
theorem nonstandard_of_jet_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasJetProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_slice_products.{u,v,i,j,y,z,p,q,s,t,l,m} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).sliceProducts)

end Langlands.Ngo.Nonstandard
