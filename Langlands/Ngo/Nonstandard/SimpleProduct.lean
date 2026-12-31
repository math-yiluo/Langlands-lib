import Langlands.Ngo.Nonstandard.GenericSimple

/-! # Paired trace fibres over sections with simple discriminant zeros -/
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
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped ENat
namespace CameralChartData
attribute [local instance] freeM finiteM freeN finiteN

variable (U : CameralChartData.{u,v,i,j} X) {D : LineBundle X.left} {n N : ℕ}
    (J : CameralJetCoordinates X (U.E.twistedBase D) n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- Outside an exceptional set, identify the rational marked jets of each
prescribed vector. Simplicity away from the marks suffices for membership. -/
def ContainsSimple
    (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X (U.E.twistedBase D))
    (S : Set (J.ambient h w₀).left) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
    J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
    let b := (J.fiber h w₀).vector v
    b (IsLocalRing.closedPoint Ω) ∉ S →
    ∃ (I : Type u) (_ : Fintype I) (P : Fin n → (Spec (.of Ω) ⟶ X.left)),
      Fintype.card I = Module.finrank ℤ U.M ∧ U.RationalMarks e b P I N ∧
      ((∀ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = b ≫ (J.ambient h w₀).hom →
        x ∉ Set.range P → U.SimpleAt (pointSection e b rfl) x) → b (IsLocalRing.closedPoint Ω) ∈ O)

/-- A sufficient geometric membership test for a comparison open. -/
def AllowsSimple : Prop :=
  ∃ (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X (U.E.twistedBase D))
    (S : Set (J.ambient h w₀).left),
    (∀ x ∈ S, LeviImage.Parametrized (Curve.degree X D).toNat x) ∧ U.ContainsSimple J h w₀ O e S

open KostantSection in
theorem ContainsSimple.split [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hd : 0 ≤ Curve.degree X D)
    (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D)
    {e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X (U.E.twistedBase D)}
    (L : SplitPresentation X U.pin D (U.E.twistedBase D)) {S : Set (J.ambient h w₀).left}
    (cover : ∀ x ∈ S, SubsystemImage U.pin D x) (hs : U.ContainsSimple J h w₀ O e S) :
    U.AllowsSimple J h w₀ O :=
  ⟨e, S, fun x hx => (cover x hx).parametrized U.good hd hg e L, hs⟩

/-- Choose the degree before specifying the twist, the jets or the open. -/
theorem simpleOpenThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (J : CameralJetCoordinates X (U.E.twistedBase D) n N), Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k)
        (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens),
        U.AllowsSimple J h w₀ O → J.HasSection h w₀ O := by
  obtain ⟨d, hd⟩ := U.simpleThreshold n N hN
  refine ⟨d, ?_⟩
  intro D hD J
  obtain ⟨he, hs⟩ := hd D hD J
  refine ⟨he, ?_⟩
  intro h w₀ O allowed
  obtain ⟨e, S, cover, incl⟩ := allowed
  obtain ⟨avoid, simple⟩ := hs h w₀
  obtain ⟨Ω, _, _, _, v, hv, hv'⟩ := (J.fiber h w₀).generic_vector
  have hS : (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∉ S := by
    rw [hv']
    exact fun hm => avoid (cover _ hm)
  obtain ⟨I, _, P, r, marks, mem⟩ := incl Ω v hv hS
  apply J.hasSection_of_generic h w₀ O
  rw [← hv']
  exact mem (simple Ω e _ hv' P I r marks)

end CameralChartData

/-- For each sufficiently large degree requirement, a square twist with
an open allowing simple zeros and paired trace fibres on that open. -/
def HasSimpleModels : Prop :=
  ∃ (B : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 B.hom)
    (_ : IsProper B.hom) (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' n N : ℕ) (_ : 2 ≤ N),
    ∀ d : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (d : ℤ) < Curve.degree B D) (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
      (w₀ : K.Index → k), ∀ h : Function.Surjective K.ev,
      ∃ (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
        (_ : IsSeparated Z.hom) (O : (Spec (.of (MvPolynomial (K.fiber h w₀).σ k))).Opens)
        (i : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial (K.fiber h w₀).σ k)) ⟶ Z),
        J.AllowsSimple K h w₀ O ∧ HasJetFibers a b J J' r r' D Z K w₀ h O i

theorem HasSimpleModels.jetModels [Finite k] (h : HasSimpleModels a b) : HasJetModels a b := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', n, N, hN, jets⟩ := h
  obtain ⟨d, hd⟩ := J.simpleOpenThreshold n N hN
  refine ⟨B, inferInstance, inferInstance, inferInstance, hx, J, J', r, r', n, N, ?_⟩
  intro m
  obtain ⟨D, sq, hD, K, w₀, allowed⟩ := jets (max m d.toNat)
  have hm : (m : ℤ) < Curve.degree B D := by omega
  have ht : d ≤ Curve.degree B D := by omega
  obtain ⟨surj, section_of_simple⟩ := hd D ht K
  obtain ⟨Z, _, _, _, O, i, hi, fibers⟩ := allowed surj
  exact ⟨D, sq, hm, K, w₀, fun _ => ⟨Z, inferInstance, inferInstance, inferInstance, O, i,
    section_of_simple surj w₀ O hi, fibers⟩⟩

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Paired Picard realizations with an open allowing simple discriminant zeros. -/
def LocalPair.HasSimpleProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasSimpleModels A.a B.a

theorem LocalPair.HasSimpleProducts.jetProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasSimpleProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasJetProducts.{u,v,i,j,y,z,p,q,s,t,l,m} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.jetModels A.a B.a⟩

/-- Deduce the local nonstandard assertion from the simple zero test. -/
theorem nonstandard_of_simple_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasSimpleProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_jet_products.{u,v,i,j,y,z,p,q,s,t,l,m} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).jetProducts)

end Langlands.Ngo.Nonstandard
