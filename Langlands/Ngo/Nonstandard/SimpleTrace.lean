import Langlands.Ngo.Nonstandard.SimpleSpecialization

/-! # Paired traces at finite specializations of the prescribed fibre -/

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
open TensorProduct _root_.Topology
attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
  CameralChartData.affine CameralChartData.finiteI CameralChartData.characters
  CameralChartData.cocharacters CameralChartData.group OpenParameter.lft OpenParameter.qc OpenParameter.sep

variable {B : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 B.hom]
    (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ) (D : LineBundle B.left)
    (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
open Langlands.AlgebraicGeometry.AlgebraicSpace JetFlat

namespace CameralChartData
attribute [local instance] freeM finiteM freeN finiteN red finiteΘ finiteP etale onto finite_weylGroup

/-- Avoid a constructible family of exceptional parameters of the prescribed
dimension deficit while retaining the jets and geometric simplicity. -/
theorem SimpleGeneric.sections_avoiding [Finite k] [IsProper B.hom]
    {J : CameralChartData.{u,u,u,u} B} {D : LineBundle B.left} {n N : ℕ}
    {K : CameralJetCoordinates B (J.E.twistedBase D) n N} {h : Function.Surjective K.ev}
    {w₀ : K.Index → k}
    {e : (schemeYoneda (Spec (.of k))).obj (K.ambient h w₀) ≅ base B (J.E.twistedBase D)}
    (hg : J.SimpleGeneric K h w₀ e) (he : K.Compatible h w₀ e)
    {S : Set (K.ambient h w₀).left} (hc : IsConstructible S)
    (hs : ∀ x ∈ S, LeviImage.Parametrized (Curve.degree B D).toNat x) :
    ∃ n₀ : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L], n₀ ≤ Module.finrank k L →
      ∃ v : L ⊗[k] K.V, (K.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∉ S ∧
        (∀ χ : L →ₐ[k] AlgebraicClosure k,
          jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp K.δ K.τ
              (K.sectionOver χ v) = fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) ∧
        J.SimpleSections K v := by
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨U, hu, germ⟩ := LinearJetFiber.constructible_germ (K.fiber h w₀).generic hc
  obtain ⟨m, hm⟩ := hg.sections_large he (K.hasSection_of_generic h w₀ U hu)
  refine ⟨m, ?_⟩
  intro L _ _ _ hL
  obtain ⟨v, hv, jets, simple⟩ := hm L hL
  refine ⟨v, ?_, jets, simple⟩
  let χ : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hspec := (K.fiber h w₀).specializes_vector (TensorProduct.map χ.toLinearMap LinearMap.id v)
    ((K.prescribed_iff w₀ _).mpr (jets χ))
  rw [LinearJetFiber.vector_extend_point] at hspec
  exact fun hx => hg.1 (hs _ ((germ _ (hv ⟨_, rfl⟩) hspec).mp hx))

end CameralChartData

attribute [local instance] TracePair.field TracePair.algebra TracePair.finite
  TracePair.prime TracePair.different

/-- A comparison space over the ambient parameter scheme. At finite
parameters satisfying the geometric tests, require a lift on which the
paired products occur in the two stable stalks. -/
def HasSpecializedFibers {n N : ℕ} (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
    (w₀ : K.Index → k) (h : Function.Surjective K.ev) (π : Z ⟶ K.ambient h w₀)
    (S : Set (K.ambient h w₀).left) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [Finite L] (v : L ⊗[k] K.V),
    (K.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∉ S →
    (∀ χ : L →ₐ[k] AlgebraicClosure k,
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp K.δ K.τ (K.sectionOver χ v) =
        fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) →
    J.SimpleSections K v →
    ∃ (T : TracePair k G H a b) (e : L ≃ₐ[k] T.E) (x : Spec (.of T.E) ⟶ Z.left),
      x ≫ π.left = Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ (K.fiber h w₀).vector v ∧
      T.IsParameterFiber J J' r r' D Z x

/-- The curve, cameral charts, defect bounds and jet lengths are fixed
before the choice of a sufficiently positive square twist. -/
def HasSpecializedModels : Prop :=
  ∃ (B : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 B.hom)
    (_ : IsProper B.hom) (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' n N : ℕ) (_ : 2 ≤ N),
    ∀ d : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (d : ℤ) < Curve.degree B D) (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
      (w₀ : K.Index → k), ∀ h : Function.Surjective K.ev,
      ∃ (e : (schemeYoneda (Spec (.of k))).obj (K.ambient h w₀) ≅ base B (J.E.twistedBase D))
        (S : Set (K.ambient h w₀).left) (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom)
        (_ : QuasiCompact Z.hom) (_ : IsSeparated Z.hom) (π : Z ⟶ K.ambient h w₀),
        K.Compatible h w₀ e ∧ IsConstructible S ∧
        (∀ x ∈ S, LeviImage.Parametrized (Curve.degree B D).toNat x) ∧
        HasSpecializedFibers a b J J' r r' D Z K w₀ h π S

/-- One twist works simultaneously for the defect bounds and the generic
jet calculation. Its specializations supply cap charts in every sufficiently
large positive residue degree. -/
theorem HasSpecializedModels.capCharts [Finite k] (h : HasSpecializedModels a b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ T : TracePair k G H a b,
      T.degree = n ∧ T.HasCapCharts.{u,u,u} := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', n, N, hN, models⟩ := h
  obtain ⟨m, hm⟩ := CameralChartData.pointwiseThreshold.{u,u,u,u,u,u,u,u,u,u,u} J J' hx r r'
  obtain ⟨d, hd⟩ := J.fiberThreshold n N hN
  obtain ⟨D, sq, hD, K, w₀, data⟩ := models (max m d.toNat)
  obtain ⟨surj, generic⟩ := hd D (by omega) K
  obtain ⟨e, S, Z, _, _, _, π, he, hc, hs, fibers⟩ := data surj
  obtain ⟨n₀, large⟩ := (generic surj w₀ e he).sections_avoiding he hc hs
  refine ⟨n₀, ?_⟩
  intro i hi hlarge
  let L := FiniteField.galoisExtension k i
  have : Finite L := Module.finite_of_finite k
  have deg : Module.finrank k L = i := FiniteField.finrank_galoisExtension k i hi.ne'
  obtain ⟨v, hv, jets, simple⟩ := large L (by rwa [deg])
  obtain ⟨T, f, x, _, p, C, F, _, charts, left, right⟩ := fibers L v hv jets simple
  let : Fintype T.E := Fintype.ofFinite _
  have : LocallyOfFiniteType (parameterBase Z T.E).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Z.hom (Spec.algebraMap k T.E)))
  have : QuasiCompact (parameterBase Z T.E).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd Z.hom (Spec.algebraMap k T.E)))
  have : IsSeparated (parameterBase Z T.E).hom :=
    inferInstanceAs (IsSeparated (pullback.snd Z.hom (Spec.algebraMap k T.E)))
  let z : (parameterBase Z T.E).left.finitePoints :=
    ⟨_, (parameterBase Z T.E).hom.base_mem_finitePoints_of_fieldPoints T.E p
      (IsLocalRing.closedPoint _)⟩
  exact ⟨T, f.toLinearEquiv.finrank_eq.symm.trans deg, parameterBase Z T.E,
    inferInstance, inferInstance, inferInstance, C, F, z,
    hm D sq (by omega) _ C F charts, left, right⟩

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Paired Picard models with the two neutral kernels and geometric
realizations at specializations satisfying the jet and simple zero tests. -/
def LocalPair.HasSpecializedProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasSpecializedModels A.a B.a

theorem LocalPair.HasSpecializedProducts.capProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasSpecializedProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasCapProducts.{u,v,i,j,y,z,p,q,s,t,l,m,u,u} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.capCharts A.a B.a⟩

/-- Apply finite specialization to each local pair. -/
theorem nonstandard_of_specialized_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasSpecializedProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_cap_products.{u,v,i,j,y,z,p,q,s,t,l,m,u,u} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).capProducts)

end Langlands.Ngo.Nonstandard
