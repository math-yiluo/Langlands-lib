import Langlands.Ngo.Nonstandard.OpenFiber

/-! # Paired products on a common comparison open -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ReductiveLieOrbit.PicardData Geometry.Perverse Support Hitchin Hitchin.JetFlat
universe u v i j y z p q s t l m

section
open parameterOpen TensorProduct
attribute [local instance] parameterOpen.lft parameterOpen.sep parameterOpen.qc
  TracePair.field TracePair.algebra TracePair.finite TracePair.prime TracePair.different
  CameralJetCoordinates.finite CameralJetCoordinates.add CameralJetCoordinates.mod
  CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV LinearJetFiber.finV
  LinearJetFiber.addW LinearJetFiber.modW CameralChartData.affine CameralChartData.finiteI
  CameralChartData.characters CameralChartData.cocharacters CameralChartData.group

variable {k : Type u} [Field k] {G H : CommGroupScheme (sp k)}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {X Y : Over (sp k)} (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y)
  {B : Over (sp k)} [SmoothOfRelativeDimension 1 B.hom]
  (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ) (D : LineBundle B.left)

/-- Only the finite points with the prescribed jets and simple discriminant
away from the marks require product realizations. -/
def HasOpenFibers {n N : ℕ} (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
    (w₀ : K.Index → k) (h : Function.Surjective K.ev) (O : (K.ambient h w₀).left.Opens)
    (e : (schemeYoneda (sp k)).obj (K.ambient h w₀) ≅ base B (J.E.twistedBase D))
    (α : J.E.twistedBase D ≅ J'.E.twistedBase D) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [Finite L] (v : L ⊗[k] K.V)
    (hv : (K.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∈ O),
    (∀ χ : L →ₐ[k] AlgebraicClosure k,
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp K.δ K.τ (K.sectionOver χ v) =
        fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) →
    J.SimpleSections K v →
    ∃ (T : TracePair k G H a b) (σ : L ≃ₐ[k] T.E),
      T.HasFiberModels J J' r r' D (locus O) e (e ≪≫ Hitchin.baseIso B α) (inclusion O)
        (relabel _ O ((K.fiber h w₀).vector v) hv ((K.fiber h w₀).vector_over v) σ)

/-- The curve, charts, defect bounds and jet lengths are fixed. The comparison
open may vary with the sufficiently positive twist. -/
def HasOpenModels : Prop :=
  ∃ (B : Over (sp k)) (_ : SmoothOfRelativeDimension 1 B.hom) (_ : IsProper B.hom)
    (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' n N : ℕ) (_ : 2 ≤ N),
    ∀ d : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (d : ℤ) < Curve.degree B D) (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
      (w₀ : K.Index → k), ∀ h : Function.Surjective K.ev,
      ∃ (O : (K.ambient h w₀).left.Opens)
        (e : (schemeYoneda (sp k)).obj (K.ambient h w₀) ≅ base B (J.E.twistedBase D))
        (α : J.E.twistedBase D ≅ J'.E.twistedBase D),
        K.Compatible h w₀ e ∧ J.AllowsSimple K h w₀ O ∧ HasOpenFibers a b J J' r r' D K w₀ h O e α

/-- Shrink inside the comparison open to enforce simplicity away from the
marks. Keep the complexes and all the marked models on the larger open. -/
theorem HasOpenModels.jetModels [Finite k] (models : HasOpenModels a b) : HasJetModels a b := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', n, N, hN, data⟩ := models
  obtain ⟨d, hd⟩ := J.simpleOpenThreshold n N hN
  obtain ⟨m, hm⟩ := J.fiberThreshold n N hN
  obtain ⟨t, ht⟩ := openFiberThreshold a b J J' r r'
  refine ⟨B, inferInstance, inferInstance, inferInstance, hx, J, J', r, r', n, N, ?_⟩
  intro q
  obtain ⟨D, sq, hD, K, w₀, inputs⟩ := data (max (max q d.toNat) (max m.toNat t.toNat))
  obtain ⟨surj, meets⟩ := hd D (by omega) K
  obtain ⟨O, e, α, he, allows, fibers⟩ := inputs surj
  have generic := (hm D (by omega) K).2 surj w₀ e he
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨U, hu, member, simple⟩ := generic.shrink he (meets surj w₀ O allows)
  let i : locus U ⟶ locus O := Over.homMk (Scheme.homOfLE _ hu)
    (Scheme.homOfLE_ι_assoc _ hu _)
  refine ⟨D, sq, by omega, K, w₀, fun _ => ⟨locus O, inferInstance, inferInstance, inferInstance,
    U, i, member, ?_⟩⟩
  intro L _ _ _ v y hy jets
  let x := (K.fiber surj w₀).vector v
  have mem : x (IsLocalRing.closedPoint L) ∈ U := by
    rw [show x = y ≫ U.ι from hy.symm]
    exact (y (IsLocalRing.closedPoint L)).property
  obtain ⟨T, σ, fiber⟩ := fibers L v (hu mem) jets (simple L v mem jets)
  obtain ⟨z, hz, data⟩ := ht D (by omega) O e (e ≪≫ Hitchin.baseIso B α) x (hu mem)
    ((K.fiber surj w₀).vector_over v) T σ fiber
  refine ⟨T, σ, ?_⟩
  have eq : z = Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ y ≫ i.left := by
    apply (cancel_mono O.ι).mp
    have hi : i.left ≫ O.ι = U.ι := Scheme.homOfLE_ι _ hu
    rw [Category.assoc, Category.assoc, hi, hy]
    exact hz
  rw [← eq]
  exact data

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Local Picard models with neutral kernels and paired geometric models
on comparison opens for arbitrarily positive twists. -/
def LocalPair.HasOpenProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasOpenModels A.a B.a

theorem LocalPair.HasOpenProducts.jetProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasOpenProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasJetProducts.{u,v,i,j,y,z,p,q,s,t,l,m} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.jetModels A.a B.a⟩

/-- Apply the reduction for comparison opens to each matched pair. -/
theorem nonstandard_of_open_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasOpenProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_jet_products.{u,v,i,j,y,z,p,q,s,t,l,m} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).jetProducts)

end Langlands.Ngo.Nonstandard
