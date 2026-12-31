import Langlands.Ngo.Nonstandard.JetCodimension
import Langlands.Ngo.Nonstandard.MovingJet
import Langlands.Ngo.Nonstandard.JetProduct

/-! # The prescribed jet locus from local incidence bounds -/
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

namespace CameralJetCoordinates

variable {C : Over X.left} {n N : ℕ} (J : CameralJetCoordinates X C n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- An ambient scheme with the chosen vector coordinates. -/
abbrev ambient : Over (Spec (.of k)) :=
  Over.mk (Spec.algebraMap k (MvPolynomial (J.fiber h w₀).σ k))

/-- Every geometric vector with the given restriction outside the open
either lies in a locus of high codimension or gives a bad moving jet. -/
def HasIncidence : Prop :=
  ∃ (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X C)
    (S : Set (J.ambient h w₀).left),
    ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) < schemeCodim S ∧
    ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
      J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
      (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∉ O →
      (J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω) ∈ S ∨
        MovingJet.HasFailure e J.ι n N ((J.fiber h w₀).vector v)

/-- The two kinds of obstruction both miss the generic point of the fibre. -/
theorem generic_mem_of_incidence [SmoothOfRelativeDimension 1 X.hom]
    (hi : J.HasIncidence h w₀ O)
    (hf : ∀ e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X C,
      MovingJet.JointFlat e J.ι n N) : (J.fiber h w₀).generic ∈ O := by
  obtain ⟨e, S, high, tests⟩ := hi
  obtain ⟨Ω, _, _, _, v, hv, hg⟩ := (J.fiber h w₀).generic_vector
  have hn := J.coheight_fiber h w₀
  by_contra ho
  rcases tests Ω v hv (by rw [hg]; exact ho) with hs | bad
  · rw [hg] at hs
    exact high.not_ge ((iInf₂_le _ hs).trans_eq hn)
  · have : IsLocallyNoetherian (J.ambient h w₀).left :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))))
    have bound := bad.cost (hf e)
    have he : Order.coheight ((J.fiber h w₀).vector v (IsLocalRing.closedPoint Ω)) =
        ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) := by rw [hg, hn]
    have hlt : ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) <
        ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) + 1 := by
      exact_mod_cast Nat.lt_succ_self _
    exact hlt.not_ge (bound.trans_eq he)

end CameralJetCoordinates

namespace CameralChartData

/-- Choose a degree that allows both prescribed jets and one additional
moving jet. The geometric section then follows from incidence bounds. -/
theorem incidenceThreshold [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,i,j} X) (n N : ℕ) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (J : CameralJetCoordinates X (H.E.twistedBase D) n N),
      Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k)
        (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens),
        J.HasIncidence h w₀ O → J.HasSection h w₀ O := by
  obtain ⟨d, hd⟩ := H.jetThreshold n N
  obtain ⟨d', hd'⟩ := H.movingThreshold n N
  refine ⟨max d d', ?_⟩
  intro D hD J
  refine ⟨hd D (le_trans (le_max_left _ _) hD) J, ?_⟩
  intro h w₀ O hi
  apply J.hasSection_of_generic h w₀ O
  exact J.generic_mem_of_incidence h w₀ O hi
    (fun e => hd' D (le_trans (le_max_right _ _) hD) _ e J.ι)

end CameralChartData

/-- For arbitrarily positive square twists, supply the incidence tests
and the paired geometric realizations on the resulting open. -/
def HasIncidenceModels : Prop :=
  ∃ (B : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 B.hom)
    (_ : IsProper B.hom) (_ : GeometricallyConnected B.hom) (_ : StacksIsProjective B.hom)
    (J J' : CameralChartData.{u,u,u,u} B) (r r' n N : ℕ),
    ∀ d : ℕ, ∃ (D : LineBundle B.left) (_ : Nonempty (Curve.SquareRoot B D))
      (_ : (d : ℤ) < Curve.degree B D) (K : CameralJetCoordinates B (J.E.twistedBase D) n N)
      (w₀ : K.Index → k), ∀ h : Function.Surjective K.ev,
      ∃ (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
        (_ : IsSeparated Z.hom) (O : (Spec (.of (MvPolynomial (K.fiber h w₀).σ k))).Opens)
        (i : Over.mk (O.ι ≫ Spec.algebraMap k (MvPolynomial (K.fiber h w₀).σ k)) ⟶ Z),
        K.HasIncidence h w₀ O ∧ HasJetFibers a b J J' r r' D Z K w₀ h O i

theorem HasIncidenceModels.jetModels (h : HasIncidenceModels a b) : HasJetModels a b := by
  obtain ⟨B, _, _, _, hx, J, J', r, r', n, N, jets⟩ := h
  obtain ⟨d, hd⟩ := J.incidenceThreshold n N
  refine ⟨B, inferInstance, inferInstance, inferInstance, hx, J, J', r, r', n, N, ?_⟩
  intro m
  obtain ⟨D, sq, hD, K, w₀, allowed⟩ := jets (max m d.toNat)
  have hm : (m : ℤ) < Curve.degree B D := by omega
  have ht : d ≤ Curve.degree B D := by omega
  obtain ⟨surj, section_of_incidence⟩ := hd D ht K
  obtain ⟨Z, _, _, _, O, i, hi, fibers⟩ := allowed surj
  exact ⟨D, sq, hm, K, w₀, fun _ => ⟨Z, inferInstance, inferInstance, inferInstance, O, i,
    section_of_incidence surj w₀ O hi, fibers⟩⟩

end

attribute [local instance] LocalPair.baseField LocalPair.finite LocalPair.field LocalPair.valuation
  LocalPair.topology LocalPair.localField LocalPair.algebra LocalPair.group
  LatticeModel.group_lft LatticeModel.space_lft cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

/-- Paired Picard realizations with a local incidence test for the good open. -/
def LocalPair.HasIncidenceProducts (P : LocalPair.{u,v,i,j,y,z}) : Prop :=
  ∃ (𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
    (L : P.s.PicardData.{u,p,s,l} 𝓙) (R : P.t.PicardData.{u,q,t,m} 𝓚)
    (A : L.SchemeModel P.k) (B : R.SchemeModel P.k)
    (hl : ∀ z, L.ρ z = z → z ∈ Set.range (algebraMap P.F L.Ω))
    (hr : ∀ z, R.ρ z = z → z ∈ Set.range (algebraMap P.F R.Ω))
    (I : BoundedTorusModel P.J.group) (I' : BoundedTorusModel P.K.group),
    (L.latticeExtensions A hl).HasNeutralKernel I ∧
    (R.latticeExtensions B hr).HasNeutralKernel I' ∧
    HasIncidenceModels A.a B.a

theorem LocalPair.HasIncidenceProducts.jetProducts {P : LocalPair.{u,v,i,j,y,z}}
    (h : P.HasIncidenceProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    P.HasJetProducts.{u,v,i,j,y,z,p,q,s,t,l,m} := by
  obtain ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models⟩ := h
  exact ⟨𝓙, 𝓚, L, R, A, B, hl, hr, I, I', hx, hy, models.jetModels A.a B.a⟩

/-- Deduce the local nonstandard assertion using the incidence bound. -/
theorem nonstandard_of_incidence_products
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u})
    (h : ∀ P : LocalPair.{u,v,i,j,y,z}, P.HasIncidenceProducts.{u,v,i,j,y,z,p,q,s,t,l,m}) :
    NonstandardStatement.{u,v,i,j,y,z} :=
  nonstandard_of_jet_products.{u,v,i,j,y,z,p,q,s,t,l,m} ceiling split geom strict cap filtration
    prod avg symm supp (fun P => (h P).jetProducts)

end Langlands.Ngo.Nonstandard
