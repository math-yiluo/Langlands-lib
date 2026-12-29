import Langlands.Endoscopy.LieKernel.OrdinaryChangeChoice
import Langlands.Endoscopy.LieKernel.OrdinaryChangeChartRatio
import Langlands.Endoscopy.LieKernel.OrdinaryChangeCoordinates
import Langlands.Endoscopy.LieKernel.OrdinaryChangeDelta
import Langlands.Endoscopy.LieKernel.OrdinaryRationalImages

/-! # Change of the ordinary transfer factor -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis TransferFactor TransferFactor.ADataChange AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {D : OrdinaryData G H}
  {ψ ψ' : UnitaryAdditiveCharacter F}
  {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
  {P' : Kernel G ψ'} {R' : Kernel S ψ'} {Q' : Kernel H ψ'}

set_option maxHeartbeats 2000000 in
/-- Move the first diagram in any relative value, fixing the second diagram. -/
theorem relativeValue_change (hKC : KernelChangeStatement.{u}) (hW : WeilRootChangeStatement.{u})
    (hG : IsConnectedReductive G) (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    (hroot : C.CarriesRoots) (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    {y : Space H} {x : Space G} (d : C.Diagram y x) :
    ∃ d' : C.Diagram (σ y) (τ x), ∀ {y₂ x₂} (d₂ : C.Diagram y₂ x₂) (v : ℂ),
      OrdinaryContext.RelativeValue d d₂ v → OrdinaryContext.RelativeValue d' d₂
        (P'.gamma * Q.gamma / (P.gamma * Q'.gamma) * v) := by
  classical
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨τS, hτS, _⟩ := (hKC S ψ ψ' R R' hc.2.1 hc'.2.1).1
  obtain ⟨hx', hy', hz', tG, htG, tH, htH, hzG, hzH⟩ :=
    exists_transport_coordinates hKC hc hc' τ σ τS hτ hσ hτS d
  let q := Units.mk0 (P'.gamma * Q.gamma / (P.gamma * Q'.gamma))
    (div_ne_zero (mul_ne_zero (gamma_ne_zero P') (gamma_ne_zero Q))
      (mul_ne_zero (gamma_ne_zero P) (gamma_ne_zero Q')))
  refine ⟨d.transport hx' hy' hz' tG htG tH htH hzG hzH,
    fun {_ _} d₂ v => d.relativeValue_transport hx' hy' hz' tG htG tH htH hzG hzH q ?_ d₂ v⟩
  let tS := Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F tG
  have htS : Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F tH = tS :=
    d.target.Z.targetMap_injective (hzH.trans hzG.symm)
  obtain ⟨_, A', _, ha', hv, hn, _⟩ := chart_change (K := K) hW hS τS hτS d.target.Z tS hzG
  intro c
  obtain ⟨c', hs, hi⟩ := d.transport_choice hS hH hroot hx' hy' hz' tG htG tH htH hzG hzH
    A' ha' (fun α hα => (hv α hα).2) c
  refine ⟨c', hs, hi.trans (congrArg (c.I * ·) (Units.ext ?_))⟩
  let L := rootFinset K d.target.Z.i
  let M := rootFinsetFrom K d.target.Z.i d.target.Y.i d.target.a.hom
  have hsub : M ⊆ L := Finset.filter_subset _ _
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) _ d.target.Z.maximal.1
  have hg := (rootFinset_isGaloisRootSet hS d.target.Z.maximal hsplit).galois_mem
  have hf := roots_baseChange_finite hS d.target.Z.i hsplit
  have hh : ∀ g, ∀ α ∈ M, characterLattice.galoisRepresentation F K d.target.Z.T g α ∈ M :=
    fun g _ hα => rootFinsetFrom_galois hf g hα
  obtain ⟨_, _, he⟩ := hc.2.2.2.1 d.X d.target.Z d.b d.lift d.inner
  obtain ⟨_, _, he'⟩ := hc'.2.2.2.1 d.X d.target.Z d.b d.lift d.inner
  obtain ⟨_, _, hj⟩ := hc.2.2.2.2 d.target
  obtain ⟨_, _, hj'⟩ := hc'.2.2.2.2 d.target
  have hgs := chart_change_on_target hW hG τ hτ d.X d.target.Z d.b tG htG tS d.point rfl
    he he' L (d.roots_iff hG hS) hg c.aData A' c.values (fun α hα => (hv α hα).2)
  have hht := chart_change_on_target hW hH σ hσ d.target.Y d.target.Z d.target.a tH htH tS
    d.target.point htS hj hj' M (d.target.roots_iff hS hH hroot) hh c.aData A'
    (fun α hα => c.values α (hsub hα)) (fun α hα => (hv α (hsub hα)).2)
  exact ratio_of_common_indices (gamma_ne_zero P) (gamma_ne_zero Q') hn hgs hht
    (NormSigns.product_sdiff hsub hg hh)

/-- The factor ratio is independent of all the auxiliary witnesses on either side. -/
theorem delta_change (hKC : KernelChangeStatement.{u}) (hW : WeilRootChangeStatement.{u})
    (hU : RelativeValueUniqueStatement.{u}) (hI : OrdinaryRationalImagesStatement.{u})
    (hG : IsConnectedReductive G) (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    (hgeo : OrdinaryGeometry C D) (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    {y : Space H} {x : Space G} (h : D.image y x) : D.image (σ y) (τ x) ∧
    D.Δ (σ y) (τ x) = P'.gamma * Q.gamma / (P.gamma * Q'.gamma) * D.Δ y x := by
  obtain ⟨d⟩ := (hgeo.2.1 y x).mp h
  have hroot := (hI G S H hG hS hH C ψ P R Q hc ⟨y, d.z, ⟨d.target⟩⟩).1
  exact delta_eq_of_relativeValue_transport hU hG hS hH hgeo hroot _
    (relativeValue_change hKC hW hG hS hH hroot hc hc' τ σ hτ hσ) h

end Langlands.Endoscopy.LieKernel
