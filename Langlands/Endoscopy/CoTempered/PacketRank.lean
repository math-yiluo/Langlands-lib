import Langlands.Endoscopy.CoTempered.RationalTransportProof
import Langlands.Endoscopy.CoTempered.PacketDual
import Langlands.Endoscopy.Classification.LocalAubertProductCuspidal

/-! # Maximal classical Levi occurrences and packet support ranks -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Langlands.Endoscopy.CoTempered.ClassicalLevi.RationalData
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
open Langlands.Endoscopy.Classification Plancherel MixedProductTensor
universe u v b

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}
    {L : ClassicalLevi E P} {D : RationalRealization F G} (R : L.RationalData D)
    (C : RationalRealization F L.H)

/-- Conjugate the standard Levi to the concrete one, split off the general
linear factor and express the residual factor in its rational chart. -/
def productEquiv : levi D.chart.i D.chart.ν R.J ≃ₜ* GeneralLinear L.k E × C.chart.X :=
  (R.standardEquiv.trans L.equiv).trans
    { toMulEquiv := (MulEquiv.refl _).prodCongr C.equiv.symm.toMulEquiv
      continuous_toFun := continuous_fst.prodMk (C.equiv.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (C.equiv.continuous.comp continuous_snd) }

variable (X : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E)) (Y : SmoothRep.{0,u,v} ℂ L.H)

/-- Both descriptions of the tensor use the same carrier. -/
def productTensorIso :
    pullback R.standardEquiv (pullback L.equiv (externalObj (X,Y))) ≅
      pullback (R.productEquiv C) (externalObj (X,C.rep Y)) :=
  mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ (X ⊗[ℂ] Y)) fun g => by
    ext z
    let a := L.equiv (R.standardEquiv g)
    change (external X.representation Y.representation) a z =
      (external X.representation Y.representation) (a.1, C.equiv (C.equiv.symm a.2)) z
    rw [C.equiv.apply_symm_apply])

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
local instance : NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro U hU
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

variable (Z : SmoothRep.{0,u,v} ℂ G)

theorem product_jacquet (h : L.Occurs Z X Y) :
    IsSubquotient (externalObj (X,C.rep Y))
      (pullback (R.productEquiv C).symm (R.standardJacquet.obj (D.rep Z))) := by
  have h' := ((R.occurs_standard_iff Z X Y).mp h).2
  have ht : IsSubquotient (pullback R.standardEquiv (pullback L.equiv (externalObj (X,Y))))
      (R.standardJacquet.obj (D.rep Z)) := isSubquotient_iff_representation.mpr h'
  exact (subquotient_pullback_right_iff (R.productEquiv C).symm).mpr
    (ht.of_iso_left (R.productTensorIso C X Y))

theorem occurs_nontrivial (h : L.Occurs Z X Y) : Nontrivial X := by
  let τ : Representation ℂ L.M (X ⊗[ℂ] Y) := L.tensorAction X Y
  have hi : τ.IsIrreducible := h.1
  have hn : Nontrivial (X ⊗[ℂ] Y) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.M) τ.asModule
  by_contra! hX
  exact not_subsingleton _ (inferInstance : Subsingleton (X ⊗[ℂ] Y))

theorem product_induction (X : SmoothRep.{0,u,max u v} ℂ (GeneralLinear L.k E))
    (Y : SmoothRep.{0,u,max u v} ℂ L.H) (Z : SmoothRep.{0,u,max u v} ℂ G)
    (h : IsSubquotient Z
    ((normalizedInductionFunctor L.decomp L.closed).obj (pullback L.equiv (externalObj (X,Y))))) :
    IsSubquotient (D.rep Z)
      (R.standardInduction.obj (pullback (R.productEquiv C) (externalObj (X,C.rep Y)))) := by
  exact (h.pullback D.equiv).of_iso_right ((R.standardInductionIso.app _) ≪≫
    R.standardInduction.mapIso (R.productTensorIso C X Y))

section Packet
open Jacquet.Localization
variable {A H : LocalGroup.{u}} {Q : Subgroup A.X} {W : ClassicalLevi E Q}
    {B : RationalRealization F A.X} (R : W.RationalData B) (C : RationalRealization F W.H)

/-- The subgroup and radical identifications for refining a specified maximal
classical Levi by a left parabolic and a right standard parabolic. -/
structure Refinement (I : Finset C.chart.Roots)
    (P M U : Subgroup (GeneralLinear W.k E)) {α : Type b} (S : α → Subgroup M) where
  J : Finset R.J
  product : B.chart.LeviProduct R.J J P M U (parabolic C.chart.i C.chart.ν I)
    (levi C.chart.i C.chart.ν I) (unipotent C.chart.i C.chart.ν I)
  coordinates : product.equiv = R.productEquiv C
  radicals : ∀ x : leviIndex R.J J, product.CoversAt S (C.chart.radicals I)
    (B.chart.radicals (leviIndex R.J J) (B.chart.omitRoot x))

/-- For either concrete occurrence, the rank change is computed on the
refined supporting Levi. -/
theorem packet_rank_drop
    (e : W.H ≃ₜ* H.X) (hc : ∀ x, x ∈ A.identity) (hc' : ∀ x, x ∈ H.identity)
    (π : A.Irr.{u,max (u+1) v}) (σ : H.Irr.{u,max (u+1) v})
    [LocallyCompactSpace (GeneralLinear W.k E)] [NonarchimedeanGroup (GeneralLinear W.k E)]
    [SecondCountableTopology (GeneralLinear W.k E)]
    {P M U : Subgroup (GeneralLinear W.k E)} [CompactSpace (Induction.LeftQuotient P)]
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set (GeneralLinear W.k E)))
    (τ : SmoothRep.{0,u,max (u+1) v} ℂ M) (ha : IsAdmissible τ.representation)
    (hτ : τ.IsIrreducible) (X : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear W.k E))
    (hX : IsSubquotient X ((normalizedInductionFunctor d hu).obj τ))
    {I : Finset C.chart.Roots} (hs : C.chart.PointSeries (C.equiv.trans e) I σ)
    {α : Type b} (S : α → Subgroup M)
    (hS : ∀ i, Subsingleton (Coinvariants τ.representation (S i) 1))
    (T : R.Refinement C I P M U S)
    {n : ℕ} (geo : LeviRestriction (B.chart.standardLevi (leviIndex R.J T.J))
      (C.chart.standardLevi I) n)
    (h : let Y := pullback e (H.model σ)
         IsSubquotient (A.model π) ((normalizedInductionFunctor W.decomp W.closed).obj
           (pullback W.equiv (externalObj (X,Y)))) ∨ W.Occurs (A.model π) X Y) :
    (B.packetModels hc).rank π = n + (C.chart.atGroup (C.equiv.trans e) hc').rank σ := by
  refine B.chart.product_rank_drop C.chart B.equiv (C.equiv.trans e) hc hc' π σ d hu τ ha hτ X
    hX hs T.product (T.product.cuspidal_right C.chart S τ hS T.radicals) geo ?_
  dsimp only
  rw [T.coordinates]
  let Y := pullback e (H.model σ)
  have hY : pullback (C.equiv.trans e) (H.model σ) = C.rep Y := rfl
  rw [hY]
  rcases h with hi | hj
  · have hprod := product_induction.{u,max (u+1) v} R C X Y (A.model π) hi
    exact .inl hprod
  · exact .inr ⟨occurs_nontrivial X Y (A.model π) hj, R.product_jacquet C X Y (A.model π) hj⟩

end Packet
end Langlands.Endoscopy.CoTempered.ClassicalLevi.RationalData
