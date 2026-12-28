import Langlands.Stabilization.Geometric.UnipotentProductRows
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.UnipotentLabelFibres
import Langlands.Stabilization.Geometric.TransferRowsProof
import Langlands.Stabilization.Geometric.Descent.PureUnipotent

/-! # Factorization of every extended basis index over the identity -/

noncomputable section

open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {Y : A.Enlargement S}

open scoped CategoryTheory.MonObj in
/-- A pure rational orbit supplies an ordinary product at the identity. -/
theorem ordinary_at_identity (Y : A.Enlargement S) :
    ∃ ix k, A.ζ.IsUnipotentPart S (Y.I.product ix k).1 := by
  obtain ⟨i⟩ := A.G.nonempty
  have hx : (A.G.component i).Unipotent 1 := by
    intro n ρ
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self]
    exact ⟨1,pow_one _⟩
  let a := Descent.RationalOrbit.pure (H := A.G) (i := i) A.ζ unipotentBounded Y.T.arch hx
  have hu := a.mem_Γunip_of_one Y.D rfl
  obtain ⟨c,k,he,_⟩ := (unipotentFactorization.{u,v,w,r,u} Y).1 a hu
  have hp : Y.I.product (A.D.orbital c) k = Y.D.orbital (Y.P.productClass c k) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital c k))
  refine ⟨A.D.orbital c,k,(Y.D.mem_Γunip_iff_part _).mp ?_⟩
  rwa [hp, ← he]

namespace OrdinaryProducts

variable (ho : Y.OrdinaryProducts) (hi : LinearIndependent ℂ Y.P.orbital)
    (hs : Y.SpansOrbital)

include ho hi hs in
/-- One ordinary product in a part suffices to force every extended
index in that part to be a product. -/
theorem factors_of_part (ix : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (d : Y.D.ΔE) (hd : d.1 = (Y.I.product ix k).1) :
    ∃ t : A.D.ΔE × Y.I.Stable, Y.I.productE t.1 t.2 = d := by
  have hix := (transferRows Y.D).2.2.2.2.1 (Y.I.product ix k) (Y.I.product ix k)
  rw [Finsupp.single_eq_same] at hix
  obtain ⟨η,hη,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hix.trans_ne one_ne_zero)
  obtain ⟨⟨δ,l⟩,rfl⟩ := ho.product_of_inverse_mem hi hs transferRows ix k η hη
  have hδ := (transferRows Y.D).2.1 _ _ hη
  have h := (transferRows Y.D).2.2.2.2.2 d d
  rw [Finsupp.single_eq_same] at h
  obtain ⟨a,ha,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have he : a.1 = (Y.I.productE δ l).1 := ((transferRows Y.D).1 _ _ ha).trans (hd.trans hδ.symm)
  obtain ⟨p,j⟩ := a
  obtain rfl : p = (Y.I.productE δ l).1 := he
  obtain ⟨i,t,ht⟩ := ho δ l j
  apply ho.product_of_entry hi hs transferRows d ⟨δ.1,i⟩ t
  rw [ht]
  exact Finsupp.mem_support_iff.mp ha

/-- The extended product coordinates of the identity part, with their
full pair of indices and without an ellipticity hypothesis. -/
def identityFactors (ho : Y.OrdinaryProducts) (hi : LinearIndependent ℂ Y.P.orbital)
    (hs : Y.SpansOrbital) (q : A.ζ.Part S) (hq : A.ζ.IsUnipotentPart S q) :
    {t : A.D.ΔE × Y.I.Stable // (Y.I.productE t.1 t.2).1 = q} ≃ Y.D.delta q :=
  Equiv.ofBijective (fun t => t.property ▸ (Y.I.productE t.val.1 t.val.2).2) <| by
    have he (t : {t : A.D.ΔE × Y.I.Stable // (Y.I.productE t.1 t.2).1 = q}) :
        (⟨q,t.property ▸ (Y.I.productE t.val.1 t.val.2).2⟩ : Y.D.ΔE) =
          Y.I.productE t.val.1 t.val.2 := by
      exact Sigma.ext t.property.symm (by exact (eqRec_heq _ _))
    constructor
    · intro t s h
      exact Subtype.ext (Y.I.productE_injective
        ((he t).symm.trans ((congrArg (Sigma.mk q) h).trans (he s))))
    · intro j
      obtain ⟨ix,k,hk⟩ := Y.ordinary_at_identity
      obtain ⟨t,ht⟩ := ho.factors_of_part hi hs ix k ⟨q,j⟩ (hq.unique hk)
      let u : {t : A.D.ΔE × Y.I.Stable // (Y.I.productE t.1 t.2).1 = q} :=
        ⟨t,congrArg Sigma.fst ht⟩
      exact ⟨u,eq_of_heq (Sigma.mk.inj ((he u).trans ht)).2⟩

include ho hi hs in
theorem splits_iff (L : Y.atLevel.LowerFamilies) (q : A.ζ.Part S)
    (hq : A.ζ.IsUnipotentPart S q) (e : Option Y.C.proper.reps.Index)
    (d : ↥(Y.sourceCase L e).D.Δ) :
    Y.Splits L q e d ↔ ∃ δ, Y.sourceImage L e d = some δ ∧ δ.1 = q := by
  constructor
  · rintro ⟨x,k,he,hp⟩
    exact ⟨_,he,hp⟩
  · rintro ⟨δ,he,hp⟩
    obtain ⟨ix,k,hk⟩ := Y.ordinary_at_identity
    obtain ⟨⟨x,t⟩,ht⟩ := ho.factors_of_part hi hs ix k δ (hp.trans (hq.unique hk))
    exact ⟨x,t,he.trans (congrArg some ht.symm),(congrArg Sigma.fst ht).trans hp⟩

end OrdinaryProducts

end Langlands.Stabilization.Geometric.CoefficientCase.Enlargement
