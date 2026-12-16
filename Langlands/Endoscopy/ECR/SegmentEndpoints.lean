import Langlands.Endoscopy.ECR.SegmentNonvanishing
import Langlands.Representation.Smooth.Factorization.TwoFactorUniquenessProof

/-! # Selecting both cuspidal endpoints of a segment -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear OrdinarySelection MixedProductTensor BaseChange
open scoped TensorProduct
universe u v w r s

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {n d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

local notation "𝒟" => ({} : E.TopologicalData)

/-- An actual realization of a cuspidal datum on a given representation, allowing
both a change of carrier universe and an equality of ranks. -/
structure CuspidalRealization (C : (𝒟).CuspidalDatum.{w,v}) {V : Type r}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E.Carrier) V) where
  model : SupercuspidalRep.{v,w} (F := E.Carrier) (n := C.rank)
  represents : C.IsRepresentedBy model
  rank : C.rank = n
  equiv : ((𝒟).castRank rank model.obj).representation.Equiv ρ

section Realization
variable {C : ({} : E.TopologicalData).CuspidalDatum.{w,v}}
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear n E.Carrier) V}
    {π : Representation ℂ (GeneralLinear n E.Carrier) W}

def CuspidalRealization.transport (X : CuspidalRealization C ρ) (e : ρ.Equiv π) :
    CuspidalRealization C π := ⟨X.model,X.represents,X.rank,X.equiv.trans e⟩

theorem CuspidalRealization.unique (X : CuspidalRealization C ρ) (Y : CuspidalRealization C π) :
    Nonempty (ρ.Equiv π) := by
  obtain ⟨A,hA,rfl,e⟩ := X
  obtain ⟨B,hB,_,f⟩ := Y
  obtain ⟨i⟩ := (SupercuspidalRep.isoClass_eq_iff A B).mp (hA.trans hB.symm)
  let j := (supercuspidalProperty (F := E.Carrier) (n := C.rank)).ι.mapIso i
  exact ⟨(e.symm.trans (SmoothRep.equivOfIso j)).trans f⟩

end Realization

theorem SegmentModel.singleton {A : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)}
    (J : SegmentModel.{v,w} 𝒟 A) (h : J.seg.length = 1) :
    Nonempty (CuspidalRealization J.seg.base A.representation) := by
  obtain ⟨Δ,rfl,hq⟩ := J
  obtain ⟨B,hB,he⟩ := hq.exists_equiv_castRank_of_length_one 𝒟 h
  have hr : Δ.rank = Δ.degree := by
    change Δ.length = 1 at h
    rw [PadicField.TopologicalData.Segment.degree,h,one_mul]
  exact ⟨B,hB,hr,(he hr).some⟩

variable {hd : 0 < d} {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    {J : SegmentModel.{v,w} ({} : E.TopologicalData) U} (P : SegmentPieces hd J)

theorem SegmentModel.pieces_of_rank (J : SegmentModel.{v,w} 𝒟 U) (hd : 0 < d)
    (h : J.seg.rank = d) : Nonempty (SegmentPieces hd J) := by
  have hm : J.seg.rank ∣ m := by
    have hdv : J.seg.rank ∣ d := by rw [h]
    have ht : J.seg.rank ∣ d + m + d := ⟨J.seg.length, J.degree.symm.trans (Nat.mul_comm _ _)⟩
    exact (Nat.dvd_add_iff_right hdv).mpr ((Nat.dvd_add_iff_left hdv).mpr ht)
  have hn := (J.symmetric_nontrivial_iff hd).mpr ⟨by rw [h],hm⟩
  exact (J.pieces hd).resolve_left (not_subsingleton_iff_nontrivial.mpr hn)

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible)

/-- The left test is the last member and the right test is the first member. -/
def Endpoints (Δ : (𝒟).Segment.{w,v}) : Prop :=
  Nonempty (CuspidalRealization Δ.last τ) ∧
  Nonempty (CuspidalRealization Δ.base (conjugateDual σ τ))

local notation "Ω" => external τ (conjugateDual σ τ)

include hσ hc hs hi in
private theorem individual (h : Nonempty ((Ω).Equiv P.toPair.outer.obj.representation)) :
    Nonempty (τ.Equiv P.high.obj.representation) ∧
      Nonempty (Representation.Equiv (conjugateDual σ τ) P.low.obj.representation) := by
  let a := glTwistContinuous σ d hσ hc
  let e := pinnedDualEquiv σ hσ τ hd hs.1 hi
  have ha := isAdmissible_of_equiv e (isAdmissible_comp_continuousMulEquiv τ a hs.1)
  have hj := CyclicExtraction.irreducible_of_equiv e
    ((isIrreducible_comp_continuousMulEquiv_iff τ a).mpr hi)
  exact admissibleProductFactorUniqueness _ _ _ _ _ _ τ (conjugateDual σ τ)
    P.high.obj.representation P.low.obj.representation hs.1 hi ha hj
    P.high.property.2 P.high.property.1 P.low.property.2 P.low.property.1 h

private theorem ends (hq : P.q = 1) :
    Nonempty (CuspidalRealization J.seg.last P.high.obj.representation) ∧
    Nonempty (CuspidalRealization J.seg.base P.low.obj.representation) := by
  have h : P.upper.seg.base = J.seg.last := by
    rw [P.upperBase,PadicField.TopologicalData.Segment.last,← P.total,hq,Nat.add_sub_cancel]
  rw [← h,← P.lowerBase]
  exact ⟨P.upper.singleton (P.upperLength.trans hq),P.lower.singleton (P.lowerLength.trans hq)⟩

include hσ hc hs hi in
theorem SegmentPieces.outer_iff : Nonempty ((Ω).Equiv P.toPair.outer.obj.representation) ↔
    Endpoints (E := E) σ τ J.seg := by
  constructor
  · intro h
    obtain ⟨⟨e⟩,⟨f⟩⟩ := individual P σ hσ hc τ hs hi h
    have hq := P.upperLength.symm.trans (P.upper.supercuspidal_iff.mp (isSupercuspidal_of_equiv e hs))
    obtain ⟨⟨X⟩,⟨Y⟩⟩ := ends P hq
    exact ⟨⟨X.transport e.symm⟩,⟨Y.transport f.symm⟩⟩
  · rintro ⟨⟨X⟩,⟨Y⟩⟩
    have hq : P.q = 1 := Nat.eq_of_mul_eq_mul_left J.seg.rank_pos
      (P.outerRank.symm.trans (Y.rank.symm.trans (Nat.mul_one _).symm))
    obtain ⟨⟨A⟩,⟨B⟩⟩ := ends P hq
    obtain ⟨e⟩ := X.unique A
    obtain ⟨f⟩ := Y.unique B
    refine ⟨Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv) ?_⟩
    intro g
    apply TensorProduct.ext'
    intro x y
    change e (τ g.1 x) ⊗ₜ[ℂ] f (conjugateDual σ τ g.2 y) =
      P.high.obj.representation g.1 (e x) ⊗ₜ[ℂ] P.low.obj.representation g.2 (f y)
    exact congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (e.toIntertwiningMap.isIntertwining _ _ g.1 x)
      (f.toIntertwiningMap.isIntertwining _ _ g.2 y)

end Langlands.Endoscopy.ECR.SymmetricBlocks
