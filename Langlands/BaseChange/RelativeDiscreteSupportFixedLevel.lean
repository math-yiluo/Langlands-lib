import Langlands.BaseChange.RelativeCuspidalFixedLevel
import Langlands.BaseChange.SigmaDiscreteSupportTwistCover
import Langlands.BaseChange.TwistedCharacter.LeviExactSupportTwistFiniteness
import Langlands.Representation.Classification.SegmentUniverseLift

/-! # Fixed-level orbit finiteness for one cuspidal refinement -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Classification CuspidalSupport PadicField.TopologicalData
open WeylBranchPieces (IsSubquotient)

universe u v z

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000 in
/-- Compute the supports of the constituents in the carrier universe used by
the classification, using the lifted supercuspidal inducing factors. -/
theorem normalizedBlockProducts_liftedBlockSupports
    (C : letI := T.topology
      ∀ i j, SupercuspidalRep.{v,z} (F := E.Carrier) (n := (S i).size j)) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∀ (A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier)),
      (∀ i, (A i).IsIrreducible) →
      IsSubquotient (FiniteTensor.external fun i =>
        ((T.normalizedProductInductionFunctor (S i)).obj (fun j => (C i j).obj)).representation)
        (FiniteTensor.external fun i => (A i).representation) →
      ∀ i, T.IsSupercuspidalSupport (A i).universeLift.{v}
        (fineBlockSupport T (S i) (fun j => SupercuspidalRep.universeLift (C i j))) := by
  let := T.topology
  intro A hA h i
  let J (k : Fin B.length) :=
    (T.normalizedProductInductionFunctor (S k)).obj (fun j => (C k j).obj)
  have hi : IsSubquotient (J i).representation (A i).representation :=
    FiniteTensor.isSubquotient_factor_of_external _ _ hA h i
  let e := T.normalizedProductInducedEquiv (S i) (fun j => SupercuspidalRep.universeLiftEquiv (C i j))
  refine ⟨(S i).length, _, rfl, (S i).sum_eq, fun j => SupercuspidalRep.universeLift (C i j),
    fun _ => rfl, (SmoothRep.isIrreducible_universeLift_iff (A i)).mpr (hA i), ?_⟩
  exact SmoothRep.isSubquotient_iff_representation.mpr
    (IsSubquotient.of_equiv_left e.symm (hi.of_equiv_right (A i).universeLiftEquiv.{v}))

private theorem twistOf_of_common_base {G : Type v} [Group G] [TopologicalSpace G]
    (θ : G ≃* G) {X : Type (max v z)} [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G X} {V W : Type z} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {P : Representation ℂ G V} {Q : Representation ℂ G W}
    (hP : IsUnramifiedTwistOf θ ρ P) (hQ : IsUnramifiedTwistOf θ ρ Q) :
    IsUnramifiedTwistOf θ P Q := by
  obtain ⟨χ, hχ, hiχ, ⟨eP⟩⟩ := hP
  obtain ⟨ψ, hψ, hiψ, ⟨eQ⟩⟩ := hQ
  let η := ψ * χ⁻¹
  have hη : ∀ g, η (θ g) = η g := fun g => by
    simp only [η, MonoidHom.mul_apply, MonoidHom.inv_apply, hiψ, hiχ]
  have e := twistEquiv η eP.symm
  have hcancel : η * χ = ψ := by
    apply MonoidHom.ext
    intro g
    change (ψ g * (χ g)⁻¹) * χ g = ψ g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [twist_twist, hcancel] at e
  exact ⟨η, hψ.mul hχ.inv, hη, ⟨eQ.trans e⟩⟩

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F E.Carrier]
  (σ : E.Carrier ≃ₐ[F] E.Carrier)

/-- At a compact open level, constituents sharing a cuspidal induction from
this refinement with a product whose block supports admit essentially
σ-discrete representatives lie in finitely many invariant unramified twist
orbits. -/
def RelativeDiscreteSupportFixedLevelStatement
    {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData) {n : ℕ} (B : BlockShape n)
    (S : BlockRefinement B) {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := T.leviTopologicalGroup B
  [IsModuleTopology F E.Carrier] →
  ∀ (l : ℕ), IsCyclicAlgebra σ l → 0 < n →
    ∀ (K : OpenSubgroup (B.Levi E.Carrier)), IsCompact (K : Set (B.Levi E.Carrier)) →
      ∃ U : Finset (IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E.Carrier)),
        (∀ R ∈ U, fixedVectors R.obj.representation K.toSubgroup ≠ ⊥ ∧
          IsLeviSigmaStable σ B R.obj.representation) ∧
        ∀ (P : IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E.Carrier)),
          fixedVectors P.obj.representation K.toSubgroup ≠ ⊥ →
          IsLeviSigmaStable σ B P.obj.representation →
          ∀ (X : Type z) [AddCommGroup X] [Module ℂ X]
            (ξ : Representation ℂ ((B.flatten S).Levi E.Carrier) X),
            ξ.IsIrreducible → IsLeviCuspidal (B.flatten S) ξ →
            let I := Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
              (ξ.comp (relProjection E.Carrier B (B.flatten S)))
            IsSubquotient I P.obj.representation →
            ∀ (D : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier)),
              (∀ i, (D i).IsIrreducible) →
              IsSubquotient I (FiniteTensor.external fun i => (D i).representation) →
              (∀ (s : Fin B.length → Multiset (CuspidalDatum.{max v z,v} T)),
                (∀ i, T.IsSupercuspidalSupport (D i).universeLift.{v} (s i)) →
                ∀ i, ∃ Q : SmoothRep.{0,v,max v z} ℂ (GeneralLinear (B.size i) E.Carrier),
                  T.IsSupercuspidalSupport Q (s i) ∧
                    ∃ χ : GeneralLinear (B.size i) E.Carrier →* ℂˣ,
                      IsUnramifiedCharacter χ ∧ (∀ g, χ (entrywiseAut σ (B.size i) g) = χ g) ∧
                        IsSigmaDiscreteSeries σ (B.size i) (twist χ Q.representation)) →
              ∃ R ∈ U, IsUnramifiedTwistOf (leviAut σ B) R.obj.representation P.obj.representation

set_option maxHeartbeats 2000000 in
theorem relativeDiscreteSupportFixedLevel :
    RelativeDiscreteSupportFixedLevelStatement.{u,v,z} T B S σ := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  intro hModule l hE hn K hK
  let := hModule
  obtain ⟨J, hJ, hdetect⟩ := relativeCuspidalFixedLevel.{v,z,z} T B S hn K hK
  choose U hRank hSupport using fun i =>
    sigmaDiscreteSupportTwistCover.{u,v,z} T σ (S i) l hE (B.positive i) (J i) (hJ i)
  let Index := ∀ i, U i
  let s (a : Index) (i : Fin B.length) := (a i).val
  choose cover hGood hCover using fun a : Index =>
    leviExactSupportTwistFiniteness.{u,v,max v z} T σ B hModule (s a)
      (fun i => hRank i (s a i) (a i).property)
  let R := Finset.univ.biUnion cover
  let θ := leviAut σ B
  let Small := IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E.Carrier)
  let Occupied := {b : R // ∃ P : Small, fixedVectors P.obj.representation K.toSubgroup ≠ ⊥ ∧
    IsLeviSigmaStable σ B P.obj.representation ∧
    IsUnramifiedTwistOf θ b.val.representation P.obj.representation}
  let representative (a : Occupied) : Small := a.property.choose
  refine ⟨Finset.univ.image representative, ?_, ?_⟩
  · intro P hP
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨a.property.choose_spec.1, a.property.choose_spec.2.1⟩
  · intro P hP hσ X _ _ ξ hξ hc I hsub D hDi hD hEssential
    obtain ⟨C, hC, ⟨e⟩⟩ := hdetect X ξ hξ hc P.obj P.obj.representation P.obj.isSmooth hsub hP
    let support (i : Fin B.length) : Multiset (CuspidalDatum.{max v z,v} T) :=
      fineBlockSupport T (S i) (fun j => SupercuspidalRep.universeLift (C i j))
    have hDsupport : ∀ i, T.IsSupercuspidalSupport (D i).universeLift.{v} (support i) :=
      normalizedBlockProducts_liftedBlockSupports T B S C D hDi
        (IsSubquotient.of_equiv_left e.symm hD)
    choose Q hQ hQdis using hEssential support hDsupport
    have hClift (i : Fin B.length) (j : Fin (S i).length) :=
      (fixedVectors_ne_bot_iff_of_equiv
        (SupercuspidalRep.universeLiftEquiv (C i j)) (J i j).toSubgroup).mp (hC i j)
    choose t ht c hc' using fun i =>
      hSupport i (fun j => SupercuspidalRep.universeLift (C i j)) (hClift i) (Q i) (hQ i) (hQdis i)
    let a : Index := fun i => ⟨t i, ht i⟩
    obtain ⟨A, hA, ⟨eA⟩⟩ :=
      exists_sigmaStable_leviBlockFactors T σ B hn P.obj P.property.2 P.property.1 hσ
    have hAsupport : ∀ i, T.IsSupercuspidalSupport (A i).universeLift.{v} (support i) :=
      normalizedBlockProducts_liftedBlockSupports T B S C A (fun i => (hA i).2.1)
        ((IsSubquotient.of_equiv_left e.symm hsub).of_equiv_right eA)
    let A' (i : Fin B.length) := (A i).universeLift.{v}
    let e' := (P.obj.universeLiftEquiv.{v}).symm.trans
      (eA.trans (FiniteTensorFiltration.externalCongr (fun i => (A i).universeLiftEquiv.{v})))
    have hSelect : leviSupportTwistSelection T σ B (s a)
        (P.obj.universeLift.{v}) (P.obj.universeLift.{v}).representation := by
      refine ⟨A', fun i => ⟨?_, ?_, ?_, ?_⟩, ⟨e'⟩⟩
      · exact (SmoothRep.isAdmissible_universeLift_iff (A i)).mpr (hA i).1
      · exact (SmoothRep.isIrreducible_universeLift_iff (A i)).mpr (hA i).2.1
      · obtain ⟨Bσ⟩ := (hA i).2.2
        let f := (A i).universeLiftEquiv.{v}
        exact ⟨f.symm.trans (Bσ.trans (FiniteTensorFiltration.compCongr f _))⟩
      · exact (supportTwistSelection_iff T (B.positive i) (s a i) (support i)
          (A' i) ((SmoothRep.isIrreducible_universeLift_iff (A i)).mpr (hA i).2.1)
          (hAsupport i) (A' i).representation (Representation.Equiv.refl _)).mpr ⟨c i, hc' i⟩
    obtain ⟨b, hb, ⟨ψ, hψ, hiψ, ⟨eb⟩⟩⟩ :=
      hCover a (P.obj.universeLift.{v}) (P.obj.universeLift.{v}).representation hSelect
    have hbR : b ∈ R := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hb⟩
    have hTw : IsUnramifiedTwistOf θ b.representation P.obj.representation :=
      ⟨ψ, hψ, hiψ, ⟨(P.obj.universeLiftEquiv.{v}).trans eb⟩⟩
    let j : Occupied := ⟨⟨b, hbR⟩, P, hP, hσ, hTw⟩
    exact ⟨representative j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      twistOf_of_common_base θ j.property.choose_spec.2.2 hTw⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
