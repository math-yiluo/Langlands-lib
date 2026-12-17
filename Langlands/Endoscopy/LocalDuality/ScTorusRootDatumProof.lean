import Langlands.Endoscopy.LocalDuality.ScTorusRootDatum
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Reductive.SplitSemisimpleRootSpanNecessity
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Proof of the Galois root datum of the simply connected preimage torus -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Roots spanning a subgroup of finite index have no common nonzero zero on the coweights. -/
theorem RootDatum.eq_zero_of_root_pairing_eq_zero {ι M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (P : RootDatum ι M N) (hfin : Finite (M ⧸ P.rootSpan ℤ)) (ν : N)
    (hν : ∀ i, P.toLinearMap (P.root i) ν = 0) : ν = 0 := by
  have hspan : ∀ x ∈ P.rootSpan ℤ, P.toLinearMap x ν = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hν i
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul c y _ hy => simp [hy]
  have hall : ∀ χ : M, P.toLinearMap χ ν = 0 := by
    intro χ
    have hmem : (Nat.card (M ⧸ P.rootSpan ℤ)) • χ ∈ P.rootSpan ℤ := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact card_nsmul_eq_zero'
    have h := hspan _ hmem
    rw [map_nsmul, LinearMap.smul_apply, smul_eq_zero] at h
    rcases h with h | h
    · exact absurd h Nat.card_pos.ne'
    · exact h
  apply P.flip.toLinearMap.toPerfPair.injective
  ext χ
  simpa using hall χ

/-- The Galois root datum of the simply connected preimage torus. -/
theorem scTorusRootDatum : ScTorusRootDatumStatement.{u} := by
  intro F K _ _ _ _ G _ a
  have hsc : IsSimplyConnected a.cover := a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hCred : IsConnectedReductive a.cover := hsc.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hCred.smooth
  have : IsAffineHom a.cover.X.hom := hCred.isAffineHom
  have hscK := isSimplyConnectedFieldExtension F K a.cover hsc
  have hsemiK : IsSemisimple ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover) :=
    hscK.isSemisimple
  have hCK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover) :=
    hsemiK.isConnectedReductive
  have hAff : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover).X.hom :=
    hCK.isAffineHom
  have hmax : IsMaximalTorus a.scInclusion := a.scInclusion_isMaximalTorus
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) :=
    (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hmax.1 hmax.2.1).mp hmax
  have hsplit : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus).toGrp :=
    isSplitTorus_baseChange_of_isSepClosure a.scTorus hmax.1
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K _ hCK _ hsplit _ hiK
  refine ⟨hAff, J, hJ, P, hP, hred, ?_, ?_⟩
  · exact RootDatum.eq_zero_of_root_pairing_eq_zero P
      (hsemiK.finite_quotient_rootSpan hsplit hiK.2.1 hP)
  · let ρ := IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K a.scInclusion hsplit
      hiK.2.1 hP
    refine ⟨ρ, ?_, fun σ ν => rfl⟩
    obtain ⟨L, hLfin, hL⟩ := torusLatticeGaloisContinuity F K a.scTorus hsplit
    have := hLfin
    refine Subgroup.isOpen_mono (fun σ hσ => ?_) L.fixingSubgroup_isOpen
    have hfix : ∀ x ∈ L, σ⁻¹ x = x := by
      intro x hx
      have h := (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ x hx
      calc σ⁻¹ x = σ⁻¹ (σ x) := by rw [h]
        _ = x := by simp
    have hσ' := (hL σ⁻¹ hfix).2
    rw [MonoidHom.mem_ker]
    apply RootPairing.Equiv.coweightHom_injective P
    rw [map_one]
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro ν
    change cocharacterLattice.galoisRepresentation F K a.scTorus σ⁻¹ ν = ν
    rw [hσ']
    rfl

end Langlands.Endoscopy.LocalDuality
