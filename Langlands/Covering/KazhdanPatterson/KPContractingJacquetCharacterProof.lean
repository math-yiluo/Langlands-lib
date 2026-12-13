import Langlands.Covering.KazhdanPatterson.KPContractingJacquetCharacterStatement
import Langlands.Covering.KazhdanPatterson.ContractingBlocks
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof
import Langlands.Representation.Jacquet.NormalizedJacquetCharacter
import Langlands.Representation.Aubert.GeneralLinearLocalFieldModulusProof
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Character comparison on contracting block translates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open JacquetLanglands Filter
open scoped NNReal

attribute [local instance] trivialCoefficientAction

namespace BlockProjection

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {B : BlockShape r}

set_option maxHeartbeats 800000 in
private theorem linear (hB : 0 < B.length) (a : Fin B.length → Fˣ)
    (ha : StrictMono fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F))
    (x : B.Levi F) :
    let z : B.Levi F := fun i => scalar (a i)
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    let _ := LocalFieldTopology.t2Space F
    let _ := LocalFieldTopology.generalLinear_t2Space F r
    let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    (let _ : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_t2Space F _
     let _ : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_locallyCompactSpace F _
     let _ : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_totallyDisconnectedSpace F _
     ∀ (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (hπ : IsAdmissible π.representation),
       let ρ : Representation ℂ (B.Levi F) (B.JacquetModule π.representation) :=
         T.normalizedJacquet B π.representation
       ∀ hJ : IsAdmissible ρ, ∀ᶠ j : ℕ in atTop, ∀ b d : ℂ,
         HasCharacterValue π.representation hπ (B.leviEmbedding F (z ^ j * x)) b →
         HasCharacterValue ρ hJ (z ^ j * x) d →
         b = (T.leviHalfModulus B (z ^ j * x) : ℂ) * d) := by
  intro z T _ _ _ _ _ _ _ π hπ ρ hJ
  let := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := (B.isClosed_leviSubgroup F).locallyCompactSpace
  let P : BlockProjection F B (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.oppositeUnipotentSubgroup F) := {
    q := MonoidHom.id _
    cont := continuous_id
    middle := fun _ h => h
    upper := ContinuousMulEquiv.refl _
    lower := ContinuousMulEquiv.refl _
    up := fun _ => rfl
    low := fun _ => rfl }
  obtain ⟨ht, hb⟩ := linear_basis hB a ha
  let δ : B.Levi F →* ℝ≥0ˣ := T.leviModulus B
  have hδ : IsOpen (δ.ker : Set (B.Levi F)) := T.isOpen_ker_leviModulus B
  have hA := B.isAdmissible_action_of_normalizedJacquetOf (F := F) δ
    hδ π.representation hJ
  filter_upwards [P.eventually_character (B.leviSubgroup_le_normalizer_unipotentSubgroup F)
    (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F) (B.isClosed_unipotentSubgroup F)
    (B.isClosed_oppositeUnipotentSubgroup F) (B.isClosed_leviSubgroup F) ht hb a ha x
    π.representation hπ hA] with j hj
  intro b d hb hd
  let m := z ^ j * x
  have h₁ := hj (B.leviEquivContinuous F m) rfl b hb
  have h₂ := B.hasCharacterValue_action_of_normalizedJacquetOf (F := F) δ
    hδ π.representation hJ hA m hd
  exact h₁.unique h₂

variable {n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private def cover (B : BlockShape r) :
    letI := D.topology
    BlockProjection F B (kpParabolicTriple σ D hn B).U (leviPreimage B σ)
      (kpOppositeParabolicTriple σ D hn B).U := by
  let := D.topology
  let := LocalFieldTopology.t2Space F
  let q := projection σ
  let hq := projection_surjective σ
  let hc := σ.ker_projection_le_center
  let hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn q hq hc hk).default
  let sb := (oppositeBlockUnipotentSplitting B n hn hq hc hk).default
  let e := (blockParabolicTriple B).radicalLiftContinuousEquiv q s.val s.property
    D.continuous_projection (continuous_blockUnipotentSplitting n hn D hq hc hk B)
  let f := (oppositeBlockParabolicTriple B).radicalLiftContinuousEquiv q sb.val sb.property
    D.continuous_projection (continuous_oppositeBlockUnipotentSplitting B n hn hq hc hk D)
  exact ⟨q, D.continuous_projection, fun _ h => h, e.symm, f.symm,
    fun x => (s.property (e.symm x)).symm.trans (congrArg (fun u => q u.val) (e.apply_symm_apply x)),
    fun x => (sb.property (f.symm x)).symm.trans (congrArg (fun u => q u.val) (f.apply_symm_apply x))⟩

section Transport

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (C : ClosedSemidirect.Triple G) {O : Subgroup G}
  (P : BlockProjection F B C.U C.M O)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
private theorem modulus (m : C.M) (y : B.Levi F) (hy : P.q m.val = B.leviEmbedding F y) :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    C.modulus m = T.leviModulus B y := by
  intro T
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let U := B.unipotentSubgroup F
  let M := B.leviSubgroup F
  let hU := B.isClosed_unipotentSubgroup F
  let hM := B.leviSubgroup_le_normalizer_unipotentSubgroup F
  let b := B.leviEquiv F y
  have hcompat := Parabolic.localFieldGeneralLinearModulusCompatibility F
    (LocalFieldData.ofInstances F) r B
  have hval := congrArg (fun δ : B.parabolic F →* ℝ≥0ˣ => δ (B.leviAsParabolic F b)) hcompat
  change HaarModulus.closedRestrictCharacter U hU M hM b =
    T.leviModulus B (B.leviProjection F (B.leviInParabolic F y)) at hval
  rw [B.leviProjection_section] at hval
  refine Eq.trans ?_ hval
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : LocallyCompactSpace C.U := C.closed_U.locallyCompactSpace
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace C.U := borel C.U
  let : BorelSpace C.U := ⟨rfl⟩
  apply Units.ext
  let e := P.upper
  let φ := HaarModulus.normalizerConj U (Subgroup.inclusion hM b)
  let ψ := HaarModulus.normalizerConj C.U (Subgroup.inclusion C.normalizes m)
  change MeasureTheory.mulEquivHaarChar ψ = MeasureTheory.mulEquivHaarChar φ
  have he : ψ = (e.trans φ).trans e.symm := by
    apply ContinuousMulEquiv.ext
    intro u
    apply e.injective
    change e (ψ u) = e (e.symm (φ (e u)))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [P.up]
    change P.q (m.val * u.val * m.val⁻¹) = b.val * (P.upper u).val * b.val⁻¹
    rw [map_mul, map_mul, map_inv, hy, P.up]
    rfl
  rw [he, Aubert.General.mulEquivHaarChar_trans_symm]

end Transport

section Normalization

variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (C : ClosedSemidirect.Triple G) [LocallyCompactSpace C.M]

private theorem normalize (A : SmoothRep.{0, 0, 0} ℂ G)
    (hJ : IsAdmissible (Jacquet.action A.representation C.U C.M C.normalizes))
    (m : C.M) (b : ℂ)
    (hb : HasCharacterValue (Jacquet.action A.representation C.U C.M C.normalizes) hJ m b) :
    let J := (ClosedSemidirect.trivialRadicalCharacter C).normalizedLocalizationFunctor.obj A
    ∃ h : IsAdmissible J.representation, HasCharacterValue J.representation h m
      ((C.inverseHalfModulus m : ℂ) * b) := by
  let e := Jacquet.Localization.trivialEquiv A.representation C.U C.M C.normalizes
  have hL := (isAdmissible_iff_of_equiv e).mpr hJ
  have hv := (hasCharacterValue_iff_of_equivariant _ hL _ hJ e.toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v)
    m b).mpr hb
  have ht := (isAdmissible_twist_iff C.inverseHalfModulus _ C.isOpen_ker_inverseHalfModulus).mpr hL
  exact ⟨ht, hv.twist _ C.isOpen_ker_inverseHalfModulus ht⟩

end Normalization

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
private theorem covered (a : Fin B.length → Fˣ)
    (ha : StrictMono fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F))
    (x : B.Levi F) :
    let z : B.Levi F := fun i => scalar (a i)
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    (∀ (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
        (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
        (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      letI := D.topology
      haveI := D.isTopologicalGroup
      haveI := D.t2Space
      haveI := D.locallyCompactSpace
      haveI := D.totallyDisconnectedSpace
      haveI : LocallyCompactSpace (leviPreimage B σ) :=
        ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
      ∀ (L : KPGenuineSmoothRep.{0, 0} σ D.topology ε) (hL : IsAdmissible L.obj.representation),
        let J := (kpNormalizedJacquet σ D hn ε B).obj L
        ∀ᶠ j : ℕ in atTop, ∀ (m : leviPreimage B σ),
          projection σ m.val = B.leviEmbedding F (z ^ j * x) →
          ∀ b : ℂ, HasCharacterValue L.obj.representation hL m.val b →
          ∃ hJ : IsAdmissible J.obj.representation,
            HasCharacterValue J.obj.representation hJ m
              (((T.leviHalfModulus B (z ^ j * x))⁻¹ : ℂˣ) * b : ℂ)) := by
  intro z T n _ hn σ D ε
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.topology
  let := D.nonarchimedeanGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  let C := kpParabolicTriple σ D hn B
  let O := kpOppositeParabolicTriple σ D hn B
  let : LocallyCompactSpace C.M := C.closed_M.locallyCompactSpace
  let P : BlockProjection F B C.U C.M O.U := cover σ D hn B
  intro L hL J
  obtain ⟨t, ht, hb⟩ := kpCover_hasOppositeIwahoriContractionBasis σ D hn B
  have hJ := Jacquet.isAdmissible_action_of_iwahoriContraction L.obj.representation hL
    C.U C.M O.U C.normalizes hb.hasIwahoriContractionBasis
  filter_upwards [P.eventually_character C.normalizes O.normalizes C.closed_U O.closed_U
    C.closed_M ht hb a ha x L.obj.representation hL hJ] with j hj
  intro m hm b hval
  have hv := normalize C L.obj hJ m b (hj m hm b hval)
  have he : (C.inverseHalfModulus m : ℂ) = ((T.leviHalfModulus B (z ^ j * x))⁻¹ : ℂˣ) := by
    rw [C.inverseHalfModulus_apply, Units.val_inv_eq_inv_val, T.leviHalfModulus_apply,
      modulus C P m (z ^ j * x) hm]
  rw [he] at hv
  exact hv

end BlockProjection

/-- Casselman comparison on sufficiently far scalar translates on both the
cover and the linear group. -/
theorem kpContractingJacquetCharacter : KPContractingJacquetCharacterStatement := by
  intro F _ _ _ _ _ r B hB a ha x _ z T
  exact ⟨BlockProjection.covered a ha x, BlockProjection.linear hB a ha x⟩

end Langlands.KazhdanPatterson
