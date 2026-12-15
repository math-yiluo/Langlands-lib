import Langlands.Covering.KazhdanPatterson.KPCellCentralEigenvector
import Langlands.Covering.KazhdanPatterson.KPCellLattice
import Langlands.Covering.KazhdanPatterson.KPTorusModel
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionProof
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors

/-! # Inducing data from a covered regular-cell exponent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField HarmonicAnalysis ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_nonarchimedean LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 1200000 in
private theorem normalized_constituent {G : Type} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] (T : Triple G)
    [Finite (T.M ⧸ Subgroup.center T.M)] (A : Langlands.SmoothRep.{0,0,0} ℂ G)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (x : Jacquet.Coinvariants A.representation T.U) (hx : x ≠ 0)
    (hk : x ∈ fixedVectors (Jacquet.action A.representation T.U T.M T.normalizes)
      (K.toSubgroup.comap T.M.subtype)) (χ : Subgroup.center T.M → ℂ)
    (he : ∀ u : Subgroup.center T.M, Jacquet.action A.representation T.U T.M T.normalizes u.val x =
      χ u • x) :
    let J := (trivialRadicalCharacter T).normalizedLocalizationFunctor.obj A
    ∃ Q : Langlands.SmoothRep.{0,0,0} ℂ T.M, Q.IsIrreducible ∧ Q.IsSubrepresentation J ∧
      fixedVectors Q.representation (K.toSubgroup.comap T.M.subtype) ≠ ⊥ ∧
      ∀ (u : Subgroup.center T.M) (y : Q), Q.representation u.val y =
        ((T.inverseHalfModulus u.val : ℂ) * χ u) • y := by
  let J := (trivialRadicalCharacter T).normalizedLocalizationFunctor.obj A
  let e := (Jacquet.Localization.trivialEquiv A.representation T.U T.M T.normalizes).symm
  have ha (m : T.M) : J.representation m (e x) =
      (T.inverseHalfModulus m : ℂ) • e (Jacquet.action A.representation T.U T.M T.normalizes m x) := by
    exact congrArg ((T.inverseHalfModulus m : ℂ) • ·)
      (LinearMap.congr_fun (e.isIntertwining' m) x).symm
  apply exists_kpIrreducibleFixed _ J (fun u => (T.inverseHalfModulus u.val : ℂ) * χ u) (e x)
    (e.toLinearEquiv.map_ne_zero_iff.mpr hx)
  · intro k
    change J.representation k.val (e x) = e x
    have hδ := halfModulus_eq_one_of_mem_compactOpen (T := T) (m := k.val) K hK k.property
    rw [ha, T.inverseHalfModulus_eq_inv, MonoidHom.inv_apply, hδ, inv_one, Units.val_one, one_smul,
      show Jacquet.action A.representation T.U T.M T.normalizes k.val x = x from hk k]
  · intro u
    rw [ha, he, map_smul, smul_smul]
    rfl

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
local notation "B" => singletons (r+1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => kpParabolicTriple σ D hn B
local notation "M" => leviPreimage B σ

/-- The integral level on the covered diagonal torus cut out by the regular cell. -/
def kpCoveredCellLevel : Subgroup M := (D.liftSubgroup I).comap (M).subtype

/-- The central power lift of the diagonal with `ϖ` in a single coordinate. -/
def kpCellCoordinate (ϖ : Fˣ) (i : Fin (r+1)) : Subgroup.center M :=
  kpCoveredCellDiagonal σ (uniformizerDiagonal ϖ (Pi.single i 1))

private theorem scale_eq (a : Fin (r+1) → Fˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.locallyCompactSpace
    ((kpDiagonalHalfModulus F (a ^ n))⁻¹ : ℝ) =
      ((T).inverseHalfModulus (kpCoveredCellDiagonal σ a).val : ℂ) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.locallyCompactSpace
  have hp : projection σ (kpCoveredCellDiagonal σ a).val.val =
      (B).leviEmbedding F (singletonLevi F (a ^ n)) := by
    change projection σ (kpNthPowerLift σ n _) = _
    rw [projection_kpNthPowerLift, leviEmbedding_singletonLevi_eq_diagonalUnits, map_pow]
  erw [kpDiagonalHalfModulus_eq_sqrt_leviModulus, Complex.ofReal_inv,
    (T).inverseHalfModulus_apply, kpParabolicTriple_modulus B σ D hn _ _ hp]

set_option maxHeartbeats 2400000 in
/-- A covered cell exponent gives an irreducible genuine subrepresentation of
the normalized Borel Jacquet module, with integral fixed vectors and prescribed
central action on each lifted coordinate. -/
theorem exists_kpCoveredCellInducing (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (z : Fin (r+1) → ℂˣ) :
    letI := D.topology
    ∀ (hX : X.obj.IsAdmissible), z ∈ kpCoveredCellExponents σ D hn ho hD hnp hϖ X.obj.representation hX →
    ∃ τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε B,
      τ.obj.IsIrreducible ∧ τ.obj.IsSubrepresentation ((kpNormalizedJacquet σ D hn ε B).obj X).obj ∧
      fixedVectors τ.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥ ∧
      ∀ i (y : τ.obj), τ.obj.representation (kpCellCoordinate σ ϖ i).val y = (z i : ℂ) • y := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  let _ := D.nonarchimedeanGroup
  intro hX hz
  let A := X.obj
  let K := D.liftOpenSubgroup I
  have hK := D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F)
  let ρ := Jacquet.action A.representation (T).U (T).M (T).normalizes
  let U := K.toSubgroup.comap (T).M.subtype
  let w : StrictWeight (r+1) := ⟨fun i => -(i.val : ℤ), fun _ _ h =>
    neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩
  have : FiniteDimensional ℂ (fixedVectors ρ U) :=
    finiteDimensional_fixedVectors_action_of_iwahoriContraction A.representation hX.1 hK
      (kpCoveredRegularCell_contraction σ D hn hD hnp (kpCell_strict hϖ w)) (T).normalizes (hX.2 K)
  let L := kpCellLattice A.representation (T).normalizes K.toSubgroup (kpCoveredCellTorus σ ho) n ϖ
  let a := fun i : Fin (r+1) => (((kpDiagonalHalfModulus F
    (uniformizerDiagonal ϖ (Pi.single i 1) ^ n))⁻¹ : ℝ) : ℂ)
  obtain ⟨x, χ, hx, hk, he, hz'⟩ := exists_kpCentralEigenvector ρ U L (kpCellCoordinate σ ϖ) a
    (fun _ => rfl) z hz
  have : Finite ((T).M ⧸ Subgroup.center (T).M) := finite_quotient_center_leviPreimage_singletons σ hn
  obtain ⟨Q, hQ, ⟨j, hj⟩, hfix, hact⟩ := normalized_constituent T A K hK x hx hk χ he
  let J := (kpNormalizedJacquet σ D hn ε B).obj X
  have hg := GenuineSmoothRep.property_of_injective (leviCoefficientInclusion σ B) ε j hj J.property
  refine ⟨⟨Q, hg⟩, hQ, ⟨j, hj⟩, hfix, fun i y => ?_⟩
  have hs : a i = ((T).inverseHalfModulus (kpCellCoordinate σ ϖ i).val : ℂ) :=
    scale_eq σ D hn (uniformizerDiagonal ϖ (Pi.single i 1))
  exact (hact (kpCellCoordinate σ ϖ i) y).trans (by rw [← hs, hz'])

set_option maxHeartbeats 2000000 in
/-- An irreducible genuine representation with a covered cell exponent embeds in
a principal series whose inducing torus data realize that exponent. -/
theorem exists_kpCoveredCellEmbedding (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (z : Fin (r+1) → ℂˣ) :
    letI := D.topology
    ∀ (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
    z ∈ kpCoveredCellExponents σ D hn ho hD hnp hϖ X.obj.representation hX →
    ∃ P : KPPrincipalSeriesCharacter σ D ε, X.obj.IsSubrepresentation (P.principalSeries hn).obj ∧
      fixedVectors P.torusRepresentation.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥ ∧
      ∀ i, P.centralCharacter (kpCellCoordinate σ ϖ i) = z i := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.locallyCompactSpace
  let _ := D.nonarchimedeanGroup
  intro hX hi hz
  obtain ⟨τ, hτ, ⟨j, hj⟩, hk, hact⟩ := exists_kpCoveredCellInducing σ D hn ho hD hnp hϖ X z hX hz
  obtain ⟨P, ⟨e⟩⟩ := exists_kpTorusModel σ D hn τ hτ
  have hsub : P.torusRepresentation.obj.IsSubrepresentation ((kpNormalizedJacquet σ D hn ε B).obj X).obj :=
    ⟨SmoothRep.ofHom ((SmoothRep.hom j).comp e.symm.toIntertwiningMap), hj.comp e.symm.injective⟩
  obtain ⟨f, hf⟩ := (kpPrincipalBorelAdjunction F (r+1) n σ D hn ε P X.obj hX).mp hsub
  have : X.obj.representation.IsIrreducible := hi
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom f)).resolve_right
    (fun h => hf (SmoothRep.hom_ext' h))
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hev := e.toLinearEquiv.map_ne_zero_iff.mpr hv0
  refine ⟨P, ⟨f, hinj⟩, (Submodule.ne_bot_iff _).mpr ⟨e v, ?_, hev⟩, fun i => ?_⟩
  · exact (fixedVectorsEquiv e (kpCoveredCellLevel σ D) ⟨v, hv⟩).property
  · apply Units.ext
    apply smul_left_injective ℂ hev
    let u := kpCellCoordinate σ ϖ i
    have hc : P.torusRepresentation.obj.representation u.val (e v) =
        (P.centralCharacter u : ℂ) • e v :=
      smoothInduced_lagrangian_apply_of_mem_center (isLagrangian_of_isMaximalCommutative σ P.maximal)
        P.character u.property (e v)
    exact hc.symm.trans ((LinearMap.congr_fun (e.isIntertwining' u.val) v).symm.trans
      ((congrArg e (hact i v)).trans (map_smul e _ _)))

end Langlands.KazhdanPatterson
