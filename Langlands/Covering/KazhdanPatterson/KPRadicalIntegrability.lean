import Langlands.Covering.KazhdanPatterson.KPRadicalPairing
import Langlands.Covering.KazhdanPatterson.KPDiscriminantSchwartz
import Langlands.Covering.KazhdanPatterson.KPCoefficientDecay
import Langlands.BaseChange.SquareIntegrableCoefficientConstantTerm
import Langlands.Representation.Classification.SupercuspidalTwist

/-! # Integrability over the lifted unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.KazhdanPatterson

open Aubert.General Aubert.General.RationalPointFamily BaseChange
open Langlands.AlgebraicGeometry.PointTopology
open GroupScheme HarishChandraSchwartz JacquetLanglands
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}

set_option maxHeartbeats 2200000 in
/-- Convergence on proper standard radicals for the matrix model of the Schwartz space. -/
theorem integrable_radical_of_minorSchwartz (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    {f : GeneralLinear n F → ℂ}
    (hf : f ∈ schwartzSubmodule (minorSphericalWeight F n) (matrixHeight F n))
    (B : Langlands.GeneralLinear.BlockShape n) (hB : 1 < B.length)
    (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure] :
    Integrable (fun u : B.unipotentSubgroup F => f u.val) μU := by
  classical
  let G := GeneralLinear n F
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  have hX : IsConnectedReductive X := isConnectedReductive_generalLinear F (Fin n)
  have : IsAffineHom X.X.hom := hX.isAffineHom
  have : Smooth X.X.hom := hX.smooth
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
  let i : S.toGrp ⟶ X := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  have hi : IsMaximalSplitTorus i :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  let ν : cocharacterLattice S := GL.upperCocharacter F n
  have hanti := GL.upperCocharacter_strictAnti F n
  have hν : IsGenericCocharacter i ν := GL.upperCocharacter_generic F n
  let ρ : MatrixRepresentation X (Fin n) := 𝟙 X
  have hρ : IsClosedSubgroup ρ := IsClosedSubgroup.of_iso (Iso.refl X)
  let H := rationalPoints X
  have : IsTopologicalGroup H := rationalPoint_isTopologicalGroup F X
  have : LocallyCompactSpace H := rationalPoint_locallyCompactSpace F X
  let e : H ≃ₜ* G := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  let K : OpenSubgroup H := ⟨GeneralLinearActual.K₀ F n, GeneralLinearActual.isOpen_K₀ F n⟩
  have hKc : IsCompact (K : Set H) := GeneralLinearActual.isCompact_K₀ F n
  have hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup :=
    GeneralLinearActual.isIwasawaPair_K₀ F n
  have : Nonempty (CompactOpenSubgroup G) := by
    obtain ⟨L, hL, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n Set.univ Filter.univ_mem
    exact ⟨⟨L, hL⟩⟩
  obtain ⟨L, hL⟩ := (mem_schwartzSubmodule_iff _ _).mp hf
  let L' : CompactOpenSubgroup H :=
    ⟨⟨L.toSubgroup.comap e.toMonoidHom, L.val.isOpen.preimage e.continuous⟩,
      e.toHomeomorph.isCompact_preimage.mpr L.property⟩
  have hmem : f ∘ e ∈ schwartzSubmodule (rationalXi hKc hPK) (rationalHeight (F := F) ρ) := by
    refine levelSubmodule_le_schwartzSubmodule _ _ L' ⟨?_, ?_⟩
    · intro a ha b hb x
      simp only [Function.comp_apply, map_mul]
      exact hL.1 (e a) ha (e b) hb (e x)
    intro s
    refine lt_of_le_of_lt (iSup_le fun x => ?_) (hL.2 s)
    have hΞ := minorSphericalWeight_le_rationalXi ν hanti K.isOpen hKc hPK
      (fun k hk => entryNorm_le_one_of_mem_standardIntegralModel k hk) x
    have hh : rationalHeight (F := F) ρ x = matrixHeight F n (e x) := by
      have he := rationalHeight_id_eq_matrixHeight (e x)
      change rationalHeight (F := F) ρ (e.symm (e x)) = _ at he
      rwa [e.symm_apply_apply] at he
    refine le_trans ?_ (enorm_mul_weight_le_nu f (e x))
    apply mul_le_mul_right
    unfold weight
    rw [hh]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ (minorSphericalWeight_pos _) hΞ)
      (Real.rpow_nonneg (add_nonneg zero_le_one (matrixHeight_nonneg _)) _))
  let I := GL.blockRootSubsetEquiv F ν hanti B
  have hI : rootSet i ν I ≠ simpleRelativeRoots i ν := by
    let eRoots := GL.edgeSimpleRootEquiv F ν hanti
    let : Fintype (SimpleRoot i ν) := Fintype.ofEquiv (Fin (n - 1)) eRoots
    intro heq
    have hfull : I = Finset.univ :=
      rootSet_injective i ν (heq.trans (rootSet_univ i ν).symm)
    have hc := GL.blockRootSubsetEquiv_card F ν hanti B
    have ht : Fintype.card (SimpleRoot i ν) = n - 1 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr eRoots).symm
    change I.card = n - B.length at hc
    rw [hfull, Finset.card_univ, ht] at hc
    have hlen := B.length_le
    omega
  let U := standardUnipotentPoints i ν (rootSet i ν I)
  have hU (x : H) : x ∈ U ↔ e x ∈ B.unipotentSubgroup F :=
    SetLike.ext_iff.mp (GL.unipotent_blockRootSubsetEquiv F ν hanti B) x
  let eU : U ≃ₜ* B.unipotentSubgroup F := GroupTransport.subgroupEquiv e hU
  let μR := μU.map eU.symm
  have : μR.IsHaarMeasure := eU.symm.isHaarMeasure_map μU
  let fR : RationalSchwartzSpace hKc hPK ρ := ⟨f ∘ e, hmem⟩
  have ht := rationalSchwartzConstantTermConvergence F X hX S i hi ν hν K hKc hPK n ρ hρ
    fR I hI μR 1 1
  have h := (integrable_map_equiv eU.symm.toHomeomorph.toMeasurableEquiv _).mp ht
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  change f (e (1 * (eU.symm z).val * 1)) = f z.val
  rw [one_mul, mul_one]
  exact congrArg f (congrArg Subtype.val (eU.apply_symm_apply z))

section Radical

variable (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E

set_option maxHeartbeats 1200000 in
/-- The descended norm agrees on the whole radical with its Schwartz cutoff at
unit determinant norm. -/
theorem hasIntegrableKPRadicalCoefficients_of_squareIntegrable :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μG : Measure Q) [μG.IsHaarMeasure] (π : SmoothRep.{0, 0, 0} ℂ E),
      IsSquareIntegrableModCenter π.representation μG →
      (∀ a x, π.representation (inl σ a) x = (ε.val a : ℂ) • x) →
      HasIntegrableKPRadicalCoefficients σ D hn π.representation := by
  let := D.topology
  let := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro μG _ π hπ hgen
  have hdec := hasRapidlyDecreasingCoefficientsOn_kp σ D hn μG π hπ
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  have : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  intro B hB U ν _ v ℓ
  obtain ⟨f, -, hf, he⟩ :=
    exists_kpCoefficientNorm_schwartz σ D π.representation ε hn hgen hπ.1 hdec v ℓ 1
  let e := kpRadicalLinearEquiv hn B σ D
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
  have ht := integrable_radical_of_minorSchwartz (Nat.succ_pos m) hf B (by omega) (ν.map e)
  have hi := (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv _).mp ht
  have hc : Continuous (fun x => ℓ.val (π.representation x v)) :=
    ((Hecke.orbitMap_locallyConstant π.representation (π.isSmooth v)).comp ℓ.val).continuous
  refine hi.mono (hc.comp continuous_subtype_val).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have hd : determinantNorm F (m + 1) (e u).val = determinantNorm F (m + 1) 1 := by
    rw [map_one, determinantNorm, MonoidHom.comp_apply,
      B.determinant_eq_one_of_mem_unipotentSubgroup (e u).property, map_one]
  change ‖ℓ.val (π.representation u.val v)‖ ≤ ‖f (e u).val‖
  rw [he _ hd]
  change _ ≤ ‖kpCoefficientNorm σ π.representation v ℓ.val (projection σ u.val)‖
  rw [kpCoefficientNorm_projection σ π.representation ε hn hgen, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

end Radical

/-- All good nonelliptic regular orbital integrals of the scaled conjugate
coefficient of a genuine square-integrable representation vanish. -/
theorem hasZeroKPNonellipticOrbits_of_squareIntegrable {r : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (hr : 0 < r) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel _
    letI : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ (μZ : Measure (G.Extension ⧸ Subgroup.center G.Extension)) [μZ.IsHaarMeasure]
      {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V),
      IsSquareIntegrableModCenter ρ μZ → (∀ a x, ρ (inl G a) x = (ε.val a : ℂ) • x) →
      ∀ (μG : Measure G.Extension) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
        (d : ℝ) (v : V) (ℓ : SmoothDual ρ),
        HasZeroKPNonellipticOrbits G μG (ellipticTestCoefficient ρ d v ℓ) := by
  cases r with
  | zero => omega
  | succ k =>
    let := D.topology
    let := D.isTopologicalGroup
    let : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel _
    let : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
    let : MeasurableSpace G.Extension := borel _
    let : BorelSpace G.Extension := ⟨rfl⟩
    intro μZ _ V _ _ ρ hρ hgen μG _ _ d v ℓ
    let π := SmoothRep.of ρ hρ.1.1
    have hint := hasIntegrableKPRadicalCoefficients_of_squareIntegrable G D hn ε μZ π hρ hgen
    exact hasZeroKPNonellipticOrbits_of_twoBlock G D hn hr μG _
      (continuous_ellipticTestCoefficient ρ d v ℓ hρ.1).measurable
      (hasZeroKPTwoBlockConstantTerms_of_radicalIntegrability G D hn μZ π hρ hint d v ℓ)

end Langlands.KazhdanPatterson
