import Langlands.Covering.KazhdanPatterson.CoverLeviPowerCosets
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPCartanLattice
import Langlands.Covering.KazhdanPatterson.KPDivisibleJacquetDetection
import Langlands.Covering.KazhdanPatterson.KPJacquetPolynomialTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanReduction
import Langlands.Covering.KazhdanPatterson.KPSegmentNondivisibleJacquet
import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport

/-! # Strict maximal Jacquet spectra from uniform central annihilators -/

noncomputable section

open Polynomial

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Transfer

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

/-- A strict annihilator of the action of one group element transfers along an isomorphism of
representations. -/
theorem hasStrictAnnihilator_of_equiv (e : ρ.Equiv ρ') (z : G)
    (h : HasStrictAnnihilator (ρ' z)) : HasStrictAnnihilator (ρ z) := by
  obtain ⟨p, hp, hr, h0⟩ := h
  refine ⟨p, hp, hr, ?_⟩
  ext v
  apply e.toLinearEquiv.injective
  change e.toIntertwiningMap (aeval (ρ z) p v) = e.toIntertwiningMap 0
  rw [CentralEigenspaceSplitting.intertwining_aeval e.toIntertwiningMap z p v, h0,
    LinearMap.zero_apply, map_zero]

end Transfer

section Spectra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The test element of a maximal cut lies in every covered standard Levi, since its projection
is a diagonal matrix. -/
theorem kpLeviPrefixUniformizerPower_maximal_mem_kpStandardLevi {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (i : Fin (r - 1))
    (I : Finset (Fin (r - 1))) :
    ((kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1 : leviPreimage _ σ) :
      σ.Extension) ∈ kpStandardLevi σ I := by
  rw [mem_kpStandardLevi]
  have hproj := projection_kpLeviPrefixUniformizerPower_maximal σ i
  refine (congrArg (· ∈ (kpRootShape r I).leviSubgroup F) hproj).mpr ?_
  exact diagonalUnits_mem_leviSubgroup (kpRootShape r I) _

/-- The test element `kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1` of the
maximal cut `i`, as an element of the covered standard Levi `M̃_I` for an arbitrary root set
`I`. -/
def kpMaximalCutTestElement {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (i : Fin (r - 1))
    (I : Finset (Fin (r - 1))) : kpStandardLevi σ I :=
  ⟨_, kpLeviPrefixUniformizerPower_maximal_mem_kpStandardLevi σ i I⟩

@[simp]
theorem coe_kpMaximalCutTestElement {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (i : Fin (r - 1))
    (I : Finset (Fin (r - 1))) :
    (kpMaximalCutTestElement σ i I : σ.Extension) =
      ((kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1 : leviPreimage _ σ) :
        σ.Extension) :=
  rfl

variable {m d : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 1500000 in
/-- Let `π` be a subquotient of the normalized induction of a quasicuspidal genuine
representation from the uniform covered Levi with blocks of size `d`. Suppose that at each
maximal cut divisible by `d`, every central element of the uniform covered Levi with the same
projection as the cut's test element has a strict annihilator on the uniform Jacquet module of
`π`. Then `π` passes the strict maximal Jacquet spectral test. -/
theorem hasStrictKPMaximalJacquetSpectra_of_uniformCentralAnnihilators
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.uniform m d hd))
    (hτ : letI := D.topology
      IsKPLeviQuasicuspidal σ D hn (BlockShape.uniform m d hd) τ.obj.representation)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology
      SmoothRep.IsSubquotient π.obj
        ((kpNormalizedInduction σ D hn ε (BlockShape.uniform m d hd)).obj τ).obj)
    (hstrict : letI := D.topology
      ∀ i : Fin (m * d - 1), d ∣ i.val + 1 →
        ∀ z : kpStandardLevi σ
            (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)),
          z ∈ Subgroup.center _ →
          projection σ (z : σ.Extension) =
            projection σ ((kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape (m * d) i) 1 :
              leviPreimage _ σ) : σ.Extension) →
          HasStrictAnnihilator
            (((kpLeviJacquet σ D hn (Finset.subset_univ _)).obj
              (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj)).representation z)) :
    HasStrictKPMaximalJacquetSpectra σ D hn ε π := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let : NonarchimedeanGroup (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m * d)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let B := BlockShape.uniform m d hd
  let I := BlockShape.leviRootSubsetEquiv (m * d) B
  have hI : kpRootShape (m * d) I = B := kpRootShape_leviRootSubsetEquiv (m * d) B
  change ∀ i : Fin (m * d - 1), HasStrictLocalSpectrum
    (((kpNormalizedJacquet σ D hn ε (kpMaximalJacquetShape (m * d) i)).obj π).obj.representation
      (kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape (m * d) i) 1))
  intro i
  by_cases hi : d ∣ i.val + 1
  · let C := kpMaximalJacquetShape (m * d) i
    let J := BlockShape.leviRootSubsetEquiv (m * d) C
    have hJ : kpRootShape (m * d) J = C := kpRootShape_leviRootSubsetEquiv (m * d) C
    have hCd : ∀ k, d ∣ C.size k := by
      rintro ⟨k, hk⟩
      have hk2 : k < 2 := hk
      interval_cases k
      · exact hi
      · change d ∣ m * d - (i.val + 1)
        exact Nat.dvd_sub (Nat.dvd_mul_left d m) hi
    have hIJ : I ⊆ J := kpUniformShape_roots_subset_of_dvd hd C hCd
    let hJK := Finset.subset_univ J
    let hIK := Finset.subset_univ I
    let W := SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj
    let X := (kpLeviJacquet σ D hn hJK).obj W
    let A' := SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) τ.obj
    have hA' : IsKPStandardCuspidal σ D hn I A' :=
      isKPStandardCuspidal_of_shape σ D hn I hI τ.obj hτ
    have hsize : ∀ k, (kpRootShape (m * d) I).size k = d := by
      rw [hI]
      exact fun _ => rfl
    let eInd := kpNormalizedInductionShapeIso σ D hn ε I hI τ
    have hW := (hπ.pullback (kpWholeLeviEquiv σ D)).of_iso_right eInd
    have hX := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hJK)
      (kpLeviJacquet_isExact σ D hn hJK) hW
    -- The test element, as an element of the uniform covered Levi.
    let z : kpStandardLevi σ I := kpMaximalCutTestElement σ i I
    have hJC : kpStandardLevi σ J = leviPreimage C σ :=
      congrArg (fun B => leviPreimage B σ) hJ
    have hgc := kpLeviPrefixUniformizerPower_mem_center σ C 1
    have hcomm : ∀ y : σ.Extension, y ∈ kpStandardLevi σ J →
        y * (kpLeviPrefixUniformizerPower σ C 1 : σ.Extension) =
          (kpLeviPrefixUniformizerPower σ C 1 : σ.Extension) * y := by
      intro y hy
      rw [hJC] at hy
      have h := Subgroup.mem_center_iff.mp hgc ⟨y, hy⟩
      have h2 := congrArg Subtype.val h
      exact h2
    have hzJ : Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z ∈
        Subgroup.center (kpStandardLevi σ J) :=
      Subgroup.mem_center_iff.mpr fun y => Subtype.ext (hcomm y y.2)
    have hzI : z ∈ Subgroup.center (kpStandardLevi σ I) :=
      Subgroup.mem_center_iff.mpr fun y =>
        Subtype.ext (hcomm y (kpStandardLevi_mono σ hIJ y.2))
    -- Uniform Jacquet detection inside the maximal covered Levi.
    have hdet : ∀ Y : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J), Y.IsIrreducible →
        SmoothRep.IsSubquotient Y X → Nontrivial ((kpLeviJacquet σ D hn hIJ).obj Y) := by
      intro Y hYirr hY
      obtain ⟨_, hne⟩ := kpUniformJacquet_detects_nontrivial σ D hn kpLeviCuspidalGeometricLemma
        kpLeviParabolicStages I J Finset.univ hIK hJK hd hsize A' hA' Y
        (Classification.SegmentHeadSupport.isSubquotient_trans hY hX)
        (Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hYirr)
      exact hne
    -- The strict annihilator on the Jacquet module of `X`, read through stages.
    obtain ⟨eStages⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).1 I J Finset.univ hIJ hJK
    have hs : HasStrictAnnihilator (((kpLeviJacquet σ D hn hIJ).obj X).representation z) :=
      hasStrictAnnihilator_of_equiv (SmoothRep.equivOfIso (eStages.app W)) z
        (hstrict i hi z hzI rfl)
    have hX' := hasStrictAnnihilator_of_kpLeviJacquet σ D hn hIJ z hzJ X hdet hs
    -- Return to the normalized Jacquet module of the maximal cut.
    let eC := kpNormalizedJacquetShapeIso σ D hn ε J hJ π
    have key := hasStrictLocalSpectrum_of_equiv (SmoothRep.equivOfIso eC) _
      hX'.hasStrictLocalSpectrum
    have hx : kpShapeLeviEquiv σ D J hJ (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z) =
        kpLeviPrefixUniformizerPower σ C 1 := by
      apply Subtype.ext
      rw [kpShapeLeviEquiv_coe]
      rfl
    change HasStrictLocalSpectrum (((kpNormalizedJacquet σ D hn ε C).obj π).obj.representation
      (kpShapeLeviEquiv σ D J hJ (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) z))) at key
    rwa [hx] at key
  · let C := kpMaximalJacquetShape (m * d) i
    have hB : ∀ k, d ∣ (BlockShape.uniform m d hd).size k := fun _ => dvd_refl d
    have hC : ∃ k, ¬ d ∣ C.size k := ⟨(0 : Fin 2), hi⟩
    let : Subsingleton ((kpNormalizedJacquet σ D hn ε C).obj π).obj :=
      kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd σ D hn
        (BlockShape.uniform m d hd) C hB hC ε τ π hτ hπ
    exact hasStrictLocalSpectrum_of_subsingleton

end Spectra

end Langlands.KazhdanPatterson
