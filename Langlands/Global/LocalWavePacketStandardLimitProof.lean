import Langlands.Global.LocalWavePacketStandardLimitReduction
import Langlands.Global.LocalWavePacketSomeCompactChangeProof
import Langlands.Global.AdelicWavePacketCentreCoordinates
import Langlands.Global.AdelicWavePacketApproximatePairingLimit
import Langlands.Global.AdelicWavePacketTruncatedIntegrands
import Langlands.Global.AdelicEisensteinFamilyImaginarySupport
import Langlands.Global.AdelicWavePacketStandardChamber
import Langlands.Global.AdelicWavePacketStandardIntertwining
import Langlands.Global.LocalWavePacketMainTermIntegrand
import Langlands.Global.LocalWavePacketStandardLimitAuxiliary
import Langlands.Global.BoundedWavePacketGeometricInputsProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicStandardParabolicFamilyConstruction

/-! # The standard truncation limit from the compact-uniform asymptotic formula -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set Module TensorProduct
open scoped CategoryTheory.MonObj Topology TensorProduct CompactlySupported

namespace Langlands.Global

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces ArthurTruncation
  Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RepresentedParabolic

local notation "Z[" n "]" => (Fin n → ℝ)

section Coordinates

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {J J' : Set (characterLattice T)}

private theorem equalFrequencySupport_changeCharts
    (hT : IsSplitTorus T.toGrp) {n n' u v m N N' : ℕ}
    (b : Basis (Fin m) ℝ (relativeCentralDirections i))
    (e : Z[n] ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (e' : Z[n'] ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J'))
    (d : Z[N] ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (d' : Z[N'] ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J'))
    (A : (Z[u] × Z[m]) ≃ₗ[ℝ] Z[n]) (A' : (Z[v] × Z[m]) ≃ₗ[ℝ] Z[n'])
    (hA : ∀ u z r, pair T (restrictToTorus F i ν J (e (A (u, z)))) (b r : V T) = z r)
    (hA' : ∀ u z r, pair T (restrictToTorus F i ν J' (e' (A' (u, z)))) (b r : V T) = z r)
    {C : Set Z[n]} {C' : Set Z[n']} (hC : IsCompact C) (hC' : IsCompact C')
    {DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J))}
    {DE' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'))}
    (hD : ∀ x ∈ C, imaginaryParameter F _ (e x) ∈ DE)
    (hD' : ∀ x ∈ C', imaginaryParameter F _ (e' x) ∈ DE') :
    let S := equalFrequencyPair A A' ⁻¹' (C ×ˢ C')
    let f (p : Z[m] × (Z[u] × Z[v])) :=
      let x := equalFrequencyPair A A' p
      (d.symm (e x.1), d'.symm (e' x.2))
    IsCompact (f '' S) ∧
      ∀ x ∈ f '' S, restrictToTorus F i ν J (d x.1) - restrictToTorus F i ν J' (d' x.2) ∈
        relativeRootSpanReal i ∧ imaginaryParameter F _ (d x.1) ∈ DE ∧
        imaginaryParameter F _ (d' x.2) ∈ DE' := by
  intro S f
  have hf := continuous_equalFrequencyPair A A'
  have hmap : Continuous f :=
    ((e.trans d.symm).toContinuousLinearEquiv.continuous.comp hf.fst).prodMk
      ((e'.trans d'.symm).toContinuousLinearEquiv.continuous.comp hf.snd)
  refine ⟨(isCompact_equalFrequencySupport A A' hC hC').image hmap, ?_⟩
  rintro _ ⟨⟨z, u₀, v₀⟩, hp, rfl⟩
  have hx : A (u₀, z) ∈ C ∧ A' (v₀, z) ∈ C' := hp
  simp only [f, equalFrequencyPair, LinearEquiv.apply_symm_apply]
  refine ⟨?_, hD _ hx.1, hD' _ hx.2⟩
  apply (wavePacketCentralFrequency_eq_iff hT b _ _).mp
  funext r
  exact (hA u₀ z r).trans (hA' v₀ z r).symm

end Coordinates

section TruncationRay

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

private theorem eventually_deep_truncationRay (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (v₀ : V T)
    (hv₀ : ∀ α ∈ simpleRelativeRoots i ν, 0 < eval T α v₀) (R : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ α ∈ simpleRelativeRoots i ν, R < eval T α ((j : ℝ) • v₀) := by
  have h (α : characterLattice T) (hα : α ∈ simpleFinset ν hG hi) :
      ∀ᶠ j : ℕ in atTop, R < eval T α ((j : ℝ) • v₀) := by
    have hpos := hv₀ α ((mem_simpleFinset hG hi).mp hα)
    have hlim := tendsto_natCast_atTop_atTop.const_mul_atTop hpos
    simpa only [map_smul, smul_eq_mul, mul_comm] using hlim.eventually (eventually_gt_atTop R)
  exact ((eventually_all_finset (simpleFinset ν hG hi)).mpr h).mono fun _ hj α hα =>
    hj α ((mem_simpleFinset hG hi).mpr hα)

end TruncationRay

private theorem eventually_bounded_realPart_of_tendsto {f : ℕ → ℂ} {c : ℂ}
    (hf : Tendsto f atTop (𝓝 c)) :
    ∃ B : ℝ, ∀ᶠ j : ℕ in atTop, (f j).re ≤ B := by
  have hlim : Tendsto (fun j => (f j).re) atTop (𝓝 c.re) := Complex.continuous_re.tendsto c |>.comp hf
  exact ⟨c.re + 1, (hlim.eventually (gt_mem_nhds (lt_add_one c.re))).mono fun _ h => h.le⟩

section StandardParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)

local notation "I" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" J "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "L[" J "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "U[" J "]" => Standard.unipotentScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "p[" J "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "l[" J "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "u[" J "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem standardIndex_roots_subset (J : I) : J.roots ⊆ simpleRelativeRoots i ν := by
  intro α hα
  exact (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp J.property) hα)

set_option maxHeartbeats 600000 in
omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem standardEisensteinAgreementPatch
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (J : I)
    (π : P[J] ⟶ L[J]) (hπ : l[J] ≫ π = 𝟙 L[J])
    {m : ℕ} (ec : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P[J])
    (reg : ℝ → ComplexCharacterParameter F P[J] → Prop)
    (hcompare : ∀ R : ℝ, ∃ R' : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R' lam → reg R lam)
    (Agrees : ComplexCharacterParameter F P[J] → Prop)
    (hEq : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → Agrees lam) :
    ∀ R : ℝ, ∃ V : Set (Fin m → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ z ∈ V, reg R (ec z) ∧ Agrees (ec z) := by
  obtain ⟨R₀, hR₀⟩ := hEq
  intro R
  obtain ⟨R', hR'⟩ := hcompare R
  let V := {z | IsStandardRegularParameter D J.roots (max R₀ R') (ec z)}
  have hV := standardRegularRegion hG hi hν D J.roots (standardIndex_roots_subset hG hi J)
    π hπ (max R₀ R') ec
  exact ⟨V, hV.1, hV.2, fun z hz =>
    ⟨hR' _ (fun α hα hαJ => (le_max_right _ _).trans_lt (hz α hα hαJ)),
      hR₀ _ (fun α hα hαJ => (le_max_left _ _).trans_lt (hz α hα hαJ))⟩⟩

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem exists_standardCentralLeviFactor (J : I)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (f : Z ⟶ T)
    (hf : IsCentral (CommGroupScheme.groupHom f ≫ i)) :
    ∃ j : Z.toGrp ⟶ L[J], j ≫ l[J] = CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots ∧
      IsCentral (j ≫ l[J] ≫ p[J]) := by
  let t := standardLeviTorusFactor i ν J.roots (Standard.isRepresentedBy_leviHom i ν J.roots)
  let j := CommGroupScheme.groupHom f ≫ t
  let jP := CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots
  have ht : t ≫ l[J] = torusToParabolic F i ν J.roots := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J.roots).hom_ext
    rw [Category.assoc, Standard.leviToParabolic_comp, torusToParabolic_comp]
    exact standardLeviTorusFactor_comp i ν J.roots (Standard.isRepresentedBy_leviHom i ν J.roots)
  have hjP : j ≫ l[J] = jP := by
    rw [show j = CommGroupScheme.groupHom f ≫ t from rfl, Category.assoc, ht]
  have hji : jP ≫ p[J] = CommGroupScheme.groupHom f ≫ i := by
    rw [show jP = CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots from rfl,
      Category.assoc, torusToParabolic_comp]
  have hjc : IsCentral (j ≫ l[J] ≫ p[J]) := by
    rw [← Category.assoc, hjP, hji]
    exact hf
  exact ⟨j, hjP, hjc⟩

set_option maxHeartbeats 1000000 in
private theorem standardEisensteinFamily_regularOn
    (hPt : EisensteinPointwiseContinuationStatement.{0})
    (hJoint : EisensteinJointRootHyperplaneStatement.{0})
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (J : I)
    {A Z : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ L[J]}
    (r : ParabolicRootPresentation p[J] l[J] a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hcompare : ∀ R : ℝ, ∃ R' : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R' lam →
      r.IsRegularParameter hA hT R lam)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical u[J])
    (π : P[J] ⟶ L[J]) (hπ : l[J] ≫ π = 𝟙 L[J])
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p[J] K)
    (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    {q n : ℕ} (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F P[J] → ℂ)
    (E : ComplexCharacterParameter F P[J] → AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F P[J]))
    (hv : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p[J] u[J] l[J] (v j))
    (hb : ∀ j, IsMeromorphicInCoordinatesOn (b j) univ)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE)
    (hEq : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ j, b j lam * hK.eisensteinSeries (v j) lam g)
    (e : Z[n] ≃ₗ[ℝ] RealCharacterParameter F P[J]) (C : Set Z[n])
    (hC : ∀ x ∈ C, imaginaryParameter F _ (e x) ∈ DE)
    (f : Z ⟶ T) (hZ : IsSplitTorus Z.toGrp) (hf : IsCentral (CommGroupScheme.groupHom f ≫ i)) :
    ContinuousOn (fun z : Z[n] × AdelicGroupPoints F G => E (imaginaryParameter F _ (e z.1)) z.2)
      (C ×ˢ univ) ∧
    (∀ x ∈ C, IsLeftInvariantUnder F G (rationalSubgroup F G) (E (imaginaryParameter F _ (e x)))) ∧
    ∀ x ∈ C, ∀ (y : PositiveRealTorus.intrinsicSubgroup F Z) (g : AdelicGroupPoints F G),
      E (imaginaryParameter F _ (e x)) (g * map F Z.toGrp G (CommGroupScheme.groupHom f ≫ i) y) =
        parameterPower F _ (imaginaryParameter F _ (e x))
          (map F Z.toGrp P[J] (CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots) y) *
          E (imaginaryParameter F _ (e x)) g := by
  classical
  let X := ComplexCharacterParameter F P[J]
  let : FiniteDimensional ℂ X := finiteDimensional_complexCharacterParameter r hG
  let ec := (Module.finBasis ℂ X).equivFun.symm
  have hPatch := standardEisensteinAgreementPatch hG hi hν D J π hπ ec
    (r.IsRegularParameter hA hT) (fun R => hcompare R)
    (fun lam => ∀ g, E lam g = ∑ j₀, b j₀ lam * hK.eisensteinSeries (v j₀) lam g) hEq
  obtain ⟨j, hjP, hjc⟩ := exists_standardCentralLeviFactor hG hi J f hf
  have hji : (CommGroupScheme.groupHom f ≫ torusToParabolic F i ν J.roots) ≫ p[J] =
      CommGroupScheme.groupHom f ≫ i := by rw [Category.assoc, torusToParabolic_comp]
  obtain ⟨hcont, hinv, hcent⟩ := eisensteinFamily_regularOn_imaginarySupport hPt hJoint u[J] r
    hA hT hG hU hK hKmax rho hsmooth hcalc hrho v b E DE hv hb hE ec hPatch e C hC j hjc hZ
  refine ⟨hcont, hinv, fun x hx y g => ?_⟩
  have hz : map F P[J] G p[J] (map F Z.toGrp P[J] (j ≫ l[J]) y) =
      map F Z.toGrp G (CommGroupScheme.groupHom f ≫ i) y := by
    rw [← InducedInnerProductIntegrable.map_comp_apply, hjP, hji]
  have h := hcent x hx y g
  rw [hz, hjP] at h
  exact h

end StandardParabolic

section StandardGeometry

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "I" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" J "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "L[" J "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "U[" J "]" => Standard.unipotentScheme i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "p[" J "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "l[" J "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "u[" J "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν) J)
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private def standardFamilyIndex (J : I) : Langlands.Global.StandardIndex F G i ν :=
  ⟨J.roots, standardIndex_roots_subset hG hi J⟩

omit [NumberField F] in
private theorem mono_standardFamilyFactor (fam : StandardParabolicFamily F G)
    (J : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := by
  let := (fam.isCompatible J).splitComponent.1.isSplitSubtorus.mono
  let := (fam.isCompatible J).levi.isClosedSubgroup.mono
  let := (fam.isCompatible J).parabolic.isClosedSubgroup.mono
  have : Mono (fam.a J ≫ fam.l J ≫ fam.p J).hom.hom.left := by
    change Mono ((fam.a J).hom.hom.left ≫ (fam.l J).hom.hom.left ≫ (fam.p J).hom.hom.left)
    infer_instance
  exact mono_of_mono_fac
    (congrArg (fun z => z.hom.hom.left) (fam.isCompatible J).factor_comp)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem standardFamily_regularThreshold (D : RelativeRootReflectionData i) (J : I)
    [Fintype (relativeWeylGroup (Fam).i)]
    [∀ S : Langlands.Global.StandardIndex F G (Fam).i (Fam).ν,
      Mono (CommGroupScheme.groupHom ((Fam).f S)).hom.hom.left] (R : ℝ) :
    ∃ R' : ℝ, ∀ lam : ComplexCharacterParameter F P[J], IsStandardRegularParameter D J.roots R' lam →
      ((Fam).rootPresentation (standardFamilyIndex hG hi J)).IsRegularParameter
        ((Fam).isCompatible (standardFamilyIndex hG hi J)).splitComponent.isCentralSplitTorus.1.1
        hi.isSplitSubtorus.1 R lam := by
  let fam := Fam
  let S : Langlands.Global.StandardIndex F G fam.i fam.ν := standardFamilyIndex hG hi J
  have hA := (fam.isCompatible S).splitComponent.isCentralSplitTorus.1.1
  have ht : torusToParabolic F i ν J.roots = fam.torus S ≫ fam.l S := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J.roots).hom_ext
    exact (torusToParabolic_comp F i ν J.roots).trans
      ((Category.assoc (fam.torus S) (fam.l S) (fam.p S)).trans (fam.torus_comp S)).symm
  have hres : restrictToTorus F i ν J.roots = fam.torusRestrictReal S := by
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [ht]
  obtain ⟨R', hR⟩ := fam.exists_isRegularParameter_of_coroot_lt D S hA hi.isSplitSubtorus.1 R
  exact ⟨R', fun lam hlam => hR lam fun α hα hαJ => by
    rw [← hres]
    exact hlam α hα hαJ⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hν in
private theorem exists_standardWavePacketNormalizations
    {K : Subgroup (AdelicGroupPoints F G)} (hKmax : IsMaximalCompactSubgroup F G K)
    (hK : ∀ J : I, IsIwasawaCompact p[J] K) :
    ∃ (π : ∀ J : I, P[J] ⟶ L[J]),
      (∀ J, l[J] ≫ π J = 𝟙 L[J]) ∧
    ∃ (μM : ∀ J : I, Measure (AdelicGroupPoints F L[J])),
      (∀ J, (μM J).IsHaarMeasure ∧ IsIwasawaCompatibleMeasure K (hK J).isCompact p[J] u[J] l[J] (μM J)) ∧
    ∃ (nS : I → ℕ) (_eS : ∀ J : I, Z[nS J] ≃ₗ[ℝ] RealCharacterParameter F P[J])
      (βS : ∀ J : I, Z[nS J] → ℝ),
      ∀ J, Continuous (βS J) ∧ HasCompactSupport (βS J) ∧ ∫ y, βS J y = 1 := by
  let fam := Fam
  let idx (J : I) : Langlands.Global.StandardIndex F G fam.i fam.ν := standardFamilyIndex hG hi J
  let wF : Fintype (relativeWeylGroup fam.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν,
      Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left :=
    mono_standardFamilyFactor fam
  have hA (J : I) := (fam.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
  have hU (J : I) := fam.isUnipotentRadical (idx J)
  have hπExists (J : I) : ∃ π : P[J] ⟶ L[J], l[J] ≫ π = 𝟙 L[J] := by
    let r := fam.rootPresentation (idx J)
    let : Fintype (relativeWeylGroup r.data.i) := wF
    exact leviProjectionExistence F G P[J] L[J] U[J] (fam.A (idx J))
      p[J] u[J] l[J] (fam.a (idx J)) r (hA J) hi.isSplitSubtorus.1 hG (hU J)
  have hμExists (J : I) : ∃ μM : Measure (AdelicGroupPoints F L[J]),
      μM.IsHaarMeasure ∧ IsIwasawaCompatibleMeasure K (hK J).isCompact p[J] u[J] l[J] μM := by
    let r := fam.rootPresentation (idx J)
    let : Fintype (relativeWeylGroup r.data.i) := wF
    exact wavePacketIwasawaCompatibleMeasureExistence F G P[J] L[J] U[J] (fam.A (idx J))
      p[J] u[J] l[J] (fam.a (idx J)) r (hA J) hi.isSplitSubtorus.1 hG (hU J) K (hK J) hKmax
  choose π hπ using hπExists
  choose μM hμM hIwasawa using hμExists
  let : ∀ J : I, FiniteDimensional ℂ (ComplexCharacterParameter F P[J]) :=
    fun J => finiteDimensional_complexCharacterParameter (fam.rootPresentation (idx J)) hG
  let hfd : ∀ J : I, FiniteDimensional ℝ (RealCharacterParameter F P[J]) :=
    fun J => ImaginaryAxis.finiteDimensional_real (X := rationalCharacters P[J])
  let nS (J : I) := finrank ℝ (RealCharacterParameter F P[J])
  let eS (J : I) : Z[nS J] ≃ₗ[ℝ] RealCharacterParameter F P[J] := by
    let : FiniteDimensional ℝ (RealCharacterParameter F P[J]) := hfd J
    let : Module.Free ℝ (RealCharacterParameter F P[J]) := Module.Free.of_divisionRing ℝ _
    exact (Module.finBasis ℝ (RealCharacterParameter F P[J])).equivFun.symm
  choose βS hβS using fun J : I => BoundedWavePacket.exists_weight (nS J)
  exact ⟨π, hπ, μM, fun J => ⟨hμM J, hIwasawa J⟩, nS, eS, βS, hβS⟩

end StandardGeometry

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer the uniform asymptotic formula on equal central frequencies to the truncated
wave-packet limit. Use the same argument for the two diagonal pairings. -/
theorem truncatedStandardWavePacketLimitReduction : TruncatedStandardWavePacketLimitReductionStatement := by
  classical
  intro hN1 hR2 hPt hJoint hExp F _ _ G _ _ _ T i _ ν hG hi hν
  obtain ⟨K, hKmax, hKmin₀, hKall₀, _, hN⟩ := hN1 F G T i ν hG hi hν
  refine ⟨K, hKmax, hKmin₀, hKall₀, ?_⟩
  intro D hρ hK₀ hK
  obtain ⟨hProj, hNpair, hNfibre⟩ := hN D hρ hK₀ hK
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hProj
    exact ⟨C, fun Tp hTp => (hC Tp hTp).2⟩
  intro N d rho hsmooth hcalc hrho
  obtain ⟨πS, hπS, μM, hμM, nS, eS, βS, hβS⟩ :=
    exists_standardWavePacketNormalizations hG hi hν hKmax hK
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let I := ArthurTruncation.StandardIndex hG hi ν
  let idx (J : I) : Langlands.Global.StandardIndex F G fam.i fam.ν := standardFamilyIndex hG hi J
  let A₀ (J : I) := fam.A (idx J)
  let a₀ (J : I) := fam.a (idx J)
  let r (J : I) := fam.rootPresentation (idx J)
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν,
      Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := mono_standardFamilyFactor fam
  have hA (J : I) := (fam.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
  have hU (J : I) := fam.isUnipotentRadical (idx J)
  have hmul (J : I) := fam.isIso_subgroupMultiplication_levi_radical (idx J)
  have hT := hi.isSplitSubtorus.1
  have hcompare (J : I) (R : ℝ) := standardFamily_regularThreshold hG hi hν D J R
  have expandPacket (J : I) {k q : ℕ} :=
    exists_allStandardWeightedIntertwiningExpansions hG hi hExp D J A₀ a₀ r (hA J) hT
      (hcompare J) hU hmul πS hπS hK hKmax rho hsmooth hcalc hrho (k := k) (q := q)
  let : Module.Finite ℝ (V T) := hT.finite_realCocharacterSpace
  let : Module.Free ℝ (relativeCentralDirections i) := Module.Free.of_divisionRing ℝ _
  let m := finrank ℝ (relativeCentralDirections i)
  let bd := Module.finBasis ℝ (relativeCentralDirections i)
  let cd (j : Fin m) := (bd j : V T)
  have hcd : LinearIndependent ℝ cd :=
    bd.linearIndependent.map' (relativeCentralDirections i).subtype (Submodule.ker_subtype _)
  have hcdSpan : Submodule.span ℝ (range cd) = relativeCentralDirections i :=
    (Submodule.span_range_subtype_eq_top_iff _ (fun j => (bd j).2)).mp bd.span_eq
  obtain ⟨fZ, aZ, hfZ, hlog, μ₁, hμ₁, hHaar, H, hH, hHmeas⟩ :=
    wavePacketCentreCoordinates F G hG T i hi m bd
  let Z := RestrictionSplitCentre.canonicalTorus F G
  let iZ := RestrictionSplitCentre.canonicalComponent F G
  have hZ := (RestrictionSplitCentre.isSplitComponent_canonicalComponent F G).isCentralSplitTorus
  have hZcentral : IsCentral (CommGroupScheme.groupHom fZ ≫ i) := hfZ.symm ▸ hZ.isCentral
  let sZ (y : Z[m]) := PositiveRealTorus.positivePointMap F G Z iZ (aZ y)
  have hsZ (y : Z[m]) : sZ y = map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y) := by
    change map F Z.toGrp G iZ (aZ y).val = map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y).val
    rw [hfZ]
  have hslog (y : Z[m]) (χ : rationalCharacters G) : characterLog F G (sZ y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ j, y j • cd j) := by
    rw [hsZ, InducedInnerProductIntegrable.map_comp_apply, characterLog_map, hlog y]
    rfl
  have hsHaar (f : C_c(AdelicGroupPoints F G, ℂ)) :
      ∫ g, f g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, f ((x : AdelicGroupPoints F G) * sZ y) ∂μ₁ ∂(volume : Measure Z[m]) := by
    exact hHaar f
  let : μ₁.IsHaarMeasure := hμ₁
  let μQ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let : SFinite μQ := by
    unfold μQ LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  have hHout (y : Z[m]) (q : NormOneRationalQuotient F G) :
      H (y, q) = LeftCosetSpace.mk (rationalSubgroup F G)
        ((q.out : AdelicGroupPoints F G) * sZ y) := by
    exact hH y q
  have mainTermLimit := hR2 F G T i ν hG hi hν K hKmax hK D rho hsmooth hcalc hrho
    πS hπS μM hμM nS eS βS hβS m cd hcd hcdSpan
  have pairingEstimate := hNpair rho hsmooth hcalc hrho πS hπS μM hμM nS eS βS hβS
    m cd hcd hcdSpan μ₁ hμ₁ sZ hslog hsHaar
  have fibreEstimate := hNfibre rho hsmooth hcalc hrho μ₁ hμ₁
  suffices pairLimit :
    ∀ (J J' : I)
      (π' : Standard.parabolicScheme i ν J'.roots ⟶ Standard.leviScheme i ν J'.roots),
      Standard.leviToParabolic i ν J'.roots ≫ π' = 𝟙 (Standard.leviScheme i ν J'.roots) →
    ∀ (μM' : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J'.roots)))
      [μM'.IsHaarMeasure],
      IsIwasawaCompatibleMeasure K (hK J').isCompact (Standard.parabolicHom i ν J'.roots)
        (Standard.unipotentToParabolic i ν J'.roots) (Standard.leviToParabolic i ν J'.roots) μM' →
    ∀ {n n' : ℕ}
      (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J'.roots))
      (β' : (Fin n' → ℝ) → ℝ),
      Continuous β' → HasCompactSupport β' → ∫ y, β' y = 1 →
    ∀ (k q : ℕ) (v : Fin k → Fin q → AdelicGroupPoints F G → ℂ)
      (b : Fin k → Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
      (c : Fin k → (Fin n → ℝ) → ℂ) (Sx : Set (Fin n → ℝ))
      (E : Fin k → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
        AdelicGroupPoints F G → ℂ)
      (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
      (∀ j l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (v j l)) →
      (∀ j l, IsMeromorphicInCoordinatesOn (b j l) Set.univ) →
      IsCompact Sx →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j) ∧ ∀ x ∉ Sx, c j x = 0) →
      (fun x => imaginaryParameter F _ (e x)) '' Sx ⊆ DE →
      (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) DE) →
      (∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
        E j lam g = ∑ l, b j l lam * (hK J).eisensteinSeries (v j l) lam g) →
    ∀ (k' q' : ℕ) (v' : Fin k' → Fin q' → AdelicGroupPoints F G → ℂ)
      (b' : Fin k' → Fin q' → ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) →
        ℂ)
      (c' : Fin k' → (Fin n' → ℝ) → ℂ) (Sx' : Set (Fin n' → ℝ))
      (E' : Fin k' → ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) →
        AdelicGroupPoints F G → ℂ)
      (DE' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots))),
      (∀ j l, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν J'.roots) (Standard.unipotentToParabolic i ν J'.roots)
        (Standard.leviToParabolic i ν J'.roots) (v' j l)) →
      (∀ j l, IsMeromorphicInCoordinatesOn (b' j l) Set.univ) →
      IsCompact Sx' →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c' j) ∧ ∀ x ∉ Sx', c' j x = 0) →
      (fun x => imaginaryParameter F _ (e' x)) '' Sx' ⊆ DE' →
      (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E' j lam g) DE') →
      (∀ j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
        E' j lam g = ∑ l, b' j l lam * (hK J').eisensteinSeries (v' j l) lam g) →
    ∀ (Ω : Type) [Fintype Ω] (w : Ω → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cw : Ω → (Standard.leviScheme i ν J'.roots ⟶ Standard.leviScheme i ν J.roots)),
      (∀ t, IsWeylConjugation (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν J'.roots)
        (Standard.leviToParabolic i ν J'.roots) (w t) (cw t)) →
      Function.Injective (fun t => weylParameter (Standard.leviToParabolic i ν J.roots) (cw t) π') →
      (∀ σ ∈ weylParameterSet (Standard.parabolicHom i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν J'.roots)
          (Standard.leviToParabolic i ν J'.roots) π',
        ∃ t, weylParameter (Standard.leviToParabolic i ν J.roots) (cw t) π' = σ) →
    ∀ (m : ℕ) (ψ : Ω → Fin k → Fin m → AdelicGroupPoints F G → ℂ)
      (coeff : Ω → Fin k → Fin m → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
        ℂ)
      (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
      (∀ t j a, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν J'.roots) (Standard.unipotentToParabolic i ν J'.roots)
        (Standard.leviToParabolic i ν J'.roots) (ψ t j a)) →
      (fun x => imaginaryParameter F _ (e x)) '' Sx ⊆ DM →
      (∀ t j a, IsMeromorphicInCoordinatesOn (coeff t j a) DM) →
      (∀ t j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
        ∑ l, b j l lam * (hK J).intertwiningOperator (hK J')
            (Standard.unipotentToParabolic i ν J.roots) (Standard.leviToParabolic i ν J.roots)
            (Standard.unipotentToParabolic i ν J'.roots) (cw t) π' (w t) (v j l) lam g =
          ∑ a, coeff t j a lam * ψ t j a g) →
    ∀ v₀ : V T, (∀ β ∈ simpleRelativeRoots i ν, 0 < eval T β v₀) →
    let Θ : AdelicGroupPoints F G → ℂ := fun g =>
      ∫ x, ∑ j, c j x * E j (imaginaryParameter F _ (e x)) g ∂(spectralMeasure n)
    let Θ' : AdelicGroupPoints F G → ℂ := fun g =>
      ∫ x, ∑ j, c' j x * E' j (imaginaryParameter F _ (e' x)) g ∂(spectralMeasure n')
    let μG : Measure (RationalQuotient F G) :=
      LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F G)
        (isDiscrete_rationalSubgroup F G) Measure.haar
    let trunc (j : ℕ) (f : RationalQuotient F G → ℂ) (y : RationalQuotient F G) : ℂ :=
      truncation hG hi D hK₀ hρ ((j : ℝ) • v₀)
        (fun x => f (LeftCosetSpace.mk (rationalSubgroup F G) x)) y.out
    let f : RationalQuotient F G → ℂ := fun y => Θ y.out
    let f' : RationalQuotient F G → ℂ := fun y => Θ' y.out
    Continuous f ∧ Continuous f' ∧
      (∀ᶠ j : ℕ in atTop, MemLp (trunc j f) 2 μG ∧ MemLp (trunc j f') 2 μG) ∧
      Tendsto (fun j : ℕ => ∫ y, trunc j f y * (starRingEnd ℂ) (trunc j f' y) ∂μG) atTop
        (𝓝 (∫ x, ∑ t, ∑ j, ∑ a, ∑ j', ∑ l',
            c j x * coeff t j a (imaginaryParameter F _ (e x)) *
              (starRingEnd ℂ) (c' j' (e'.symm (realWeylParameter
                (Standard.leviToParabolic i ν J.roots) (cw t) π' (e x)))) *
              (starRingEnd ℂ) (b' j' l' (weylParameter (Standard.leviToParabolic i ν J.roots)
                (cw t) π' (imaginaryParameter F _ (e x)))) *
              inducedInnerProduct K (hK J').isCompact (Standard.parabolicHom i ν J'.roots)
                (Standard.leviToParabolic i ν J'.roots) μM' e' β' (ψ t j a) (v' j' l')
          ∂(spectralMeasure n))) by
    intro J J' π' hπ' μM' hμM' hIwasawa' n n' e e' β' hβ' hβ'c hβ'i
      k q v b c Sx E DE hv hb hSx hc hDE hE hEq
      k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
      Ω _ w cw hw hinj hsurj mψ ψ coeff DM hψ hDM hcoeff hexp v₀ hv₀
    obtain ⟨hcont, hcont', hLp, hlim⟩ := pairLimit J J' π' hπ' μM' hIwasawa' e e' β'
      hβ' hβ'c hβ'i k q v b c Sx E DE hv hb hSx hc hDE hE hEq
      k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
      Ω w cw hw hinj hsurj mψ ψ coeff DM hψ hDM hcoeff hexp v₀ hv₀
    obtain ⟨nl, wl, cwl, hwl, hinjl, hsurjl, ml, ψl, cl, Dl, hψl, hDl, hcl, hexpl⟩ :=
      expandPacket J v b hv hb
    obtain ⟨nr, wr, cwr, hwr, hinjr, hsurjr, mr, ψr, cr, Dr, hψr, hDr, hcr, hexpr⟩ :=
      expandPacket J' v' b' hv' hb'
    obtain ⟨β, hβ, hβc, hβi⟩ := BoundedWavePacket.exists_weight n
    let : (μM J).IsHaarMeasure := (hμM J).1
    let : (μM J').IsHaarMeasure := (hμM J').1
    have hdia := (pairLimit J J (πS J) (hπS J) (μM J) (hμM J).2 e e β hβ hβc hβi
      k q v b c Sx E DE hv hb hSx hc hDE hE hEq
      k q v b c Sx E DE hv hb hSx hc hDE hE hEq
      (Fin (nl J)) (wl J) (cwl J) (hwl J) (hinjl J) (hsurjl J) ml (ψl J) (cl J) Dl
      (hψl J) (by rintro _ ⟨x, _, rfl⟩; exact hDl (mem_range_self (e x))) (hcl J) (hexpl J) v₀ hv₀).2.2.2
    have hdia' := (pairLimit J' J' (πS J') (hπS J') (μM J') (hμM J').2 e' e' β' hβ' hβ'c hβ'i
      k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
      k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
      (Fin (nr J')) (wr J') (cwr J') (hwr J') (hinjr J') (hsurjr J') mr (ψr J') (cr J') Dr
      (hψr J') (by rintro _ ⟨x, _, rfl⟩; exact hDr (mem_range_self (e' x))) (hcr J') (hexpr J') v₀ hv₀).2.2.2
    exact ⟨hcont.measurable, hcont'.measurable,
      fun C hC => hC.exists_bound_of_continuousOn hcont.continuousOn,
      fun C hC => hC.exists_bound_of_continuousOn hcont'.continuousOn,
      hLp.mono (fun _ h => h.1), hLp.mono (fun _ h => h.2),
      eventually_bounded_realPart_of_tendsto hdia, eventually_bounded_realPart_of_tendsto hdia', hlim⟩
  intro J J' π' hπ' μM' hμM' hIwasawa' n n' e e' β' hβ' hβ'c hβ'i
    k q v b c Sx E DE hv hb hSx hc hDE hE hEq
    k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
    Ω _ w cw hw hinj hsurj mψ ψ coeff DM hψ hDM hcoeff hexp v₀ hv₀ Θ Θ' μG trunc f f'
  obtain ⟨nW, wS, cwS, hwS, hinjS, hsurjS, mS, ψS, cS, DS, hψS, hDS, hcS, hexpS⟩ :=
    expandPacket J v b hv hb
  obtain ⟨nW', wS', cwS', hwS', hinjS', hsurjS', mS', ψS', cS', DS', hψS', hDS', hcS', hexpS'⟩ :=
    expandPacket J' v' b' hv' hb'
  obtain ⟨n₁, ν₁, A, hν₁, hAvol, hAc⟩ := wavePacketSpectralCoordinates F G hG T i hi ν J.roots n m e bd
  obtain ⟨n₁', ν₁', A', hν₁', hAvol', hAc'⟩ :=
    wavePacketSpectralCoordinates F G hG T i hi ν J'.roots n' m e' bd
  let : ν₁.IsAddHaarMeasure := hν₁
  let : ν₁'.IsAddHaarMeasure := hν₁'
  have hLim := mainTermLimit J J' π' hπ' μM' hIwasawa' e e' β' hβ' hβ'c hβ'i
    k q v b c Sx E DE hv hb hSx hc hDE hE hEq
    k' q' v' b' c' Sx' E' DE' hv' hb' hSx' hc' hDE' hE' hEq'
    Ω w cw hw hinj hsurj mψ ψ coeff DM hψ hDM hcoeff hexp
    (fun S => Fin (nW S)) wS cwS hwS hinjS hsurjS mS ψS cS DS hψS
    (by rintro _ ⟨x, _, rfl⟩; exact hDS (mem_range_self (e x))) hcS hexpS
    (fun S => Fin (nW' S)) wS' cwS' hwS' hinjS' hsurjS' mS' ψS' cS' DS' hψS'
    (by rintro _ ⟨x, _, rfl⟩; exact hDS' (mem_range_self (e' x))) hcS' hexpS'
    n₁ n₁' ν₁ ν₁' A A' hAvol hAvol' hAc hAc' v₀ hv₀
  let E₁ (j : Fin k) (x : Z[n]) := E j (imaginaryParameter F _ (e x))
  let E₂ (j : Fin k') (x : Z[n']) := E' j (imaginaryParameter F _ (e' x))
  have hE₁ (j : Fin k) := standardEisensteinFamily_regularOn hG hi hPt hJoint hν D J (r J) (hA J) hT
    (hcompare J) (hU J) (πS J) (hπS J) (hK J) hKmax rho hsmooth hcalc hrho (v j) (b j) (E j) DE
    (hv j) (hb j) (hE j) (hEq j) e Sx (fun x hx => hDE ⟨x, hx, rfl⟩)
    fZ hZ.isSplitSubtorus.1 hZcentral
  have hE₂ (j : Fin k') := standardEisensteinFamily_regularOn hG hi hPt hJoint hν D J' (r J') (hA J') hT
    (hcompare J') (hU J') (πS J') (hπS J') (hK J') hKmax rho hsmooth hcalc hrho (v' j) (b' j) (E' j) DE'
    (hv' j) (hb' j) (hE' j) (hEq' j) e' Sx' (fun x hx => hDE' ⟨x, hx, rfl⟩)
    fZ hZ.isSplitSubtorus.1 hZcentral
  have hFull (t : ℕ) := wavePacketTruncatedIntegrands hG hi hν D hK₀ hρ ((t : ℝ) • v₀) J.roots fZ
    hZ.isSplitSubtorus.1 hZcentral bd (fun z => (aZ z).val) hlog e A hAc hSx c E₁
    (fun j => (hc j).1.continuous) (fun j => (hc j).2)
    (fun j => (hE₁ j).1) (fun j x hx => (hE₁ j).2.1 x hx) (by
      intro j x hx z g
      dsimp only
      rw [← InducedInnerProductIntegrable.map_comp_apply]
      exact (hE₁ j).2.2 x hx (aZ z) g)
  have hFull' (t : ℕ) := wavePacketTruncatedIntegrands hG hi hν D hK₀ hρ ((t : ℝ) • v₀) J'.roots fZ
    hZ.isSplitSubtorus.1 hZcentral bd (fun z => (aZ z).val) hlog e' A' hAc' hSx' c' E₂
    (fun j => (hc' j).1.continuous) (fun j => (hc' j).2)
    (fun j => (hE₂ j).1) (fun j x hx => (hE₂ j).2.1 x hx) (by
      intro j x hx z g
      dsimp only
      rw [← InducedInnerProductIntegrable.map_comp_apply]
      exact (hE₂ j).2.2 x hx (aZ z) g)
  refine ⟨(hFull 0).1, (hFull' 0).1, ?_⟩
  let Tp (t : ℕ) : V T := (t : ℝ) • v₀
  let F₁ (t : ℕ) (j : Fin k) (x : Z[n]) (q₀ : NormOneRationalQuotient F G) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ (Tp t) (fun g => E₁ j x g) q₀.out
  let F₂ (t : ℕ) (j : Fin k') (x : Z[n']) (q₀ : NormOneRationalQuotient F G) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ (Tp t) (fun g => E₂ j x g) q₀.out
  let G₁ (t : ℕ) (p : Z[n] × RationalQuotient F G) : ℂ :=
    truncation hG hi D hK₀ hρ (Tp t) (fun g => ∑ j, c j p.1 * E₁ j p.1 g) p.2.out
  let G₂ (t : ℕ) (p : Z[n'] × RationalQuotient F G) : ℂ :=
    truncation hG hi D hK₀ hρ (Tp t) (fun g => ∑ j, c' j p.1 * E₂ j p.1 g) p.2.out
  let M (t : ℕ) (j : Fin k) (j' : Fin k') (x : Z[n] × Z[n']) : ℂ :=
    wavePacketPairMainTerm hG hi D πS cwS cwS' hK μM eS βS cd ψS ψS' cS cS' j j' (Tp t)
      (imaginaryParameter F _ (e x.1)) (imaginaryParameter F _ (e' x.2))
  have hFib : ∀ᶠ t : ℕ in atTop, ∀ j,
      AEStronglyMeasurable (fun z : Z[n] × NormOneRationalQuotient F G => F₁ t j z.1 z.2)
        ((volume.restrict Sx).prod μQ) ∧
      ∃ B : ℝ, ∀ x ∈ Sx, MemLp (F₁ t j x) 2 μQ ∧ (∫ q₀, ‖F₁ t j x q₀‖ ^ 2 ∂μQ) ≤ B := by
    apply eventually_all.mpr
    intro j
    obtain ⟨C, hC⟩ := fibreEstimate J q (v j) (b j) (E j) DE (hv j) (hb j) (hE j) (hEq j)
      n e Sx hSx (fun x hx => hDE ⟨x, hx, rfl⟩)
    exact (eventually_deep_truncationRay hG hi v₀ hv₀ C).mono fun t ht => hC (Tp t) ht
  have hFib' : ∀ᶠ t : ℕ in atTop, ∀ j,
      AEStronglyMeasurable (fun z : Z[n'] × NormOneRationalQuotient F G => F₂ t j z.1 z.2)
        ((volume.restrict Sx').prod μQ) ∧
      ∃ B : ℝ, ∀ x ∈ Sx', MemLp (F₂ t j x) 2 μQ ∧ (∫ q₀, ‖F₂ t j x q₀‖ ^ 2 ∂μQ) ≤ B := by
    apply eventually_all.mpr
    intro j
    obtain ⟨C, hC⟩ := fibreEstimate J' q' (v' j) (b' j) (E' j) DE' (hv' j) (hb' j) (hE' j) (hEq' j)
      n' e' Sx' hSx' (fun x hx => hDE' ⟨x, hx, rfl⟩)
    exact (eventually_deep_truncationRay hG hi v₀ hv₀ C).mono fun t ht => hC (Tp t) ht
  let Tfreq := equalFrequencyPair A A'
  let Sfreq := Tfreq ⁻¹' (Sx ×ˢ Sx')
  let freqMeasure := (volume : Measure Z[m]).prod (ν₁.prod ν₁')
  have hSfreq : MeasurableSet Sfreq := (isCompact_equalFrequencySupport A A' hSx hSx').measurableSet
  have hcT : Continuous Tfreq := continuous_equalFrequencyPair A A'
  have hmap : MapsTo Tfreq Sfreq (Sx ×ˢ Sx') := fun _ h => h
  have hM (t : ℕ) : AEStronglyMeasurable (fun p =>
      ∑ j, ∑ j', c j (Tfreq p).1 * (starRingEnd ℂ) (c' j' (Tfreq p).2) * M t j j' (Tfreq p))
      (freqMeasure.restrict Sfreq) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j' _ => ?_
    have hMj := aestronglyMeasurable_wavePacketPairMainTerm hG hi D πS cwS cwS' e e' hK μM eS βS cd
      ψS ψS' cS cS' freqMeasure hSfreq Tfreq hcT hmap
      (fun x _ => hDS (mem_range_self (e x))) (fun x _ => hDS' (mem_range_self (e' x)))
      hcS hcS' j j' (Tp t)
    exact (((hc j).1.continuous.comp hcT.fst).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp ((hc' j').1.continuous.comp hcT.snd)).aestronglyMeasurable).mul hMj
  let cmp (p : Z[m] × (Z[n₁] × Z[n₁'])) :=
    ((eS J).symm (e (Tfreq p).1), (eS J').symm (e' (Tfreq p).2))
  have hCcmp := equalFrequencySupport_changeCharts hT bd e e' (eS J) (eS J') A A' hAc hAc' hSx hSx'
    (DE := DE ∩ DS) (DE' := DE' ∩ DS') (fun x hx => ⟨hDE ⟨x, hx, rfl⟩, hDS (mem_range_self (e x))⟩)
    (fun x hx => ⟨hDE' ⟨x, hx, rfl⟩, hDS' (mem_range_self (e' x))⟩)
  have hden := ae_wavePacketPairDenominator_ne_zero hG hi hν D πS cwS cwS' hπS A₀ a₀ r wS hwS
    bd fZ hfZ e e' A A' hAc ν₁ ν₁'
  have hErr (j : Fin k) (j' : Fin k') : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ∀ᵐ p ∂freqMeasure.restrict Sfreq,
        ‖(∫ q₀, F₁ t j (Tfreq p).1 q₀ * (starRingEnd ℂ) (F₂ t j' (Tfreq p).2 q₀) ∂μQ) -
          M t j j' (Tfreq p)‖ ≤ ε t := by
    obtain ⟨δ, hδ, B, t₀, hB⟩ := pairingEstimate J q (v j) (b j) (E j) DE (hv j) (hb j) (hE j) (hEq j)
      (fun S => Fin (nW S)) wS cwS hwS hinjS hsurjS mS (fun S t => ψS S t j)
      (fun S t => cS S t j) DS (fun S t => hψS S t j) (fun S t => hcS S t j) (fun S t => hexpS S t j)
      J' q' (v' j') (b' j') (E' j') DE' (hv' j') (hb' j') (hE' j') (hEq' j')
      (fun S => Fin (nW' S)) wS' cwS' hwS' hinjS' hsurjS' mS' (fun S t => ψS' S t j')
      (fun S t => cS' S t j') DS' (fun S t => hψS' S t j') (fun S t => hcS' S t j')
      (fun S t => hexpS' S t j') 1 (fun _ => v₀) (fun _ => hv₀) (cmp '' Sfreq) hCcmp.1 hCcmp.2
    refine ⟨fun t => B * Real.exp (-(δ * (t : ℝ))), tendsto_truncationRayError B δ hδ, ?_⟩
    have hdeep : ∀ᶠ t : ℕ in atTop, t₀ ≤ (t : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)
    filter_upwards [hdeep] with t ht
    have hmem : ∀ᵐ p ∂freqMeasure.restrict Sfreq, p ∈ Sfreq := ae_restrict_mem hSfreq
    have hden' := ae_restrict_of_ae (s := Sfreq) hden
    filter_upwards [hmem, hden'] with p hp hdp
    have h := hB (fun _ => (t : ℝ)) (fun _ => Nat.cast_nonneg t)
      (by simpa only [Fin.sum_univ_one] using ht) (cmp p) ⟨p, hp, rfl⟩
    have hgood : ∀ S t t', wavePacketPairDenominator hG hi D πS cwS cwS' S t t'
        (imaginaryParameter F _ (eS J (cmp p).1)) (imaginaryParameter F _ (eS J' (cmp p).2)) ≠ 0 := by
      simpa only [cmp, Tfreq, equalFrequencyPair, LinearEquiv.apply_symm_apply] using hdp
    simpa only [Fin.sum_univ_one, cmp, LinearEquiv.apply_symm_apply, F₁, F₂, E₁, E₂, Tp, μQ, M,
      wavePacketPairMainTerm, wavePacketPairDenominator, wavePacketPairExponent] using h.2.2 hgood
  have hLarge : ∀ᶠ t : ℕ in atTop,
      (∀ j, AEStronglyMeasurable (fun z : Z[n] × NormOneRationalQuotient F G => F₁ t j z.1 z.2)
        ((volume.restrict Sx).prod μQ) ∧
        ∃ B : ℝ, ∀ x ∈ Sx, MemLp (F₁ t j x) 2 μQ ∧ (∫ q₀, ‖F₁ t j x q₀‖ ^ 2 ∂μQ) ≤ B) ∧
      (∀ j, AEStronglyMeasurable (fun z : Z[n'] × NormOneRationalQuotient F G => F₂ t j z.1 z.2)
        ((volume.restrict Sx').prod μQ) ∧
        ∃ B : ℝ, ∀ x ∈ Sx', MemLp (F₂ t j x) 2 μQ ∧ (∫ q₀, ‖F₂ t j x q₀‖ ^ 2 ∂μQ) ≤ B) ∧
      (∀ x y q₀, G₁ t (x, H (y, q₀)) = coordinatePhase (A.symm x).2 y * ∑ j, c j x * F₁ t j x q₀) ∧
      (∀ x y q₀, G₂ t (x, H (y, q₀)) = coordinatePhase (A'.symm x).2 y * ∑ j, c' j x * F₂ t j x q₀) ∧
      AEStronglyMeasurable (fun p =>
        ∑ j, ∑ j', c j (Tfreq p).1 * (starRingEnd ℂ) (c' j' (Tfreq p).2) * M t j j' (Tfreq p))
        (freqMeasure.restrict Sfreq) := by
    filter_upwards [hFib, hFib'] with t ht ht'
    refine ⟨ht, ht', ?_, ?_, hM t⟩
    · intro x y q₀
      rw [hHout, hsZ]
      exact (hFull t).2.2 x y q₀
    · intro x y q₀
      rw [hHout, hsZ]
      exact (hFull' t).2.2 x y q₀
  have hPair := wavePacketApproximatePairingLimit (atTop : Filter ℕ) ν₁ ν₁' μG μQ
    H.toMeasurableEquiv A A' hHmeas hAvol hAvol' Sx Sx' hSx hSx' c c'
    (fun j => (hc j).1.continuous) (fun j => (hc' j).1.continuous) (fun j => (hc j).2) (fun j => (hc' j).2)
    F₁ F₂ G₁ G₂ M _ hLarge hErr hLim
  have htr₁ (t : ℕ) : trunc t f = fun y => ∫ x, G₁ t (x, y) ∂(spectralMeasure n) :=
    funext (hFull t).2.1
  have htr₂ (t : ℕ) : trunc t f' = fun y => ∫ x, G₂ t (x, y) ∂(spectralMeasure n') :=
    funext (hFull' t).2.1
  simpa only [htr₁, htr₂] using hPair

/-- The standard-parabolic analytic inputs imply the local wave-packet inner product formula
after transport of the standard limit to the given parabolic presentations. -/
def LocalWavePacketInnerProductFromStandardInputsStatement : Prop :=
  LocalTruncatedEisensteinFamilyUniformInnerProductStatement →
  WavePacketMainTermLimitStatement →
  EisensteinPointwiseContinuationStatement.{0} →
  EisensteinJointRootHyperplaneStatement.{0} →
  IntertwiningSquareIntegrableExpansionStatement →
  TruncatedWavePacketStandardizationStatement →
  LocalWavePacketInnerProductStatement

theorem localWavePacketInnerProduct_of_standardInputs :
    LocalWavePacketInnerProductFromStandardInputsStatement := by
  intro hUniform hMain hPointwise hJoint hExpansion hStandardize
  exact localWavePacketSomeCompactChange
    (localWavePacketSectionSomeCompact_of_limit
      (hStandardize
        (truncatedStandardWavePacketLimitReduction hUniform hMain hPointwise hJoint hExpansion)))

end Langlands.Global
