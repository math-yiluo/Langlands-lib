import Langlands.Analysis.Local.OpenImageKernelWeilData
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Global.SimilitudeNormMultiplierSplit
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Global.SimilitudeSliceRationalImage
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Weil factorization for the two norm-multiplier slice maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.QuotientIntegration
  Topology
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

private local instance sliceT2 : T2Space σ.SlicePoints := σ.slicePoints_t2Space

private local instance sliceLocallyCompact : LocallyCompactSpace σ.SlicePoints :=
  σ.slicePoints_locallyCompactSpace

private local instance sliceSecondCountable : SecondCountableTopology σ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (σ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology σ ℝ
  let : SecondCountableTopology σ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (σ.realSlice : Set (σ.Points ℝ))
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (σ.realSlice × σ.FiniteAdelicPoints))

private local instance rationalSliceDiscrete [Nontrivial B] :
    DiscreteTopology σ.rationalSliceSubgroup :=
  SetLike.isDiscrete_iff_discreteTopology.mp σ.isDiscrete_rationalSliceSubgroup

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "T" => σ.rationalNormMultiplierNormOne hσ
local notation "Δ" => σ.rationalNormMultiplierSubgroup hσ

/-- The shared target of the norm and multiplier maps is a torus over ℚ. -/
theorem rationalNormMultiplierGroupScheme_isTorus : IsTorus D := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierGroupScheme_isTorus ℚ σ.rationalFixedCenter
    (RationalCenter B) (reducedDegree (RationalCenter B) B)

instance rationalNormMultiplierGroupScheme_isAffine : IsAffine (D).X.left := by
  let := (σ.rationalNormMultiplierGroupScheme_isTorus hσ).relativeTorus.isAffineHom
  exact isAffine_of_isAffineHom (D).X.hom

instance rationalNormMultiplierGroupScheme_locallyOfFiniteType :
    LocallyOfFiniteType (D).X.hom := by
  let := (σ.rationalNormMultiplierGroupScheme_isTorus hσ).relativeTorus.smooth
  infer_instance

/-- The adelic target is commutative, with its original group operations. -/
instance rationalNormMultiplierAdelicCommGroup : CommGroup (AdelicGroupPoints ℚ D) := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  let e := restrictedNormMultiplierAffinePointsEquiv (k := ℚ) (F := σ.rationalFixedCenter)
    (E := RationalCenter B) (reducedDegree (RationalCenter B) B)
    (CommAlgCat.of ℚ (AdeleRing (𝓞 ℚ) ℚ))
  let g : Group (AdelicGroupPoints ℚ D) := inferInstance
  refine { g with mul_comm := fun x y => e.injective ?_ }
  exact (e.map_mul x y).trans ((mul_comm (e x) (e y)).trans (e.map_mul y x).symm)

instance rationalNormMultiplierNormOne_locallyCompact : LocallyCompactSpace T :=
  (isClosed_characterNormOne ℚ D (σ.rationalNormMultiplierCharacter hσ)).locallyCompactSpace

instance rationalNormMultiplierNormOne_secondCountable : SecondCountableTopology T :=
  TopologicalSpace.Subtype.secondCountableTopology (T : Set (AdelicGroupPoints ℚ D))

/-- The rational subgroup of the multiplier norm kernel is discrete. -/
theorem isDiscrete_rationalNormMultiplierSubgroup : IsDiscrete (Δ : Set T) := by
  have hd : IsDiscrete ((fun x : T => (x : AdelicGroupPoints ℚ D)) ⁻¹'
      (rationalSubgroup ℚ D : Set (AdelicGroupPoints ℚ D))) :=
    (isDiscrete_rationalSubgroup ℚ D).preimage
      continuous_subtype_val.continuousOn Subtype.val_injective
  apply hd.mono
  rintro x ⟨q, rfl⟩
  exact ⟨q, rfl⟩

instance rationalNormMultiplierSubgroup_discrete : DiscreteTopology Δ :=
  SetLike.isDiscrete_iff_discreteTopology.mp (σ.isDiscrete_rationalNormMultiplierSubgroup hσ)

section Factorization

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => σ.hermitianTwist a ha
local notation "G" => SchemeModel.groupScheme b σ
local notation "G'" => SchemeModel.groupScheme b (τ)
local notation "f" => AdelicGroupPoints.map ℚ G D (σ.rationalNormMultiplierHom b hσ)
local notation "f'" => AdelicGroupPoints.map ℚ G' D (σ.rationalTwistNormMultiplierHom b hσ a ha)
local notation "p" => σ.rationalNormMultiplierSliceMap b hσ
local notation "p'" => σ.rationalTwistNormMultiplierSliceMap b hσ a ha
local notation "Γ" => σ.rationalSliceSubgroup
local notation "Γ'" => rationalSliceSubgroup (σ.hermitianTwist a ha)

set_option maxHeartbeats 1500000 in
/-- If the two full adelic homomorphisms are open and meet every rational target coset,
both slice covolumes factor using the same counting quotient measure on the target.
The kernel measures have the Weil normalization for the specified target Haar. -/
theorem rationalNormMultiplierSlice_measure_univ_factorizations
    (hopen : IsOpenMap f) (hopen' : IsOpenMap f')
    (hcover : ∀ y : AdelicGroupPoints ℚ D, ∃ x : AdelicGroupPoints ℚ G,
      y * (f x)⁻¹ ∈ rationalSubgroup ℚ D)
    (hcover' : ∀ y : AdelicGroupPoints ℚ D, ∃ x : AdelicGroupPoints ℚ G',
      y * (f' x)⁻¹ ∈ rationalSubgroup ℚ D)
    {m : Measure σ.SlicePoints} [m.IsHaarMeasure]
    {m' : Measure (τ).SlicePoints} [m'.IsHaarMeasure]
    {ν : Measure (LeftQuotient Γ)} {ν' : Measure (LeftQuotient Γ')}
    (hν : IsCompatible Γ m Measure.count ν) (hν' : IsCompatible Γ' m' Measure.count ν')
    (μD : Measure T) [μD.IsHaarMeasure] :
    ∃ νD : Measure (LeftQuotient Δ), IsCompatible Δ μD Measure.count νD ∧
      ∃ (w : OpenImageKernelWeilData (p).toMonoidHom Γ m μD)
        (w' : OpenImageKernelWeilData (p').toMonoidHom Γ' m' μD),
        ν Set.univ = w.rationalQuotientMeasure Set.univ * νD Set.univ ∧
        ν' Set.univ = w'.rationalQuotientMeasure Set.univ * νD Set.univ := by
  let χ := σ.rationalNormMultiplierCharacter hσ
  have hp : IsOpenMap p := σ.isOpenMap_sliceMapOfCharacter b
    (σ.rationalNormMultiplierHom b hσ) χ (σ.rationalNormMultiplierHom_comp_character b hσ) hopen
  have hp' : IsOpenMap p' := (τ).isOpenMap_sliceMapOfCharacter b
    (σ.rationalTwistNormMultiplierHom b hσ a ha) χ
      (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha) hopen'
  have hc : ∀ y : T, ∃ x : σ.SlicePoints, y * (p x)⁻¹ ∈ Δ :=
    σ.exists_mul_sliceMapOfCharacter_inv_mem_rationalSubgroup b
      (σ.rationalNormMultiplierHom b hσ) χ (σ.rationalNormMultiplierHom_comp_character b hσ) hcover
  have hc' : ∀ y : T, ∃ x : (τ).SlicePoints, y * (p' x)⁻¹ ∈ Δ :=
    (τ).exists_mul_sliceMapOfCharacter_inv_mem_rationalSubgroup b
      (σ.rationalTwistNormMultiplierHom b hσ a ha) χ
        (σ.rationalTwistNormMultiplierHom_comp_character b hσ a ha) hcover'
  obtain ⟨νD, hνD⟩ := compatibleMeasureExists_counting Δ μD
  let w := openImageKernelWeilData (μD := μD) (p).toMonoidHom Γ (p).continuous hp hν
  let w' := openImageKernelWeilData (μD := μD) (p').toMonoidHom Γ' (p').continuous hp' hν'
  exact ⟨νD, hνD, w, w',
    OpenImageKernelWeilData.measure_univ (p).toMonoidHom Γ w Δ (p).continuous hp
      (σ.map_rationalSliceSubgroup_normMultiplier b hσ) hc hν hνD,
    OpenImageKernelWeilData.measure_univ (p').toMonoidHom Γ' w' Δ (p').continuous hp'
      (σ.map_rationalSliceSubgroup_twistNormMultiplier b hσ a ha) hc' hν' hνD⟩

end Factorization

end Langlands.Shimura.AlgebraInvolution
