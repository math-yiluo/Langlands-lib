import Langlands.Group.GL.ConjugatedBlockRadicalMeasure
import Langlands.Group.GL.DiagonalLevi
import Langlands.Representation.NormalizedIntertwining.WeylRadicalTransport

/-! # Product measures for the radical coordinates in Weyl exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory
open scoped ENNReal

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

variable (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

/-- The product of the reverse Weyl representative with the forward one. -/
def reverseWeylProduct : GeneralLinear n F.Carrier :=
  weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ * weylRepresentative B σ

/-- The product of the two Weyl representatives belongs to the standard Levi. -/
theorem reverseWeylProduct_mem_leviSubgroup :
    reverseWeylProduct (F := F) B σ ∈ B.leviSubgroup F.Carrier := by
  let τ := B.blockPermutation σ⁻¹
  let d (i : Fin n) := titsDiagonalEntry F τ.symm (τ i) * titsDiagonalEntry F τ i
  have hd (i : Fin n) : d i * d i = 1 := by
    rw [show d i = titsDiagonalEntry F τ.symm (τ i) * titsDiagonalEntry F τ i from rfl,
      mul_mul_mul_comm, titsDiagonalEntry_mul_self, titsDiagonalEntry_mul_self, mul_one]
  let a (i : Fin n) : F.Carrierˣ := ⟨d i, d i, hd i, hd i⟩
  refine ⟨B.diagonalLevi F.Carrier a, ?_⟩
  rw [BlockShape.leviEmbedding_diagonalLevi F.Carrier B]
  apply Units.ext
  change ((BlockShape.singletons n).leviEmbedding F.Carrier
    (BlockShape.singletonLevi F.Carrier a)).val = (reverseWeylProduct (F := F) B σ).val
  rw [BlockShape.leviEmbedding_singletonLevi_val, reverseWeylProduct,
    weylRepresentative_reverse]
  exact (titsLift_symm_mul_val (F := F) τ).symm

private theorem reverseRadical_map :
    ((permutedShape (permutedShape B σ) σ⁻¹).unipotentSubgroup F.Carrier).map
        (MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹).toMonoidHom =
      B.unipotentSubgroup F.Carrier := by
  rw [permutedShape_reverse]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier
      ((B.leviSubgroup F.Carrier).inv_mem (reverseWeylProduct_mem_leviSubgroup B σ)))

/-- The scalar coordinates of the upper blocks shared by the two radicals. -/
abbrev CommonRadicalCoordinates :=
  (permutedShape B σ).RadicalPatternEntries (sourceNoninversion (permutedShape B σ) σ)

/-- The common radical points in the source general linear group. -/
def commonRadicalPoint (x : CommonRadicalCoordinates B σ → F.Carrier) :
    GeneralLinear n F.Carrier :=
  MulAut.conj (weylRepresentative B σ)⁻¹
    (scalarRadicalPattern (permutedShape B σ) (sourceNoninversion (permutedShape B σ) σ) x)

/-- The forward inversion radical points in the source general linear group. -/
def forwardRadicalPoint (x : InversionCoordinates B σ → F.Carrier) :
    GeneralLinear n F.Carrier :=
  MulAut.conj (weylRepresentative B σ)⁻¹ (inversionRadical B σ x)

/-- The reverse inversion radical points in the source general linear group. -/
def reverseRadicalPoint
    (x : InversionCoordinates (permutedShape B σ) σ⁻¹ → F.Carrier) :
    GeneralLinear n F.Carrier :=
  MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹
    (inversionRadical (permutedShape B σ) σ⁻¹ x)

private theorem scalarRadicalPattern_mem (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (x : A.RadicalPatternEntries P → F.Carrier) :
    scalarRadicalPattern A P x ∈ A.unipotentSubgroup F.Carrier :=
  ⟨_, A.radicalMatrix_mem_unipotentRadical F.Carrier _, rfl⟩

private theorem commonRadicalPoint_reverse (x : CommonRadicalCoordinates B σ → F.Carrier) :
    commonRadicalPoint B σ x =
      MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹
        (scalarRadicalPattern ((permutedShape B σ).permute σ)
          (targetNoninversion (permutedShape B σ) σ)
          (signedNoninversionReindex (permutedShape B σ) σ x)) := by
  refine Eq.trans ?_ (congrArg (MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹)
    (titsLift_conj_scalarRadicalPattern (permutedShape B σ) σ x))
  change MulAut.conj (weylRepresentative B σ)⁻¹ _ =
    MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹
      (weylRepresentative (permutedShape B σ) σ⁻¹ * _ *
        (weylRepresentative (permutedShape B σ) σ⁻¹)⁻¹)
  simp only [MulAut.conj_apply, reverseWeylProduct]
  group

theorem commonRadicalPoint_mem_source (x : CommonRadicalCoordinates B σ → F.Carrier) :
    commonRadicalPoint B σ x ∈ B.unipotentSubgroup F.Carrier := by
  rw [commonRadicalPoint_reverse, ← reverseRadical_map B σ]
  exact Subgroup.mem_map_of_mem _
    (scalarRadicalPattern_mem _ _ (signedNoninversionReindex (permutedShape B σ) σ x))

theorem commonRadicalPoint_mem_target (x : CommonRadicalCoordinates B σ → F.Carrier) :
    commonRadicalPoint B σ x ∈ targetRadical F B σ :=
  Subgroup.mem_map_of_mem _ (scalarRadicalPattern_mem _ _ x)

theorem reverseRadicalPoint_mem_source
    (x : InversionCoordinates (permutedShape B σ) σ⁻¹ → F.Carrier) :
    reverseRadicalPoint B σ x ∈ B.unipotentSubgroup F.Carrier := by
  exact (reverseRadical_map (F := F) B σ) ▸ Subgroup.mem_map_of_mem
    (MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹).toMonoidHom
    (inversionRadical_mem (F := F) (B := permutedShape B σ) σ⁻¹ x)

section Measure

variable [TopologicalSpace F.Carrier] [IsTopologicalRing F.Carrier] [MeasurableSpace F.Carrier]

private local instance : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
private local instance : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

private local instance (A : BlockShape n) : MeasurableSpace (A.unipotentRadical F.Carrier) := borel _
private local instance (A : BlockShape n) : BorelSpace (A.unipotentRadical F.Carrier) := ⟨rfl⟩

private local instance (U : Subgroup (GeneralLinear n F.Carrier)) : MeasurableSpace U := borel _
private local instance (U : Subgroup (GeneralLinear n F.Carrier)) : BorelSpace U := ⟨rfl⟩

/-- The scaled entry measure carried from the twice-permuted shape to the source radical. -/
def sourceRadicalMeasure (μ : Measure F.Carrier) (d : ℝ≥0∞) :
    Measure (B.unipotentSubgroup F.Carrier) :=
  (permutedShape (permutedShape B σ) σ⁻¹).conjugatedRadicalMeasure F.Carrier
    (reverseWeylProduct (F := F) B σ)⁻¹ _ (reverseRadical_map B σ) μ d

/-- The scaled entry measure carried from the permuted shape to the target radical. -/
def targetRadicalMeasure (μ : Measure F.Carrier) (d : ℝ≥0∞) : Measure (targetRadical F B σ) :=
  (permutedShape B σ).conjugatedRadicalMeasure F.Carrier (weylRepresentative B σ)⁻¹ _ rfl μ d

private theorem continuous_scalarRadicalPattern (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] : Continuous (scalarRadicalPattern (F := F) A P) := by
  have hCurry : Continuous (A.radicalPatternCurry F.Carrier P) := by
    refine continuous_pi fun ij => continuous_matrix fun a b => ?_
    exact continuous_apply (⟨ij, (a, b)⟩ : A.RadicalPatternEntries P)
  rw [funext (scalarRadicalPattern_eq_radicalPattern (F := F) A P)]
  exact continuous_subtype_val.comp (continuous_subtype_val.comp
    ((A.continuous_radicalPattern F.Carrier P).comp hCurry))

variable [SecondCountableTopology F.Carrier] [BorelSpace F.Carrier]

theorem measurable_commonRadicalPoint : Measurable (commonRadicalPoint (F := F) B σ) := by
  exact ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable

theorem measurable_forwardRadicalPoint : Measurable (forwardRadicalPoint (F := F) B σ) := by
  exact ((continuous_const.mul (continuous_scalarRadicalPattern (F := F) (permutedShape B σ)
    (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1))).mul continuous_const).measurable

theorem measurable_reverseRadicalPoint : Measurable (reverseRadicalPoint (F := F) B σ) := by
  let A := permutedShape (permutedShape B σ) σ⁻¹
  let e : Equiv.Perm (Fin A.length) := σ
  exact ((continuous_const.mul (continuous_scalarRadicalPattern (F := F) A
    (fun ij => e ij.val.2 < e ij.val.1))).mul continuous_const).measurable

variable [LocallyCompactSpace F.Carrier]

local instance : SecondCountableTopology (GeneralLinear n F.Carrier) := by
  let M := Matrix (Fin n) (Fin n) F.Carrier
  let : SecondCountableTopology M :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F.Carrier))
  let : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact (Units.isEmbedding_embedProduct (M := M)).secondCountableTopology

private theorem map_complementaryScalarPatterns (A : BlockShape n)
    (g : GeneralLinear n F.Carrier) (U : Subgroup (GeneralLinear n F.Carrier))
    (hU : (A.unipotentSubgroup F.Carrier).map (MulAut.conj g).toMonoidHom = U)
    (P : A.UpperPair → Prop) [DecidablePred P] (reverse : Bool)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (d : ℝ≥0∞) :
    ((d • Measure.pi fun _ : A.RadicalPatternEntries (fun ij => ¬P ij) => μ).prod
        (Measure.pi fun _ : A.RadicalPatternEntries P => μ)).map
        (fun z =>
          let a := MulAut.conj g (scalarRadicalPattern A (fun ij => ¬P ij) z.1)
          let b := MulAut.conj g (scalarRadicalPattern A P z.2)
          bif reverse then a * b else b * a) =
      (A.conjugatedRadicalMeasure F.Carrier g U hU μ d).map Subtype.val := by
  let ν₀ := Measure.pi fun _ : A.RadicalPatternEntries (fun ij => ¬P ij) => μ
  let ν := Measure.pi fun _ : A.RadicalPatternEntries P => μ
  let e (u : A.unipotentRadical F.Carrier) := g * u.val.val * g⁻¹
  have he : Measurable e :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).measurable
  have hE : MeasurePreserving e (A.radicalEntryMeasure F.Carrier μ)
      ((A.radicalEntryMeasure F.Carrier μ).map e) := ⟨he, rfl⟩
  have hShear := A.measurePreserving_radicalEntryPattern_mul F.Carrier P reverse μ
  have hSwap := Measure.measurePreserving_swap (μ := ν₀) (ν := ν)
  have h := hE.comp (hShear.comp hSwap)
  have hMap := (h.smul_measure d).map_eq
  rw [← Measure.prod_smul_left] at hMap
  rw [A.map_conjugatedRadicalMeasure_val F.Carrier g U hU μ d, ← hMap]
  congr 1
  funext z
  cases reverse <;>
    simp only [Function.comp_apply, Prod.swap, Bool.cond_false, Bool.cond_true, e,
      scalarRadicalPattern_eq_radicalPattern, MulAut.conj_apply, Subgroup.coe_mul] <;> group

variable (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (d : ℝ≥0∞)

/-- Multiply the shared coordinates by the forward inversion coordinates. -/
theorem targetRadicalMeasure_map_common_mul_forward :
    (targetRadicalMeasure B σ μ d).map Subtype.val =
      ((d • Measure.pi fun _ : CommonRadicalCoordinates B σ => μ).prod
        (Measure.pi fun _ : InversionCoordinates B σ => μ)).map
        (fun z => commonRadicalPoint B σ z.1 * forwardRadicalPoint B σ z.2) :=
  (map_complementaryScalarPatterns (permutedShape B σ) (weylRepresentative B σ)⁻¹
    (targetRadical F B σ) rfl (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1) true μ d).symm

/-- Multiply the forward inversion coordinates by the shared coordinates. -/
theorem targetRadicalMeasure_map_forward_mul_common :
    (targetRadicalMeasure B σ μ d).map Subtype.val =
      ((Measure.pi fun _ : InversionCoordinates B σ => μ).prod
        (d • Measure.pi fun _ : CommonRadicalCoordinates B σ => μ)).map
        (fun z => forwardRadicalPoint B σ z.1 * commonRadicalPoint B σ z.2) := by
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let ν₀ := d • Measure.pi fun _ : CommonRadicalCoordinates B σ => μ
  have hfun : Measurable
      (fun z : (CommonRadicalCoordinates B σ → F.Carrier) × (InversionCoordinates B σ → F.Carrier) =>
        forwardRadicalPoint B σ z.2 * commonRadicalPoint B σ z.1) :=
    ((measurable_forwardRadicalPoint B σ).comp measurable_snd).mul
      ((measurable_commonRadicalPoint B σ).comp measurable_fst)
  have hSwap := (Measure.measurePreserving_swap (μ := ν) (ν := ν₀)).map_eq
  calc
    _ = (ν₀.prod ν).map (fun z => forwardRadicalPoint B σ z.2 * commonRadicalPoint B σ z.1) :=
      (map_complementaryScalarPatterns (permutedShape B σ) (weylRepresentative B σ)⁻¹
        (targetRadical F B σ) rfl (fun ij => σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1) false μ d).symm
    _ = _ := by
      rw [← hSwap, Measure.map_map hfun measurable_swap]
      rfl

/-- Multiply the shared coordinates by the reverse inversion coordinates. -/
theorem sourceRadicalMeasure_map_common_mul_reverse [μ.IsNegInvariant] :
    (sourceRadicalMeasure B σ μ d).map Subtype.val =
      ((d • Measure.pi fun _ : CommonRadicalCoordinates B σ => μ).prod
        (Measure.pi fun _ : InversionCoordinates (permutedShape B σ) σ⁻¹ => μ)).map
        (fun z => commonRadicalPoint B σ z.1 * reverseRadicalPoint B σ z.2) := by
  let A := permutedShape B σ
  let A' := A.permute σ
  let e : Equiv.Perm (Fin A'.length) := σ
  let P (ij : A'.UpperPair) : Prop := e ij.val.2 < e ij.val.1
  let ν' := Measure.pi fun _ : A'.RadicalPatternEntries P => μ
  let f (z : (A'.RadicalPatternEntries (fun ij => ¬P ij) → F.Carrier) ×
      (A'.RadicalPatternEntries P → F.Carrier)) :=
    MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹
        (scalarRadicalPattern A' (fun ij => ¬P ij) z.1) *
      reverseRadicalPoint B σ z.2
  have hf : Measurable f := by
    have h₀ : Measurable
        (fun x => MulAut.conj (reverseWeylProduct (F := F) B σ)⁻¹
          (scalarRadicalPattern A' (fun ij => ¬P ij) x)) :=
      ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
    exact (h₀.comp measurable_fst).mul ((measurable_reverseRadicalPoint B σ).comp measurable_snd)
  have hT := (measurePreserving_signedNoninversionReindex μ A σ).prod
    (MeasurePreserving.id ν')
  have hMap := (hT.smul_measure d).map_eq
  simp only [← Measure.prod_smul_left] at hMap
  have hShear := map_complementaryScalarPatterns A'
    (reverseWeylProduct (F := F) B σ)⁻¹ (B.unipotentSubgroup F.Carrier)
    (reverseRadical_map (F := F) B σ) P true μ d
  refine hShear.symm.trans ?_
  change ((d • Measure.pi fun _ : A'.RadicalPatternEntries (fun ij => ¬P ij) => μ).prod ν').map f = _
  refine (congrArg (Measure.map f) hMap.symm).trans ?_
  rw [Measure.map_map hf hT.measurable]
  congr 1
  funext z
  exact congrArg (· * reverseRadicalPoint B σ z.2) ((commonRadicalPoint_reverse B σ z.1).symm)

end Measure

end Langlands.NormalizedIntertwining
