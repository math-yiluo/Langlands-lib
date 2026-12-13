import Langlands.AllFieldBZ.Representation.Geometric.ParabolicOrbitHaarComparison
import Langlands.AllFieldBZ.Group.GL.BlockIwahoriBasis
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Representation.Jacquet.IwahoriModulusIndex

/-! # Block scalar cells in the central quotient of GL -/
noncomputable section
namespace Langlands.AllFieldBZ.WeakBlock
open MeasureTheory MeasureTheory.Measure Langlands.GeneralLinear Langlands.Jacquet
open scoped NNReal ENNReal
universe u
variable {F : LocalFieldPackage.{u}} (T : F.TopologicalData) {n : ℕ}
  (C : GeneralLinear.BlockShape n)

/-- The Haar modulus of conjugation by an embedded Levi element on the ambient
upper block radical is the explicit block modulus. -/
theorem closedNormalizerCharacter_unipotentSubgroup_eq_leviModulus (l : C.Levi F.Carrier)
    (g : Subgroup.normalizer (C.unipotentSubgroup F.Carrier : Set (GeneralLinear n F.Carrier)))
    (hg : (g : GeneralLinear n F.Carrier) = C.leviEmbedding F.Carrier l) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    HaarModulus.closedNormalizerCharacter (C.unipotentSubgroup F.Carrier)
        (C.isClosed_unipotentSubgroup F.Carrier) g = T.leviModulus C l := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.unipotentRadicalLocallyCompactSpace C
  let : LocallyCompactSpace (C.unipotentSubgroup F.Carrier) :=
    (C.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace
  let : MeasurableSpace (C.unipotentRadical F.Carrier) := borel _
  let : BorelSpace (C.unipotentRadical F.Carrier) := ⟨rfl⟩
  let : MeasurableSpace (C.unipotentSubgroup F.Carrier) := borel _
  let : BorelSpace (C.unipotentSubgroup F.Carrier) := ⟨rfl⟩
  let a := HaarModulus.normalizerConj (C.unipotentRadical F.Carrier)
    ⟨C.leviInParabolic F.Carrier l, by
      rw [Subgroup.normalizer_eq_top]
      trivial⟩
  let b := HaarModulus.normalizerConj (C.unipotentSubgroup F.Carrier) g
  have hc := Langlands.Geometric.haarChar_eq_of_conjugacy (C.unipotentRadicalAmbientEquiv F.Carrier)
    a b (by
      intro u
      apply Subtype.ext
      show _ = (g : GeneralLinear n F.Carrier) * _ * (g : GeneralLinear n F.Carrier)⁻¹
      rw [hg]
      rfl)
  apply Units.ext
  change mulEquivHaarChar b = (T.leviModulus C l : ℝ≥0)
  rw [← hc, mulEquivHaarChar_eq haar a]
  have hscale : (haar : Measure (C.unipotentRadical F.Carrier)).map a =
      ((T.leviModulus C l : ℝ≥0)⁻¹) • haar := by
    have ha : (a : C.unipotentRadical F.Carrier → C.unipotentRadical F.Carrier) =
        C.leviAction F.Carrier l := by
      funext u
      apply Subtype.ext
      rfl
    rw [ha]
    exact glBlockModulusHaar F T n C haar l
  have hs := mul_haarScalarFactor_smul
    (haar : Measure (C.unipotentRadical F.Carrier)) haar
    (c := (T.leviModulus C l : ℝ≥0)⁻¹) (inv_ne_zero (Units.ne_zero _))
  rw! [hscale]
  rw [haarScalarFactor_self] at hs
  exact ((inv_mul_eq_one₀ (Units.ne_zero _)).mp hs).symm

theorem factor :
    letI := T.topology
    ∀ {K : OpenSubgroup (GeneralLinear n F.Carrier)},
      C.HasBlockIwahoriFactorization_allFieldBZ T K →
      ∀ k ∈ K, ∃ l ∈ K.toSubgroup ⊓ C.oppositeUnipotentSubgroup F.Carrier,
        ∃ m ∈ K.toSubgroup ⊓ C.leviSubgroup F.Carrier,
        ∃ u ∈ K.toSubgroup ⊓ C.unipotentSubgroup F.Carrier, k = l * m * u := by
  let := T.topology
  intro K h k hk
  obtain ⟨⟨l,m,u⟩, he⟩ := h.1.2 ⟨k,hk⟩
  exact ⟨_, l.property, _, m.property, _, u.property, congrArg Subtype.val he.symm⟩

theorem scalar_comm (a : Fin C.length → F.Carrierˣ) :
    ∀ m ∈ C.leviSubgroup F.Carrier, m * C.blockScalar F.Carrier a = C.blockScalar F.Carrier a * m := by
  rintro _ ⟨m,rfl⟩
  exact (map_mul (C.leviEmbedding F.Carrier) m (C.blockScalarLevi F.Carrier a)).symm.trans
    ((congrArg (C.leviEmbedding F.Carrier) (C.blockScalarLevi_commute F.Carrier a m).symm).trans
      (map_mul _ _ _))

theorem weak (a : Fin C.length → F.Carrierˣ) (ha : C.IsWeaklyContracting_allFieldBZ T a) :
    letI := T.topology
    ∀ {K : OpenSubgroup (GeneralLinear n F.Carrier)},
      C.HasBlockIwahoriFactorization_allFieldBZ T K →
      IsWeakIwahoriContraction K (C.unipotentSubgroup F.Carrier) (C.leviSubgroup F.Carrier)
        (C.oppositeUnipotentSubgroup F.Carrier) (C.blockScalar F.Carrier a) := by
  let := T.topology
  intro K hf
  refine ⟨C.blockScalar_mem_leviSubgroup F.Carrier a, (hf.2 a ha).1, ?_, (hf.2 a ha).2⟩
  intro m hm
  rwa [mul_assoc, scalar_comm C a m hm.2, inv_mul_cancel_left]

/-- The factor in the volume of a block scalar cell is the inverse explicit modulus. -/
theorem volume (a : Fin C.length → F.Carrierˣ) (ha : C.IsWeaklyContracting_allFieldBZ T a) :
    letI := T.topology
    let G := GeneralLinear n F.Carrier
    ∀ {K : OpenSubgroup G}, IsCompact (K : Set G) →
      C.HasBlockIwahoriFactorization_allFieldBZ T K →
      ∀ [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
      (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
      μ (centralCell K (C.blockScalar F.Carrier a)) =
        ENNReal.ofReal (((T.leviModulus C (C.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ)⁻¹) *
          μ (QuotientGroup.mk '' (K : Set G)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearTopologicalGroup n
  dsimp only
  intro K hK hf _ _ μ _
  have hw := weak T C a ha hf
  have hN := C.isClosed_unipotentSubgroup F.Carrier
  have hMN := C.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier
  have hi := closedNormalizerCharacter_mul_iwahoriIndex hK hN (hMN hw.mem_levi) hw.upper
  rw [closedNormalizerCharacter_unipotentSubgroup_eq_leviModulus T C
    (C.blockScalarLevi F.Carrier a) _ rfl] at hi
  have he := (mul_eq_one_iff_inv_eq₀ (Units.ne_zero _)).mp hi
  rw [measure_centralCell μ (factor T C hf) _ _ hMN
    (C.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F.Carrier)
    (scalar_comm C a) hK hN hw]
  · rw [← NNReal.coe_inv, he, NNReal.coe_natCast, ENNReal.ofReal_natCast]
  · intro l hl m hm u hu l' hl' m' hm' u' hu' heq
    have h := C.iwahoriProduct_injective F.Carrier ⊤
      (a₁ := (⟨l,trivial,hl⟩,⟨m,trivial,hm⟩,⟨u,trivial,hu⟩))
      (a₂ := (⟨l',trivial,hl'⟩,⟨m',trivial,hm'⟩,⟨u',trivial,hu'⟩)) (Subtype.ext heq)
    exact ⟨congrArg (fun x => x.1.val) h, congrArg (fun x => x.2.1.val) h,
      congrArg (fun x => x.2.2.val) h⟩
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rintro _ ⟨z,rfl⟩
    refine ⟨C.blockScalarLevi F.Carrier (fun _ => z), ?_⟩
    change C.blockScalar F.Carrier _ = _
    apply Units.ext
    rw [C.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

end Langlands.AllFieldBZ.WeakBlock
