import Langlands.BaseChange.SupercuspidalWindowCoefficientCuspFormStatement
import Langlands.AllField.Representation.GodementJacquet.SupercuspidalCoefficientTests
import Langlands.AllField.Group.GL.UnramifiedCharacter
import Langlands.AllField.LocalField.SmoothCharacterNormProof
import Langlands.Group.GL.BlockDeterminant
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Mathlib.MeasureTheory.Group.Integral

/-!
# Cut-off coefficients of supercuspidal representations are cusp forms

The inverse coefficient has compact support on each determinant norm-order fiber. On a
translated unipotent radical the determinant weight is constant, and the integral of the
inverse coefficient factors through a zero Jacquet quotient.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory _root_.Topology

universe u v uW

section NormOrder

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [Algebra F E] [Module.Finite F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]

private def normOrderUnits (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (E : Type v) [Field E] [Algebra F E] :
    Eˣ →* Multiplicative ℤ :=
  (LocalFieldData.ofInstances F).ordUnits.comp (Units.map (Algebra.norm F : E →* F))

private theorem ker_normOrderUnits [ValuativeRel E] [IsNonarchimedeanLocalField E] :
    (normOrderUnits F E).ker = (LocalFieldData.ofInstances E).normalizedAbsUnits.ker := by
  let TF := LocalFieldData.ofInstances F
  let TE := LocalFieldData.ofInstances E
  let N := normOrderUnits F E
  let K := TE.ordUnits.ker
  change N.ker = TE.normalizedAbsUnits.ker
  rw [← TE.ker_ordUnits]
  have hN : IsOpen (N.ker : Set Eˣ) := by
    change IsOpen ((Units.map (Algebra.norm F : E →* F)) ⁻¹' (TF.ordUnits.ker : Set Fˣ))
    rw [TF.ker_ordUnits]
    exact TF.isOpen_ker_normalizedAbsUnits.preimage
      ((continuous_algebraNorm_of_isModuleTopology (F := F) (E := E)).units_map
        (Algebra.norm F : E →* F))
  have hK : IsCompact (K : Set Eˣ) := by
    have he : (K : Set Eˣ) = {a : Eˣ | TE.normalizedAbs (a : E) = 1} :=
      Set.ext fun a => TE.ord_eq_zero_iff_normalizedAbs a
    rw [he]
    exact TE.isCompact_normalizedAbs_eq_one_units
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U := N.ker.subgroupOf K
  have hU : IsOpen (U : Set K) := Subgroup.subgroupOf_isOpen K N.ker hN
  have : Finite (K ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hKU : K ≤ N.ker := by
    intro a ha
    have hp := U.pow_index_mem (⟨a, ha⟩ : K)
    have hn : N a ^ U.index = 1 := by
      simpa only [U, Subgroup.mem_subgroupOf, Subgroup.coe_pow, MonoidHom.mem_ker,
        map_pow] using hp
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨U.index,
      Nat.pos_of_ne_zero U.index_ne_zero_of_finite, hn⟩).eq_one'
  refine le_antisymm (fun a ha => ?_) hKU
  let b := Units.map (algebraMap F E : F →* E) TF.uniformizerUnit
  have hb : (N b).toAdd = (Module.finrank F E : ℤ) := by
    change TF.ord (Algebra.norm F (algebraMap F E TF.uniformizer)) = _
    rw [Algebra.norm_algebraMap, ← zpow_natCast, TF.ord_zpow, TF.ord_uniformizer, mul_one]
  let k := TE.ord (b : E)
  let j := TE.ord (a : E)
  have hz : a ^ k * b ^ (-j) ∈ K := by
    change (TE.ordUnits (a ^ k * b ^ (-j))).toAdd = 0
    rw [map_mul, map_zpow, map_zpow]
    change k * j + -j * k = 0
    ring
  have hz' : N (a ^ k * b ^ (-j)) = 1 := hKU hz
  have ha' : N a = 1 := ha
  rw [map_mul, map_zpow, map_zpow, ha', one_zpow, one_mul] at hz'
  have hmul : -j * (N b).toAdd = 0 := congrArg Multiplicative.toAdd hz'
  rw [hb] at hmul
  have hdegree : (Module.finrank F E : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
  change j = 0
  exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdegree)

end NormOrder

section Coefficients

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [Algebra F E] [Module.Finite F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  {n : ℕ} {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- On each norm-order fiber the support is contained in a compact subset of the full group. -/
private theorem exists_compact_inverseCoefficient_on_fiber (hn : 0 < n)
    (τ : Representation ℂ (GeneralLinear n E) W) (hτ : GeneralLinear.IsSupercuspidal τ)
    (ℓ : SmoothDual τ) (w : W) (k : Multiplicative ℤ) :
    ∃ K : Set (GeneralLinear n E), IsCompact K ∧
      ∀ g : GeneralLinear n E, normOrderUnits F E (determinant g) = k →
        ℓ.val (τ g⁻¹ w) ≠ 0 → g ∈ K := by
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let TE := LocalFieldData.ofInstances E
  let D := (normOrderUnits F E).comp (determinant (n := n))
  have hker : D.ker = (TE.determinantNorm n).ker := by
    ext g
    change determinant g ∈ (normOrderUnits F E).ker ↔
      determinant g ∈ TE.normalizedAbsUnits.ker
    rw [ker_normOrderUnits]
  by_cases hfiber : ∃ r : GeneralLinear n E, D r = k
  · obtain ⟨r, hr⟩ := hfiber
    let c : (TE.determinantNorm n).ker → ℂ := fun h => ℓ.val (τ h.val (τ r⁻¹ w))
    have hc : HasCompactSupport c :=
      AllField.GodementJacquet.hasCompactSupport_determinantUnit_coefficient
        TE hn τ hτ (τ r⁻¹ w) ℓ.val ℓ.property
    refine ⟨(fun h : (TE.determinantNorm n).ker => r * h.val⁻¹) '' tsupport c,
      hc.image (continuous_const.mul continuous_subtype_val.inv), ?_⟩
    intro g hg hcg
    change D g = k at hg
    have hz : r⁻¹ * g ∈ (TE.determinantNorm n).ker := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hg, hr, inv_mul_cancel]
    let z : (TE.determinantNorm n).ker := ⟨r⁻¹ * g, hz⟩
    have he : (z⁻¹ : (TE.determinantNorm n).ker).val * r⁻¹ = g⁻¹ := by
      change (r⁻¹ * g)⁻¹ * r⁻¹ = g⁻¹
      group
    have hcz : z⁻¹ ∈ Function.support c := by
      change c z⁻¹ ≠ 0
      intro hzero
      apply hcg
      rw [← he, map_mul]
      exact hzero
    refine ⟨z⁻¹, subset_tsupport c hcz, ?_⟩
    change r * ((r⁻¹ * g)⁻¹)⁻¹ = g
    rw [inv_inv, mul_inv_cancel_left]
  · exact ⟨∅, isCompact_empty, fun g hg _ => (hfiber ⟨g, hg⟩).elim⟩

end Coefficients

/-- Every windowed inverse coefficient with a locally constant determinant multiplier is
a Schwartz–Bruhat function with vanishing proper-unipotent constant terms. -/
theorem supercuspidalWindowCoefficientCuspForm :
    SupercuspidalWindowCoefficientCuspFormStatement.{u, v, uW} := by
  classical
  intro F _ _ _ _ E _ _ _ _ _ _ n hn W _ _ τ hτ m ψ hψ w ℓ
  let D := (normOrderUnits F E).comp (determinant (n := n))
  let c (z : W) (g : GeneralLinear n E) : ℂ := ℓ.val (τ g⁻¹ z)
  let f (g : GeneralLinear n E) : ℂ := determinantWindow F m g * ψ (determinant g) * c w g
  have hc (z : W) : IsLocallyConstant (c z) :=
    (matrixCoefficient_isLocallyConstant τ ℓ.val z (hτ.1.1 z)).comp_continuous continuous_inv
  have hloc : IsLocallyConstant f :=
    ((isLocallyConstant_determinantWindow m).comp₂
      (hψ.comp_continuous Matrix.GeneralLinearGroup.continuous_det) (· * ·)).comp₂
      (hc w) (· * ·)
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  have hsupp : HasCompactSupport f := by
    choose K hK hcover using fun k : ℤ => exists_compact_inverseCoefficient_on_fiber
      (F := F) hn τ hτ ℓ w (Multiplicative.ofAdd k)
    refine HasCompactSupport.of_support_subset_isCompact
      ((Set.finite_Ico (0 : ℤ) (m : ℤ)).isCompact_biUnion fun k _ => hK k) ?_
    intro g hg
    change f g ≠ 0 at hg
    have hb : determinantWindow F m g ≠ 0 := by
      intro hz
      exact hg (by simp [f, hz])
    have hk : (D g).toAdd ∈ Set.Ico (0 : ℤ) (m : ℤ) := by
      by_contra h
      apply hb
      unfold determinantWindow
      rw [Set.indicator_of_notMem (by exact h)]
    have hcg : c w g ≠ 0 := by
      intro hz
      exact hg (by simp [f, hz])
    exact Set.mem_iUnion₂.mpr ⟨(D g).toAdd, hk, hcover _ g rfl hcg⟩
  refine ⟨⟨f, hloc, hsupp⟩, fun _ => rfl, ?_⟩
  change HasVanishingConstantTerms f
  let : MeasurableSpace (GeneralLinear n E) := borel _
  let : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro B hB μ hμ
  let : μ.IsHaarMeasure := hμ
  let U := B.unipotentSubgroup E
  have hproper : B.parabolic E ≠ ⊤ := by
    intro h
    have hsub := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top B h
    let i : Fin B.length := ⟨0, by omega⟩
    let j : Fin B.length := ⟨1, hB⟩
    exact Nat.zero_ne_one (congrArg Fin.val (hsub.elim i j))
  have hdet (u : U) : determinant (u : GeneralLinear n E) = 1 := by
    obtain ⟨p, hp, he⟩ := u.property
    change p.val = u.val at he
    change B.leviProjection E p = 1 at hp
    rw [← he, determinant_blockParabolic, hp]
    simp
  have hterms (x y : GeneralLinear n E) :
      Integrable (fun u : U => f (x * u.val * y)) μ ∧
        (∫ u : U, f (x * u.val * y) ∂μ) = 0 := by
    let t (u : U) := x * u.val * y
    have ht : IsClosedEmbedding t :=
      ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp
        (B.isClosed_unipotentSubgroup E).isClosedEmbedding_subtypeVal
    have hdt (u : U) : determinant (t u) = determinant (x * y) := by
      simp only [t, map_mul, hdet u, mul_one]
    have hint (z : W) : Integrable (fun u : U => c z (t u)) μ := by
      obtain ⟨K, hK, hz⟩ :=
        exists_compact_inverseCoefficient_on_fiber (F := F) hn τ hτ ℓ z (D (x * y))
      apply ((hc z).continuous.comp ht.continuous).integrable_of_hasCompactSupport
      refine HasCompactSupport.of_support_subset_isCompact (ht.isCompact_preimage hK) ?_
      intro u hu
      exact hz (t u) (congrArg (normOrderUnits F E) (hdt u)) hu
    let L : W →ₗ[ℂ] ℂ :=
      { toFun := fun z => ∫ u : U, c z (t u) ∂μ
        map_add' := fun a b => by
          simp only [c, map_add, integral_add (hint a) (hint b)]
        map_smul' := fun a z => by
          simp only [c, map_smul, RingHom.id_apply]
          exact integral_smul a (fun u : U => c z (t u)) }
    let N := B.conjugateUnipotent x
    have hL (s : N) : L ∘ₗ τ s.val = L := by
      ext z
      obtain ⟨a, ha, he⟩ := s.property
      change x * a * x⁻¹ = s.val at he
      let h : U := ⟨a, ha⟩
      have htranslate (u : U) : c (τ s.val z) (t u) = c z (t (h⁻¹ * u)) := by
        have heq : (t u)⁻¹ * s.val = (t (h⁻¹ * u))⁻¹ := by
          simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, ← he, h]
          group
        change ℓ.val (τ (t u)⁻¹ (τ s.val z)) = ℓ.val (τ (t (h⁻¹ * u))⁻¹ z)
        rw [← heq, map_mul]
        rfl
      change (∫ u : U, c (τ s.val z) (t u) ∂μ) = ∫ u : U, c z (t u) ∂μ
      simp_rw [htranslate]
      exact integral_mul_left_eq_self (fun u : U => c z (t u)) h⁻¹
    let Q := Jacquet.lift τ N L hL
    let : Subsingleton (Jacquet.Coinvariants τ N) := hτ.2 B hproper x
    have hzero : L w = 0 := by
      calc
        L w = Q (Jacquet.mk τ N w) := (Jacquet.lift_mk τ N L hL w).symm
        _ = Q 0 := congrArg Q (Subsingleton.elim _ _)
        _ = 0 := map_zero Q
    let b := determinantWindow F m (x * y) * ψ (determinant (x * y))
    have hfactor (u : U) : f (t u) = b * c w (t u) := by
      simp only [f, b, determinantWindow, Set.indicator, Set.mem_ofPred_eq, hdt u]
    change Integrable (fun u : U => f (t u)) μ ∧ (∫ u : U, f (t u) ∂μ) = 0
    simp_rw [hfactor]
    refine ⟨(hint w).const_mul b, ?_⟩
    rw [integral_const_mul]
    change b * L w = 0
    rw [hzero, mul_zero]
  exact ⟨fun x y => (hterms x y).1, fun x y => (hterms x y).2⟩

end Langlands.BaseChange
