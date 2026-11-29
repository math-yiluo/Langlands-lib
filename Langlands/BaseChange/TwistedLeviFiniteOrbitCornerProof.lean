import Langlands.BaseChange.TwistedLeviFiniteOrbitCornerStatement
import Langlands.BaseChange.TwistedCharacter.FiniteTwistCornerInterpolation
import Langlands.BaseChange.TwistedCharacter.LeviTwistInterpolation
import Langlands.BaseChange.UnramifiedDeterminant
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.Induction.SingleBlock

/-! # Finite twist-orbit interpolation in a Levi Hecke corner -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis HarishChandraSchwartz MeasureTheory Induction

universe u v z

section Degree

variable (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

/-- The determinant-order map sends each compact subgroup to the identity. -/
private theorem leviDeterminantOrder_eq_one_of_mem_compact (K : Subgroup (B.Levi E))
    (hK : IsCompact (K : Set (B.Levi E))) {g : B.Levi E} (hg : g ∈ K) :
    leviDeterminantOrder E B g = 1 := by
  funext i
  let e := Pi.evalMonoidHom (fun i => GeneralLinear (B.size i) E) i
  change determinantOrderHom E (B.size i) (e g) = 1
  apply determinantOrderHom_eq_one_of_mem_compact E _ (K.map e) ?_ ⟨g, hg, rfl⟩
  rw [Subgroup.coe_map]
  exact hK.image (continuous_apply i)

/-- On block scalar uniformizer powers, the determinant order of block `i` is the
block size times the exponent. -/
private theorem leviDeterminantOrder_uniformizerCenter
    (x : Fin B.length → Multiplicative ℤ) (i : Fin B.length) :
    (leviDeterminantOrder E B (leviUniformizerCenter E B x) i).toAdd =
      (B.size i : ℤ) * (x i).toAdd := by
  let T := LocalFieldData.ofInstances E
  change (T.ordUnits (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) (T.uniformizerUnit ^ (x i).toAdd)))).toAdd = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow, map_zpow]
  have hp : (T.ordUnits T.uniformizerUnit).toAdd = 1 := by
    rw [T.ordUnits_apply, T.uniformizerUnit_val, T.ord_uniformizer]
  simp only [toAdd_pow, toAdd_zpow, hp, zsmul_eq_mul, mul_one, nsmul_eq_mul, Int.cast_id]

private theorem injective_leviDeterminantOrder_on_uniformizerCenter :
    Function.Injective ((leviDeterminantOrder E B).comp
      ((Subgroup.center (B.Levi E)).subtype.comp (leviUniformizerCenter E B))) := by
  intro x y h
  ext i
  apply Multiplicative.toAdd.injective
  have he := congrArg (fun z : Fin B.length → Multiplicative ℤ => (z i).toAdd) h
  change (leviDeterminantOrder E B (leviUniformizerCenter E B x) i).toAdd =
    (leviDeterminantOrder E B (leviUniformizerCenter E B y) i).toAdd at he
  rw [leviDeterminantOrder_uniformizerCenter, leviDeterminantOrder_uniformizerCenter] at he
  exact mul_left_cancel₀ (show (B.size i : ℤ) ≠ 0 by exact_mod_cast (B.positive i).ne') he

private theorem finite_leviDeterminantOrder_quotient :
    Finite ((Fin B.length → Multiplicative ℤ) ⧸
      (((Subgroup.center (B.Levi E)).subtype.comp (leviUniformizerCenter E B)).range.map
        (leviDeterminantOrder E B))) := by
  classical
  let L := Fin B.length → Multiplicative ℤ
  let c := (Subgroup.center (B.Levi E)).subtype.comp (leviUniformizerCenter E B)
  let p := leviDeterminantOrder E B
  let Q := L ⧸ c.range.map p
  let r (k : ∀ i, Fin (B.size i)) : L := fun i => Multiplicative.ofAdd (k i : ℕ)
  refine Finite.of_surjective (fun k => (r k : Q)) ?_
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (c.range.map p) q
  have hpos (i : Fin B.length) : (0 : ℤ) < B.size i := by exact_mod_cast B.positive i
  let m (i : Fin B.length) := (x i).toAdd % (B.size i : ℤ)
  have hm (i : Fin B.length) : 0 ≤ m i := Int.emod_nonneg _ (hpos i).ne'
  let k (i : Fin B.length) : Fin (B.size i) :=
    ⟨(m i).toNat, by
      have h : m i < (B.size i : ℤ) := Int.emod_lt_of_pos (x i).toAdd (hpos i)
      rw [← Int.toNat_of_nonneg (hm i)] at h
      exact_mod_cast h⟩
  let y : L := fun i => Multiplicative.ofAdd (-((x i).toAdd / (B.size i : ℤ)))
  refine ⟨k, QuotientGroup.eq_iff_div_mem.mpr ?_⟩
  refine ⟨c y, ⟨y, rfl⟩, ?_⟩
  funext i
  apply Multiplicative.toAdd.injective
  change (p (leviUniformizerCenter E B y) i).toAdd = ((k i : ℕ) : ℤ) - (x i).toAdd
  rw [leviDeterminantOrder_uniformizerCenter, show ((k i : ℕ) : ℤ) = m i from
    Int.toNat_of_nonneg (hm i)]
  change (B.size i : ℤ) * (-((x i).toAdd / (B.size i : ℤ))) = m i - (x i).toAdd
  rw [mul_neg]
  have he : m i + (B.size i : ℤ) * ((x i).toAdd / (B.size i : ℤ)) = (x i).toAdd :=
    Int.emod_add_mul_ediv _ _
  linarith only [he]

end Degree

section CharacterSeparation

variable {n : ℕ} (B : BlockShape n)

private theorem determinantLatticeCharacters_separate :
    Function.Injective (twistParameterEvaluation (L := Fin B.length → Multiplicative ℤ)) := by
  intro x y h
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  funext i
  apply Multiplicative.toAdd.injective
  let χ := (zpowersHom ℂˣ t).comp (Pi.evalMonoidHom (fun _ : Fin B.length => Multiplicative ℤ) i)
  have he := DFunLike.congr_fun h χ
  change t ^ (x i).toAdd = t ^ (y i).toAdd at he
  have hnorm := congrArg (fun a : ℂˣ => ‖(a : ℂ)‖) he
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, t, Units.val_mk0] at hnorm
  apply (zpow_right_injective₀ (a := ‖(2 : ℂ)‖) (by norm_num) (by norm_num)) hnorm

end CharacterSeparation

section WholeLevi

section Algebraic

variable {E : Type v} [CommRing E] {n : ℕ} (B : BlockShape n)

private theorem relParabolic_self :
    relParabolic E B B = ⊤ := by
  apply top_unique
  intro g _
  exact (B.leviInParabolic E g).2

private theorem relProjection_self (g : relParabolic E B B) :
    relProjection E B B g = (g : B.Levi E) := by
  rw [relProjection_apply]
  exact B.leviProjection_section E g

end Algebraic

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsTopologicalRing E] [Algebra F E] [IsModuleTopology F E]
  {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)
  [T2Space (B.Levi E)] [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

local notation "p" => leviDeterminantOrder E B

private theorem exists_laurent_characterTwist
    {W : Type z} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (B.Levi E) W) (hπ : IsAdmissible π) (hirr : π.IsIrreducible)
    (A : π.Equiv (π.comp (leviAut σ B).toMonoidHom))
    (Φ : Module.Dual ℂ (Distribution (B.Levi E)))
    (hΦ : IsLeviSigmaInducedRegularFunctional.{u,v,z} σ B μ Φ) :
    ∃ P : (Fin B.length → Multiplicative ℤ) →₀ ℂ,
      ∀ χ : (Fin B.length → Multiplicative ℤ) →* ℂˣ,
        ∀ hχ : IsOpen ((χ.comp p).ker : Set (B.Levi E)),
          Φ (characterTwistDistribution (χ.comp p) hχ (twistedDistribution μ π hπ A.toLinearMap)) =
            finsuppCharacterSum P χ := by
  classical
  obtain ⟨s, c, hc⟩ := hΦ B le_rfl W π hπ hirr A
  refine ⟨(Finsupp.indicator s (fun g _ => c g)).mapDomain p, fun χ hχ => ?_⟩
  let ψ := χ.comp p
  have hψ := isUnramifiedCharacter_comp_leviDeterminantOrder E B χ
  have hψσ (g : B.Levi E) : ψ (leviAut σ B g) = ψ g := by
    change χ (p (leviAut σ B g)) = χ (p g)
    rw [leviDeterminantOrder_leviAut E B σ (IsModuleTopology.continuous_of_linearMap σ.toLinearMap)]
  let ρ := twist ψ π
  have hρ : IsAdmissible ρ := (isAdmissible_twist_iff ψ π hχ).mpr hπ
  let A' := twistTwistedIntertwiner (leviAut σ B) ψ hψσ A
  let R := relParabolic E B B
  let q := relProjection E B B
  let e := smoothInducedTopEquiv R (relParabolic_self (E := E) B)
    (ρ.comp q) ρ (fun g => congrArg ρ (relProjection_self B g)) hρ.1
  have hI := isAdmissible_of_equiv e.symm hρ
  have hd :
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B B ρ A').toLinearMap =
        twistedDistribution μ ρ hρ A'.toLinearMap := by
    apply twistedDistribution_eq_of_equivariant μ _ hI _ hρ _ _ e.toLinearEquiv
    · intro g w
      exact LinearMap.congr_fun (e.isIntertwining' g) w
    · intro f
      change eval R (ρ.comp q) (relInducedSigmaIntertwiner σ B B ρ A' f) 1 =
        A' (eval R (ρ.comp q) f 1)
      rw [eval_relInducedSigmaIntertwiner, map_one]
  calc
    _ = Φ (twistedDistribution μ ρ hρ A'.toLinearMap) := congrArg Φ
      (twistedDistribution_twist_eq_comp μ π hπ A.toLinearMap ψ hχ hρ).symm
    _ = Φ (twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B B ρ A').toLinearMap) :=
      congrArg Φ hd.symm
    _ = ∑ g ∈ s, c g * (χ (p g) : ℂ) := hc ψ hψ hψσ hI
    _ = _ := by
      unfold finsuppCharacterSum
      rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      exact (Finsupp.sum_indicator_index (s := s) c
        (h := fun a m => m * (χ (p a) : ℂ)) (fun _ _ => zero_mul _)).symm

end WholeLevi

/-- Realize the regular form in the fixed compact open corner on every
irreducible admissible pair in the indicated twist orbits. -/
theorem twistedLeviFiniteOrbitCorner : TwistedLeviFiniteOrbitCornerStatement.{u,v,z} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
  let : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
  let : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) :=
    levi_locallyCompactSpace_of_finite F E
  let : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro B μ _ K hK hθK s hs Φ hΦ
  let θ := leviAut σ B
  let p := leviDeterminantOrder E B
  let c := leviUniformizerCenter E B
  have hpθ (g : B.Levi E) : p (θ g) = p g :=
    leviDeterminantOrder_leviAut E B σ (IsModuleTopology.continuous_of_linearMap σ.toLinearMap) g
  have hKp : K.toSubgroup ≤ p.ker := fun _ hg =>
    MonoidHom.mem_ker.mpr (leviDeterminantOrder_eq_one_of_mem_compact E B K.toSubgroup hK hg)
  let V (i : s) : Type z := i.val.obj
  let ρ (i : s) : Representation ℂ (B.Levi E) (V i) := i.val.obj.representation
  have hρ (i : s) : IsAdmissible (ρ i) := i.val.property.2
  have hirr (i : s) : (ρ i).IsIrreducible := i.val.property.1
  have hvis (i : s) : fixedVectors (ρ i) K.toSubgroup ≠ ⊥ := (hs i.val i.property).1
  let A (i : s) : (ρ i).Equiv ((ρ i).comp θ.toMonoidHom) := (hs i.val i.property).2.some
  choose coeff hcoeff using
    fun (i : s) => exists_laurent_characterTwist σ B μ (ρ i) (hρ i) (hirr i) (A i) Φ hΦ
  choose ξ hξ using fun (i : s) => (admissibleSchur_centralCharacter (ρ i) (hρ i) (hirr i)).exists
  let ω (i : s) := (ξ i).comp c
  have hω (i : s) a (f : SchwartzBruhat (B.Levi E)) :
      twistedDistribution μ (ρ i) (hρ i) (A i).toLinearMap (GroupAction.leftTests (c a : B.Levi E) f) =
        (ω i a : ℂ) * twistedDistribution μ (ρ i) (hρ i) (A i).toLinearMap f := by
    rw [twistedDistribution_apply, twistedDistribution_apply, ← smul_eq_mul, ← map_smul]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Hecke.integratedAction μ (ρ i) (hρ i).1 (Hecke.TestFunction.leftTranslate (c a : B.Levi E) f)
      (A i x) = (ω i a : ℂ) • Hecke.integratedAction μ (ρ i) (hρ i).1 f (A i x)
    rw [Hecke.integratedAction_leftTranslate, (hξ i).2]
    rfl
  obtain ⟨f, hf⟩ := finiteTwistCornerInterpolation μ θ K hK p
    (isLocallyConstant_leviDeterminantOrder E B) hθK hpθ hKp c
    (injective_leviDeterminantOrder_on_uniformizerCenter E B)
    (finite_leviDeterminantOrder_quotient E B) (determinantLatticeCharacters_separate B)
    ρ hρ hirr hvis A ω hω Φ coeff (fun i χ => hcoeff i χ _)
  refine ⟨f, ?_⟩
  rintro W _ _ π hπ _ Aπ ⟨τ, hτ, ψ, hψ, hψσ, ⟨e⟩⟩
  obtain ⟨χ, rfl⟩ := exists_character_comp_leviDeterminantOrder E B ψ hψ
  let i : s := ⟨τ, hτ⟩
  let ρ' := twist (χ.comp p) (ρ i)
  have hρ' : IsAdmissible ρ' := (isAdmissible_twist_iff _ _ hψ.isOpen_ker).mpr (hρ i)
  have hirr' : ρ'.IsIrreducible := (isIrreducible_twist_iff _ _).mpr (hirr i)
  let A' : ρ'.Equiv (ρ'.comp θ.toMonoidHom) :=
    twistTwistedIntertwiner θ (χ.comp p) hψσ (A i)
  obtain ⟨b, hb⟩ := exists_twistedDistribution_eq_smul_of_equiv μ θ hρ' hirr' hπ e.symm A' Aπ
  have heq : twistedDistribution μ ρ' hρ' A'.toLinearMap =
      characterTwistDistribution (χ.comp p) hψ.isOpen_ker
        (twistedDistribution μ (ρ i) (hρ i) (A i).toLinearMap) :=
    twistedDistribution_twist_eq_comp μ (ρ i) (hρ i) (A i).toLinearMap _ hψ.isOpen_ker hρ'
  have hf' : twistedDistribution μ ρ' hρ' A'.toLinearMap f =
      Φ (twistedDistribution μ ρ' hρ' A'.toLinearMap) := by
    rw [heq]
    exact hf i χ
  rw [hb, LinearMap.smul_apply, hf', map_smul]

end Langlands.BaseChange.TwistedLeviPaleyWiener
