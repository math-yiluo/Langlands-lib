import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Category.Contragredient

/-! # Removing a determinant twist from a metaplectic lift -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open MeasureTheory
open Filter
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (hn : (n : F) ≠ 0)

include hn in
/-- A smooth character killing the roots of unity of order dividing `n` admits a
smooth `n`-th root. -/
theorem exists_smooth_root_of_trivial_on_roots (χ : Fˣ →* ℂˣ) (ho : IsOpen (χ.ker : Set Fˣ))
    (hχ : ∀ a : Fˣ, a ^ n = 1 → χ a = 1) :
    ∃ η : Fˣ →* ℂˣ, IsOpen (η.ker : Set Fˣ) ∧ ∀ a : Fˣ, η (a ^ n) = χ a := by
  let p := powMonoidHom (α := Fˣ) n
  have hk : p.rangeRestrict.ker ≤ χ.ker := fun a ha =>
    MonoidHom.mem_ker.mpr (hχ a (congrArg Subtype.val (MonoidHom.mem_ker.mp ha)))
  let f : p.range →* ℂˣ := p.rangeRestrict.liftOfSurjective p.rangeRestrict_surjective ⟨χ, hk⟩
  have hf (a : Fˣ) : f (p.rangeRestrict a) = χ a :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a
  obtain ⟨η, he, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) ⊥ p.range
    (fun a b => by rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]; exact Subgroup.one_mem _)
    f (fun a ha => by rw [show a = 1 from Subtype.ext ha, map_one])
  have hη (a : Fˣ) : η (a ^ n) = χ a := (he (p.rangeRestrict a)).trans (hf a)
  refine ⟨η, ?_, hη⟩
  apply η.ker.isOpen_of_mem_nhds (g := 1)
  rw [← localFieldPowerMapOpenAtOne_units (F := F) n hn]
  change ∀ᶠ a : Fˣ in 𝓝 1, η (a ^ n) = 1
  filter_upwards [ho.mem_nhds χ.ker.one_mem] with a ha
  exact (hη a).trans ha

variable (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => K.pointwiseMul (determinantTwist H c)

/-- The factor on the linear side is constant along each power fibre. -/
theorem IsKPCharacterLift.twist_determinant
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (G).Extension V} {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π) (χ η : Fˣ →* ℂˣ)
    (ho : IsOpen (χ.ker : Set Fˣ)) (hu : IsOpen (η.ker : Set Fˣ))
    (hη : ∀ a : Fˣ, η (a ^ n) = χ a) :
    IsKPCharacterLift hn K H c D ε (twist (η.comp (determinant.comp (projection G))) ρ)
      (twist (χ.comp determinant) π) := by
  let : TopologicalSpace (G).Extension := D.topology
  let : IsTopologicalGroup (G).Extension := D.isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : T2Space (G).Extension := D.t2Space
  let : LocallyCompactSpace (G).Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace (G).Extension := D.totallyDisconnectedSpace
  obtain ⟨hirr, hg, hi, hadm, ha, hv⟩ := h
  let d : GeneralLinear r F →* ℂˣ := χ.comp determinant
  let e : (G).Extension →* ℂˣ := η.comp (determinant.comp (projection G))
  have hd : IsOpen (d.ker : Set (GeneralLinear r F)) :=
    ho.preimage (GeneralLinear.determinantContinuous (n := r) (R := F)).continuous
  have he : IsOpen (e.ker : Set (G).Extension) :=
    hu.preimage ((GeneralLinear.determinantContinuous (n := r) (R := F)).continuous.comp
      D.continuous_projection)
  have ht := (isAdmissible_twist_iff e ρ he).mpr hadm
  have hl := (isAdmissible_twist_iff d π hd).mpr ha
  refine ⟨(isIrreducible_twist_iff e ρ).mpr hirr, ?_, (isIrreducible_twist_iff d π).mpr hi,
    ht, hl, ?_⟩
  · intro a v
    change (η (determinant (projection G (inl G a))) : ℂ) • ρ (inl G a) v = _
    rw [projection_inl, map_one, map_one, Units.val_one, one_smul, hg]
  · intro x hx
    obtain ⟨a, b, hval, hb, hv'⟩ := hv x hx
    let z : ℂ := e (kpTwistedStarMap hn K H c x)
    refine ⟨z * a, fun t => (d t : ℂ) * b t, hval.twist e he ht,
      fun t htx => (hb t htx).twist d hd hl, ?_⟩
    rw [mul_left_comm _ z, hv', mul_left_comm z, mul_finsum]
    congr 1
    apply finsum_congr
    intro t
    classical
    rw [finsum_eq_if, finsum_eq_if]
    by_cases htx : t ^ n = x ^ n
    · rw [ite_eq_left htx, ite_eq_left htx]
      have hz : z = (d t : ℂ) := by
        change (η (determinant (projection G (kpTwistedStarMap hn K H c x))) : ℂ) = (χ (determinant t) : ℂ)
        rw [projection_kpTwistedStarMap, ← htx, map_pow, hη]
      rw [hz]
      ring
    · rw [ite_eq_right htx, ite_eq_right htx, mul_zero]

/-- Transport along an equivalence on the linear side. -/
theorem IsKPCharacterLift.of_linear_equiv
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ (G).Extension V} {π : Representation ℂ (GeneralLinear r F) W}
    {τ : Representation ℂ (GeneralLinear r F) U}
    (h : IsKPCharacterLift hn K H c D ε ρ τ) (e : π.Equiv τ) :
    IsKPCharacterLift hn K H c D ε ρ π := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  obtain ⟨hirr, hg, hi, hadm, ha, hv⟩ := h
  have ha' := isAdmissible_of_equiv e.symm ha
  refine ⟨hirr, hg, (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr hi, hadm, ha', ?_⟩
  intro x hx
  obtain ⟨a, b, hval, hb, hv'⟩ := hv x hx
  refine ⟨a, b, hval, fun t htx => ?_, hv'⟩
  exact (JacquetLanglands.hasCharacterValue_iff_of_equivariant π ha' τ ha e.toLinearEquiv
    (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) t (b t)).mpr (hb t htx)

/-- A lift for an equivalent model of a determinant twist gives one for the original
representation, with its prescribed scalar power actions. -/
def KPUntwistLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let σ := K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω χ : Fˣ →* ℂˣ), IsOpen (χ.ker : Set Fˣ) → (∀ a : Fˣ, a ^ n = 1 → χ a = 1) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} σ D.topology ε
    ∀ (W U : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
      (π : Representation ℂ (GeneralLinear r F) W) (τ : Representation ℂ (GeneralLinear r F) U),
      (twist (χ.comp determinant) π).Equiv τ →
      ∀ L : Rep, IsKPCharacterLift hn K H c D ε L.obj.representation τ →
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
        (∀ (a : Fˣ) (v : L.obj), L.obj.representation (scalarPowerLift σ n a) v =
          ((χ (a ^ r) * ω a : ℂˣ) : ℂ) • v) →
      ∃ M : Rep,
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], M.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        (∀ (a : Fˣ) (v : M.obj), M.obj.representation (scalarPowerLift σ n a) v = (ω a : ℂ) • v) ∧
        IsKPCharacterLift hn K H c D ε M.obj.representation π

/-- Pull back an inverse root of `χ` by the projected determinant. -/
theorem kpUntwistLift : KPUntwistLiftStatement := by
  intro F _ _ _ _ r n hn K H c σ D ε ω χ ho hχ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  let : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  dsimp only
  intro W U _ _ _ _ π τ e L hl hs hp
  obtain ⟨η, hu, hη⟩ := exists_smooth_root_of_trivial_on_roots hn χ ho hχ
  let d := (η⁻¹).comp (determinant.comp (projection σ))
  have hd : IsOpen (d.ker : Set σ.Extension) :=
    (isOpen_ker_inv hu).preimage ((GeneralLinear.determinantContinuous (n := r) (R := F)).continuous.comp
      D.continuous_projection)
  have hadm : L.obj.IsAdmissible := hl.2.2.2.choose
  have hl' := IsKPCharacterLift.of_linear_equiv hn K H c D ε hl e
  have ht := IsKPCharacterLift.twist_determinant hn K H c D ε hl' χ⁻¹ η⁻¹
    (isOpen_ker_inv ho) (isOpen_ker_inv hu) (fun a => congrArg Inv.inv (hη a))
  change IsKPCharacterLift hn K H c D ε (twist d L.obj.representation)
    (twist (χ.comp determinant)⁻¹ (twist (χ.comp determinant) π)) at ht
  rw [twist_inv_twist] at ht
  let M : KPGenuineSmoothRep.{0, 0} σ D.topology ε := ⟨L.obj.twist d hd, ht.2.1⟩
  refine ⟨M, fun μ _ => essentiallySquareIntegrableModuloCenter_twist L.obj hadm d hd μ (hs μ), ?_, ht⟩
  intro a v
  change ((η (determinant (projection σ (scalarPowerLift σ n a))))⁻¹ : ℂˣ).val •
    L.obj.representation (scalarPowerLift σ n a) v = (ω a : ℂ) • v
  rw [hp, determinant_scalarPowerLift, Nat.mul_comm, pow_mul, hη, smul_smul, ← Units.val_mul,
    inv_mul_cancel_left]

end Langlands.KazhdanPatterson
