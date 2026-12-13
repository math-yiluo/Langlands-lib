import Langlands.BaseChange.Unitary.SimilitudeRelativeProducts

/-! # Multiplier-one subgroups for independent local extensions -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary.RelativeProduct

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {I : Type*} {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ}
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
open Langlands.Shimura Langlands.Shimura.KottwitzLocal ValuativeRel

abbrev A₀ (_D : ∀ i, UnramifiedSimilitudeDatum (F i) n) := ∀ i, (F i)ˣ
abbrev Aₑ := ∀ i, (D i).extension.Lˣ

def J₀ : Subgroup (P₀ D) := (⊥ : Subgroup (A₀ D)).comap (ν₀ D)
def Jₑ : Subgroup (Pₑ D) := (⊥ : Subgroup (Aₑ D)).comap (νₑ D)

variable [NeZero n]

def K₀ : Subgroup (P₀ D) := Subgroup.pi Set.univ fun i => (D i).base.K.subgroup
def Kₑ : Subgroup (Pₑ D) := Subgroup.pi Set.univ fun i => (D i).upper.K.subgroup
/-- The product cyclic action on the extension multipliers. -/
def scalarAction : MulAut (Aₑ D) :=
  MulEquiv.piCongrRight fun i => Units.mapEquiv (D i).generator.toRingEquiv.toMulEquiv

/-- Scalar base change, used to identify invariant twisted-centralizer multipliers. -/
def extendScalars : A₀ D →* (Aₑ D) :=
  MonoidHom.pi fun i => (Units.map (algebraMap (F i) (D i).extension.L).toMonoidHom).comp
    (Pi.evalMonoidHom _ i)

@[simp] theorem νₑ_action (x : Pₑ D) : (νₑ D) ((action D) x) = (scalarAction D) ((νₑ D) x) := by
  funext i
  exact (D i).action_multiplier (x i)

theorem isOpen_K₀ [Finite I] : IsOpen ((K₀ D) : Set (P₀ D)) := by
  rw [K₀, Subgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D i).base.K.openSubgroup.isOpen

theorem isOpen_Kₑ [Finite I] : IsOpen ((Kₑ D) : Set (Pₑ D)) := by
  rw [Kₑ, Subgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D i).upper.K.openSubgroup.isOpen

theorem isCompact_K₀ : IsCompact ((K₀ D) : Set (P₀ D)) := by
  rw [K₀, Subgroup.coe_pi]
  exact isCompact_univ_pi fun i => (D i).base.K.isCompact

theorem isCompact_Kₑ : IsCompact ((Kₑ D) : Set (Pₑ D)) := by
  rw [Kₑ, Subgroup.coe_pi]
  exact isCompact_univ_pi fun i => (D i).upper.K.isCompact

omit [NeZero n] in
theorem continuous_ν₀ : Continuous (ν₀ D) :=
  continuous_pi fun i => (D i).base.continuous_multiplier.comp (continuous_apply i)

omit [NeZero n] in
theorem continuous_νₑ : Continuous (νₑ D) :=
  continuous_pi fun i => (D i).upper.continuous_multiplier.comp (continuous_apply i)

omit [NeZero n] in
theorem isClosed_J₀ : IsClosed (J₀ D : Set (P₀ D)) :=
  isClosed_eq (continuous_ν₀ D) continuous_const

omit [NeZero n] in
theorem isClosed_Jₑ : IsClosed (Jₑ D : Set (Pₑ D)) :=
  isClosed_eq (continuous_νₑ D) continuous_const

theorem continuous_action : Continuous (action D).toMonoidHom :=
  continuous_pi fun i => (D i).continuous_action.comp (continuous_apply i)

section
omit [NeZero n]
/-- The squares of the ordinary multiplier coordinates. -/
abbrev squares₀ : Subgroup (A₀ D) := (powMonoidHom 2 : A₀ D →* (A₀ D)).range

/-- Componentwise scalar similitudes of the ordinary groups. -/
def scalar₀ (t : A₀ D) : P₀ D := fun i => scalarSimilitude (D i).base.adjoint (t i)

theorem ν₀_scalar₀ (t : A₀ D) : (ν₀ D) ((scalar₀ D) t) = t ^ 2 :=
  funext fun i => (sq (t i)).symm

theorem scalar₀_mem_twistedCentralizer (t : A₀ D) (x : P₀ D) :
    (scalar₀ D) t ∈ twistedCentralizer (MonoidHom.id (P₀ D)) x := by
  have hc : x * (scalar₀ D) t = (scalar₀ D) t * x :=
    funext fun i => (commute_scalarSimilitude _ (t i) (x i)).symm.eq
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, hc, inv_mul_cancel_left]

/-- Componentwise scalar similitudes of the extension groups at base scalars. -/
def scalarₑ (t : A₀ D) : Pₑ D := fun i =>
  scalarSimilitude (D i).upper.adjoint
    (Units.map (algebraMap (F i) (D i).extension.L).toMonoidHom (t i))

theorem νₑ_scalarₑ (t : A₀ D) : (νₑ D) ((scalarₑ D) t) = (extendScalars D) (t ^ 2) := by
  funext i
  change _ * _ = Units.map _ ((t ^ 2) i)
  rw [Pi.pow_apply, sq, map_mul]

theorem squares₀_le_map_twistedCentralizer (x : P₀ D) :
    (squares₀ D).map (MonoidHom.id (A₀ D)) ≤ (twistedCentralizer (MonoidHom.id (P₀ D)) x).map (ν₀ D) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨(scalar₀ D) t, (scalar₀_mem_twistedCentralizer D) t x, (ν₀_scalar₀ D) t⟩

/-- The multipliers fixed by the cyclic action are the base-changed multipliers. -/
theorem mem_range_extendScalars_of_fixed (b : Aₑ D) (hb : (scalarAction D) b = b) :
    b ∈ (extendScalars D).range := by
  have h : ∀ i, ∃ t : (F i)ˣ,
      Units.map (algebraMap (F i) (D i).extension.L).toMonoidHom t = b i :=
    fun i => (D i).exists_unitsMap_eq_of_fixed (b i) (congrFun hb i)
  choose t ht using h
  exact ⟨t, funext ht⟩

/-- Base-changed multipliers are fixed by the cyclic action. -/
theorem scalarAction_extendScalars (a : A₀ D) :
    (scalarAction D) ((extendScalars D) a) = (extendScalars D) a := by
  funext i
  apply Units.ext
  exact (D i).generator.commutes ((a i : F i))

end

theorem action_scalarₑ (t : A₀ D) : (action D) ((scalarₑ D) t) = (scalarₑ D) t :=
  funext fun i => (D i).action_scalarSimilitude (t i)

theorem scalarₑ_mem_twistedCentralizer (t : A₀ D) (δ : Pₑ D) :
    (scalarₑ D) t ∈ twistedCentralizer (action D).toMonoidHom δ := by
  have hc : δ * (scalarₑ D) t = (scalarₑ D) t * δ :=
    funext fun i => (commute_scalarSimilitude _ _ (δ i)).symm.eq
  rw [mem_twistedCentralizer]
  change ((scalarₑ D) t)⁻¹ * δ * (action D) ((scalarₑ D) t) = δ
  rw [(action_scalarₑ D), mul_assoc, hc, inv_mul_cancel_left]

theorem squares₀_le_map_twistedCentralizerₑ (δ : Pₑ D) :
    (squares₀ D).map (extendScalars D) ≤ (twistedCentralizer (action D).toMonoidHom δ).map (νₑ D) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨(scalarₑ D) t, (scalarₑ_mem_twistedCentralizer D) t δ, (νₑ_scalarₑ D) t⟩

theorem mem_map_νₑ_Kₑ_iff (b : Aₑ D) :
    b ∈ (Kₑ D).map (νₑ D) ↔ ∀ i, b i ∈ (D i).extension.unitsOrdZero := by
  constructor
  · rintro ⟨k, hk, rfl⟩ i
    exact ((D i).valuation_upper_scalar_eq_one_iff _).mp fun w =>
      (D i).upper.valuation_scalar_multiplier_of_mem_K (hk i (Set.mem_univ i)) w
  · intro h
    have hz (i : I) := (D i).upper.exists_central_of_valuation_eq_one (b i)
      (((D i).valuation_upper_scalar_eq_one_iff _).mpr (h i))
    choose z hzK _ _ hz using hz
    exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, funext hz⟩

/-- The ordinary multipliers of the product level are the multipliers of order zero. -/
theorem mem_map_ν₀_K₀_iff (a : A₀ D) :
    a ∈ (K₀ D).map (ν₀ D) ↔ ∀ i, (LocalFieldData.ofInstances (F i)).ord ((a i : (F i)ˣ) : F i) = 0 := by
  constructor
  · rintro ⟨k, hk, rfl⟩ i
    exact ((D i).valuation_base_scalar_eq_one_iff _).mp fun w =>
      (D i).base.valuation_scalar_multiplier_of_mem_K (hk i (Set.mem_univ i)) w
  · intro h
    have hz (i : I) := (D i).base.exists_central_of_valuation_eq_one (a i)
      (((D i).valuation_base_scalar_eq_one_iff _).mpr (h i))
    choose z hzK _ _ hz using hz
    exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, funext hz⟩

/-- The ordinary multipliers of the product level form an open subgroup. -/
theorem isOpen_map_ν₀_K₀ [Finite I] :
    IsOpen (((K₀ D).map (ν₀ D) : Subgroup (A₀ D)) : Set (A₀ D)) := by
  have hset : (((K₀ D).map (ν₀ D) : Subgroup (A₀ D)) : Set (A₀ D)) =
      Set.univ.pi fun i => {u : (F i)ˣ | ValuativeRel.valuation (F i) (u : F i) = 1} := by
    ext a
    simp only [SetLike.mem_coe, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    rw [(mem_map_ν₀_K₀_iff D)]
    exact forall_congr' fun i => ofInstances_ord_eq_zero_iff (Units.ne_zero _)
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    isOpen_setOf_valuation_eq_one.preimage Units.continuous_val

/-- The extension multipliers of the product level form an open subgroup. -/
theorem isOpen_map_νₑ_Kₑ [Finite I] :
    IsOpen (((Kₑ D).map (νₑ D) : Subgroup (Aₑ D)) : Set (Aₑ D)) := by
  have hset : (((Kₑ D).map (νₑ D) : Subgroup (Aₑ D)) : Set (Aₑ D)) =
      Set.univ.pi fun i => ((D i).extension.unitsOrdZero : Set _) := by
    ext b
    simp only [SetLike.mem_coe, Set.mem_pi, Set.mem_univ, true_implies]
    exact mem_map_νₑ_Kₑ_iff D b
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D i).extension.isOpen_unitsOrdZero

/-- Base change of multipliers preserves and reflects multipliers of the product levels. -/
theorem extendScalars_mem_map_Kₑ_iff (a : A₀ D) :
    (extendScalars D) a ∈ (Kₑ D).map (νₑ D) ↔ a ∈ (K₀ D).map (ν₀ D) := by
  rw [(mem_map_νₑ_Kₑ_iff D), (mem_map_ν₀_K₀_iff D)]
  refine forall_congr' fun i => ?_
  obtain ⟨j⟩ : Nonempty (D i).extension.I := inferInstance
  have hk (k : (D i).extension.I) :
      ((D i).extension.localData k).ord
          ((((extendScalars D) a i : (D i).extension.Lˣ) :
            (D i).extension.L) k) =
        (LocalFieldData.ofInstances (F i)).ord ((a i : (F i)ˣ) : F i) :=
    (D i).extension.ord_algebraMap k _
  exact ⟨fun h => (hk j).symm.trans (h j), fun h k => (hk k).trans h⟩


/-- The conjugators staying in the twisted multiplier-one chart have fixed multiplier. -/
def fixed : Subgroup (Aₑ D) :=
  (νₑ D).range ⊓ (scalarAction D).toMonoidHom.eqLocus (MonoidHom.id _)

theorem twisted_mem_iff (δ : Jₑ D) (g : Pₑ D) :
    twistedConj (action D).toMonoidHom g δ.val ∈ Jₑ D ↔ νₑ D g ∈ fixed D := by
  have h := twistedConj_mem_comap_iff (νₑ D) ⊥ (action D).toMonoidHom
    (scalarAction D).toMonoidHom (νₑ_action D) δ g
  unfold Jₑ
  rw [h, inf_bot_eq]
  exact and_congr_right fun _ => div_eq_one

omit [NeZero n] in
theorem chartClassIndexing₀ [Finite I] (x : J₀ D) :
    ChartClassIndexing (ν₀ D) ⊥ (ν₀ D).range (MonoidHom.id _) x := by
  have : (squares₀ D).FiniteIndex := finiteIndex_range_sq_pi (K := F)
  refine chartClassIndexing_of_finite _ _ _ _ x le_rfl
    (sup_le (Subgroup.map_le_range _ _) inf_le_left) ?_ ?_
  · exact finite_quotient_of_le_sup_inf (MonoidHom.id _) (squares₀ D) ⊥ (ν₀ D).range _ _
      ((squares₀_le_map_twistedCentralizer D x.val).trans (Subgroup.map_le_range _ _))
      (fun b hb => ⟨Subgroup.mem_sup_left ⟨b, rfl⟩, hb⟩)
      (sup_le_sup_right (squares₀_le_map_twistedCentralizer D x.val) _)
  · intro g
    exact ⟨fun _ => ⟨g, rfl⟩, fun _ => twistedConj_id_mem_comap (ν₀ D) ⊥ x g⟩

theorem chartClassIndexingₑ [Finite I] (δ : Jₑ D) :
    ChartClassIndexing (νₑ D) ⊥ (fixed D) (action D).toMonoidHom δ := by
  have : (squares₀ D).FiniteIndex := finiteIndex_range_sq_pi (K := F)
  refine chartClassIndexing_of_finite _ _ _ _ δ inf_le_left ?_ ?_ (twisted_mem_iff D δ)
  · rw [inf_bot_eq, sup_bot_eq]
    rintro _ ⟨g, hg, rfl⟩
    apply (twisted_mem_iff D δ g).mp
    exact (show twistedConj (action D).toMonoidHom g δ.val = δ.val from hg).symm ▸ δ.property
  · exact finite_quotient_of_le_sup_inf (extendScalars D) (squares₀ D) ⊥ (νₑ D).range _ _
      ((squares₀_le_map_twistedCentralizerₑ D δ.val).trans (Subgroup.map_le_range _ _))
      (fun b hb => ⟨Subgroup.mem_sup_left (mem_range_extendScalars_of_fixed D b hb.2), hb.1⟩)
      (sup_le_sup_right (squares₀_le_map_twistedCentralizerₑ D δ.val) _)

theorem level_le_centralizer (x : P₀ D) :
    (K₀ D).map (ν₀ D) ≤ (twistedCentralizer (MonoidHom.id _) x).map (ν₀ D) := by
  rintro _ ⟨k, hk, rfl⟩
  choose z _ _ hzc hzν using fun i => (D i).base.exists_central_of_mem_K (hk i (Set.mem_univ i))
  refine ⟨z, ?_, funext hzν⟩
  have he : x * z = z * x := funext fun i => (hzc i (x i)).symm
  change z⁻¹ * x * z = x
  rw [mul_assoc, he, inv_mul_cancel_left]

theorem fixed_level_le_centralizer (δ : Pₑ D) :
    fixed D ⊓ (Kₑ D).map (νₑ D) ≤ (twistedCentralizer (action D).toMonoidHom δ).map (νₑ D) := by
  rintro b ⟨⟨-, hb⟩, hk⟩
  have hfix : scalarAction D b = b := hb
  have h (i : I) := (D i).exists_fixed_central (b i) ((mem_map_νₑ_Kₑ_iff D b).mp hk i)
    (Units.ext (congrArg Units.val (congrFun hfix i)))
  choose z _ hzc hzσ hzν using h
  refine ⟨z, ?_, funext hzν⟩
  have he : δ * z = z * δ := funext fun i => (hzc i (δ i)).symm
  have hs : (action D).toMonoidHom z = z := funext hzσ
  change z⁻¹ * δ * (action D).toMonoidHom z = δ
  rw [hs, mul_assoc, he, inv_mul_cancel_left]

/-- Nonvanishing of a spherical extension forces the conjugator multiplier to be
fixed modulo the unit multipliers. -/
theorem support_twisted (δ : Jₑ D) (φ : SchwartzBruhat (Jₑ D)) (Φ : SchwartzBruhat (Pₑ D))
    (hΦ : IsChartSphericalExtension (Jₑ D) (Kₑ D) φ Φ) (g : Pₑ D)
    (hg : Φ (twistedConj (action D).toMonoidHom g δ.val) ≠ 0) :
    νₑ D g ∈ fixed D ⊔ (Kₑ D).map (νₑ D) := by
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hΦ.support
    (show twistedConj (action D).toMonoidHom g δ.val ∈ Function.support (Φ : Pₑ D → ℂ) from hg))
  obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp hx
  have h := congrArg (νₑ D) he
  have hδ : νₑ D δ.val = 1 := δ.property
  have hx' : νₑ D x.val = 1 := x.property
  change νₑ D (g⁻¹ * δ.val * action D g) = _ at h
  rw [map_mul, map_mul, map_inv, νₑ_action, map_mul, map_mul, hδ, hx', mul_one, mul_one] at h
  have hcb : scalarAction D (νₑ D g) / νₑ D g ∈ (Kₑ D).map (νₑ D) := by
    rw [div_eq_inv_mul, h, ← map_mul]
    exact ⟨_, (Kₑ D).mul_mem hk₁ hk₂, rfl⟩
  choose a ha using fun i => (D i).extension.exists_div_algebraMap_mem_unitsOrdZero (D i).cyclic
    (νₑ D g i) ((mem_map_νₑ_Kₑ_iff D _).mp hcb i)
  have hu : νₑ D g / extendScalars D a ∈ (Kₑ D).map (νₑ D) := (mem_map_νₑ_Kₑ_iff D _).mpr ha
  have hf : extendScalars D a ∈ fixed D := by
    refine ⟨?_, scalarAction_extendScalars D a⟩
    have hb := (νₑ D).range.div_mem (show νₑ D g ∈ (νₑ D).range from ⟨g, rfl⟩)
      (Subgroup.map_le_range (νₑ D) (Kₑ D) hu)
    rwa [div_div_cancel] at hb
  have := Subgroup.mul_mem_sup hf hu
  rwa [mul_div_cancel] at this

attribute [local instance] scF scL

variable [Fintype I] {γ : P₀ D}

theorem disintegration₀ (hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i))
    (x : J₀ D) (hx : x.val ∈ ordinaryFibre D γ) :
    HasChartOrbitalDisintegration (ν₀ D) ⊥ (K₀ D) (MonoidHom.id _) x := by
  refine hasChartOrbitalDisintegration_of_integrable (chartClassIndexing₀ D x) (continuous_ν₀ D)
    continuous_id (isClosed_J₀ D) (fun _ h => h) (isOpen_K₀ D) (isCompact_K₀ D)
    (isOpen_map_ν₀_K₀ D) (inf_le_right.trans ((level_le_centralizer D x.val).trans le_sup_left)) ?_ ?_
  · intro _ _ _ g _
    exact Subgroup.mem_sup_left ⟨g, rfl⟩
  · exact HasIntegrableOrbitalMeasure.pi (MonoidHom.id (P₀ D))
      (fun i => MonoidHom.id (D i).base.G) x.val (fun _ _ => rfl) (fun _ => continuous_id)
      fun i => ((D i).integrableOrbitalMeasures (hγ i)).1 _ (hx i)

theorem disintegrationₑ (hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i))
    (δ : Jₑ D) (hδ : δ.val ∈ twistedFibre D γ) :
    HasChartOrbitalDisintegration (νₑ D) ⊥ (Kₑ D) (action D).toMonoidHom δ := by
  refine hasChartOrbitalDisintegration_of_integrable (chartClassIndexingₑ D δ) (continuous_νₑ D)
    (continuous_action D) (isClosed_Jₑ D) ?_ (isOpen_Kₑ D) (isCompact_Kₑ D)
    (isOpen_map_νₑ_Kₑ D) ((fixed_level_le_centralizer D δ.val).trans le_sup_left)
    (support_twisted D δ) ?_
  · intro k hk i h
    exact ((D i).action_mem_hyperspecial_iff _).mpr (hk i h)
  · exact HasIntegrableOrbitalMeasure.pi (action D).toMonoidHom
      (fun i => (D i).action.toMonoidHom) δ.val (fun _ _ => rfl) (fun i => (D i).continuous_action)
      fun i => ((D i).integrableOrbitalMeasures (hγ i)).2 _ (hδ i)

attribute [local instance] haarF haarL

theorem volume_K₀ : (Measure.pi fun i => (D i).base.normalizedHaar) (K₀ D : Set (P₀ D)) = 1 := by
  rw [K₀, Subgroup.coe_pi, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => (D i).base.normalizedHaar_K

theorem volume_Kₑ : (Measure.pi fun i => (D i).upper.normalizedHaar) (Kₑ D : Set (Pₑ D)) = 1 := by
  rw [Kₑ, Subgroup.coe_pi, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => (D i).upper.normalizedHaar_K

omit [Fintype I] [NeZero n] in
theorem extendScalars_injective : Function.Injective (extendScalars D) := by
  intro a b h
  funext i
  apply Units.ext
  have : Nontrivial (D i).extension.L := by
    obtain ⟨j⟩ := (D i).extension.nonempty
    exact Pi.nontrivial_at j
  exact (algebraMap (F i) (D i).extension.L).injective
    (congrArg (fun x : Aₑ D => ((x i : (D i).extension.Lˣ) : (D i).extension.L)) h)

end Langlands.BaseChange.Unitary.RelativeProduct
