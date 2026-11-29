import Langlands.Correspondence.Laumon.SlopeCalculus
import Langlands.Galois.Local.ResidueProjectionInertia
import Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteInertiaProof
import Langlands.Representation.Smooth.FixedVectors.OrderProof

/-!
# Slope summands under twisting by a character

Elementary properties of the groups `G^{u+}` and of the slope summands of
`Langlands.Correspondence.Laumon.Slopes`, and the effect on the slope summands of twisting by a
character `χ` that is trivial on `G^{u+}` and nontrivial at some element of `G^u` (a line of
slope `u`, Katz 1983, pp. 214–215, Laumon 1987, (2.1.2.7)):

* above `u`, the slope summands of `V` and of the twist agree;
* every slope summand of `V` of slope `< u` lies in the slope-`u` summand of the twist, and
  conversely.

It also records the properties of the character line `ladicCharacterLine χ` used with these
results: it is irreducible, of rank one, and its continuity and finite model give those of the
character and of every twist by it.
-/

noncomputable section

universe uK uΩ uH uV

open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia
  localAbsoluteUpperRamificationGroup_antitone localAbsoluteUpperRamificationGroup_isClosed)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

section Groups

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- At `u = 0`, `G^{0+}` is wild inertia (both are the closure of the union of the `G^v`,
`v > 0`). -/
theorem upperPlusRamificationGroup_zero :
    upperPlusRamificationGroup K Ω 0 = localWildInertia K Ω :=
  rfl

/-- The groups `G^{u+}` decrease with `u`. -/
theorem upperPlusRamificationGroup_antitone : Antitone (upperPlusRamificationGroup K Ω) := by
  intro u v huv
  exact Subgroup.topologicalClosure_mono (iSup₂_le fun w hw =>
    le_iSup₂_of_le (f := fun (w : ℝ) (_ : u < w) => localAbsoluteUpperRamificationGroup K Ω w)
      w (huv.trans_lt hw) le_rfl)

/-- `G^{u+} ⊆ G^u`, since `G^u` is closed and contains every `G^v`, `v > u`. -/
theorem upperPlusRamificationGroup_le (u : ℝ) :
    upperPlusRamificationGroup K Ω u ≤ localAbsoluteUpperRamificationGroup K Ω u :=
  Subgroup.topologicalClosure_minimal _
    (iSup₂_le fun _ hv => localAbsoluteUpperRamificationGroup_antitone K Ω hv.le)
    (localAbsoluteUpperRamificationGroup_isClosed K Ω u)

/-- Wild inertia lies in inertia: `G^0` is inertia, which is closed. -/
theorem localWildInertia_le_absoluteInertia : localWildInertia K Ω ≤ absoluteInertia K Ω := by
  rw [← upperPlusRamificationGroup_zero]
  refine Subgroup.topologicalClosure_minimal _ (iSup₂_le fun v hv => ?_)
    (Langlands.LocalGalois.SepClosed.isClosed_absoluteInertia K Ω)
  rw [← Langlands.Ramification.Local.absoluteUpperInertia K Ω]
  exact localAbsoluteUpperRamificationGroup_antitone K Ω hv.le

end Groups

section FixedVectors

variable {R : Type*} {G : Type*} {V : Type*} [CommRing R] [Group G] [AddCommGroup V]
  [Module R V]

theorem mem_fixedVectors_iff {ρ : Representation R G V} {S : Subgroup G} {v : V} :
    v ∈ fixedVectors ρ S ↔ ∀ g ∈ S, ρ g v = v := by
  unfold fixedVectors
  rw [Representation.mem_invariants]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

end FixedVectors

section Irreducible

variable {k : Type*} {G : Type*} {V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation on a space without proper nonzero subspaces (for instance a line) is
irreducible. -/
theorem isIrreducible_of_isSimpleOrder_submodule [IsSimpleOrder (Submodule k V)]
    (ρ : Representation k G V) : Representation.IsIrreducible ρ := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule k V) = ⊤)
  · rcases eq_bot_or_eq_top S.toSubmodule with hS | hS
    · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
    · exact Or.inr (Subrepresentation.toSubmodule_injective hS)

end Irreducible

section Slopes

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- There are no negative slopes. -/
theorem slopeSummand_of_neg (A : FiniteRepresentation.{0, uH, uV} E H) {μ : ℝ} (hμ : μ < 0) :
    slopeSummand f A μ = ⊥ := by
  unfold slopeSummand
  rw [ite_eq_right hμ.ne, ite_eq_right (not_lt.mpr hμ.le)]

/-- For `μ ≥ 0`, the slope-`μ` summand is fixed by `G^{μ+}`. -/
theorem slopeSummand_le_fixedVectors (A : FiniteRepresentation.{0, uH, uV} E H) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    slopeSummand f A μ ≤
      fixedVectors A.representation ((upperPlusRamificationGroup K Ω μ).comap f) := by
  unfold slopeSummand
  split_ifs with h0 hpos
  · subst h0
    exact le_rfl
  · exact inf_le_left
  · exact absurd (lt_of_le_of_ne hμ (Ne.symm h0)) hpos

/-- For `μ > 0`, the slope-`μ` summand is contained in the span of the vectors `g v - v` with
`g ∈ G^μ`. -/
theorem slopeSummand_le_ker (A : FiniteRepresentation.{0, uH, uV} E H) {μ : ℝ} (hμ : 0 < μ) :
    slopeSummand f A μ ≤ Representation.Coinvariants.ker
      (A.representation.comp ((localAbsoluteUpperRamificationGroup K Ω μ).comap f).subtype) := by
  unfold slopeSummand
  rw [ite_eq_right hμ.ne', ite_eq_left hμ]
  exact inf_le_right

variable {V : Type uV} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
  [Module.Finite (PadicAlgCl ℓ) V]

/-- Two representations on the same space that agree on the preimage of `G^{u+}` have the same
slope summands above `u`. -/
theorem slopeSummand_of_eq_on_upperPlus (ρ σ : Representation E H V) {u : ℝ}
    (hσ : ∀ h, f h ∈ upperPlusRamificationGroup K Ω u → σ h = ρ h) {μ : ℝ} (hμ : u < μ) :
    slopeSummand f (FiniteRepresentation.of σ) μ =
      slopeSummand f (FiniteRepresentation.of ρ) μ := by
  have key : ∀ S : Subgroup H, S ≤ (upperPlusRamificationGroup K Ω u).comap f →
      (FiniteRepresentation.of σ).representation.comp S.subtype =
        (FiniteRepresentation.of ρ).representation.comp S.subtype := by
    intro S hS
    ext h v
    change σ (h : H) v = ρ (h : H) v
    rw [hσ _ (hS h.2)]
  unfold slopeSummand fixedVectors
  split_ifs with h0 hpos
  · subst h0
    rw [key ((localWildInertia K Ω).comap f)
      (Subgroup.comap_mono (upperPlusRamificationGroup_antitone K Ω hμ.le))]
  · rw [key _ (Subgroup.comap_mono (upperPlusRamificationGroup_antitone K Ω hμ.le)),
      key _ (Subgroup.comap_mono (localAbsoluteUpperRamificationGroup_le_upperPlus K Ω hμ))]
  · rfl

/-- Let `σ = c · ρ` for a function `c` trivial on the preimage of `G^{u+}`, `u > 0`, with
`c h₀ ≠ 1` for some `h₀` mapped into `G^u`. Then every slope summand of `ρ` of slope `μ < u`
lies in the slope-`u` summand of `σ`. -/
theorem slopeSummand_le_of_smul (ρ σ : Representation E H V) (c : H → E)
    (hσ : ∀ h, σ h = c h • ρ h) {u : ℝ} (hu : 0 < u)
    (hc : ∀ h, f h ∈ upperPlusRamificationGroup K Ω u → c h = 1)
    {h₀ : H} (hh₀ : f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω u) (hc₀ : c h₀ ≠ 1)
    {μ : ℝ} (hμ : μ < u) :
    slopeSummand f (FiniteRepresentation.of ρ) μ ≤
      slopeSummand f (FiniteRepresentation.of σ) u := by
  intro v hv
  rcases lt_or_ge μ 0 with hneg | hnn
  · rw [slopeSummand_of_neg f _ hneg, Submodule.mem_bot] at hv
    rw [hv]
    exact zero_mem _
  have hfix := mem_fixedVectors_iff.mp (slopeSummand_le_fixedVectors f _ hnn hv)
  have hρ : ∀ h, f h ∈ localAbsoluteUpperRamificationGroup K Ω u → ρ h v = v := fun h hh =>
    hfix h (localAbsoluteUpperRamificationGroup_le_upperPlus K Ω hμ hh)
  unfold slopeSummand
  rw [ite_eq_right hu.ne', ite_eq_left hu]
  refine ⟨mem_fixedVectors_iff.mpr fun h hh => ?_, ?_⟩
  · change σ h v = v
    rw [hσ, hc h hh, one_smul]
    exact hρ h (upperPlusRamificationGroup_le K Ω u hh)
  · have hne : c h₀ - 1 ≠ 0 := sub_ne_zero.mpr hc₀
    refine Representation.Coinvariants.mem_ker_of_eq
      (⟨h₀, hh₀⟩ : (localAbsoluteUpperRamificationGroup K Ω u).comap f) ((c h₀ - 1)⁻¹ • v) v ?_
    change σ h₀ ((c h₀ - 1)⁻¹ • v) - (c h₀ - 1)⁻¹ • v = v
    rw [map_smul, hσ, LinearMap.smul_apply, hρ h₀ hh₀, ← smul_sub,
      show c h₀ • v - v = (c h₀ - 1) • v by rw [sub_smul, one_smul], inv_smul_smul₀ hne]

end Slopes

section Twist

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

theorem twist_representation_apply (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    (h : H) :
    (FiniteRepresentation.twist χ A).representation h = (χ h : E) • A.representation h :=
  rfl

/-- If `χ` is trivial on the preimage of `G^{u+}`, twisting by `χ` does not change the slope
summands of slope `μ > u`. -/
theorem slopeSummand_twist_of_lt (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    {u : ℝ} (hχ : ∀ h, f h ∈ upperPlusRamificationGroup K Ω u → χ h = 1) {μ : ℝ}
    (hμ : u < μ) :
    slopeSummand f (FiniteRepresentation.twist χ A) μ = slopeSummand f A μ :=
  slopeSummand_of_eq_on_upperPlus f A.representation (Langlands.twist χ A.representation)
    (fun h hh => by
      change (χ h : E) • A.representation h = A.representation h
      rw [hχ h hh, Units.val_one, one_smul]) hμ

/-- Let `χ` be trivial on the preimage of `G^{u+}`, `u > 0`, and `χ h₀ ≠ 1` for some `h₀` mapped
into `G^u`. Then every slope summand of `A` of slope `μ < u` lies in the slope-`u` summand of the
twist by `χ`. -/
theorem slopeSummand_le_twist (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    {u : ℝ} (hu : 0 < u) (hχ : ∀ h, f h ∈ upperPlusRamificationGroup K Ω u → χ h = 1)
    {h₀ : H} (hh₀ : f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω u) (hχ₀ : χ h₀ ≠ 1)
    {μ : ℝ} (hμ : μ < u) :
    slopeSummand f A μ ≤ slopeSummand f (FiniteRepresentation.twist χ A) u :=
  slopeSummand_le_of_smul f A.representation (Langlands.twist χ A.representation)
    (fun h => (χ h : E)) (fun _ => rfl) hu
    (fun h hh => by rw [hχ h hh, Units.val_one]) hh₀
    (fun h => hχ₀ (Units.val_eq_one.mp h)) hμ

/-- Under the hypotheses of `slopeSummand_le_twist`, every slope summand of the twist of slope
`μ < u` lies in the slope-`u` summand of `A`. -/
theorem slopeSummand_twist_le (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    {u : ℝ} (hu : 0 < u) (hχ : ∀ h, f h ∈ upperPlusRamificationGroup K Ω u → χ h = 1)
    {h₀ : H} (hh₀ : f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω u) (hχ₀ : χ h₀ ≠ 1)
    {μ : ℝ} (hμ : μ < u) :
    slopeSummand f (FiniteRepresentation.twist χ A) μ ≤ slopeSummand f A u :=
  slopeSummand_le_of_smul f (Langlands.twist χ A.representation) A.representation
    (fun h => ((χ h)⁻¹ : Eˣ)) (fun h => by
      change A.representation h = (((χ h)⁻¹ : Eˣ) : E) • ((χ h : E) • A.representation h)
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]) hu
    (fun h hh => by rw [hχ h hh, inv_one, Units.val_one]) hh₀
    (fun h => hχ₀ (inv_eq_one.mp (Units.val_eq_one.mp h))) hμ

end Twist

section Line

variable {H : Type uH} [Group H] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

instance isSimpleOrder_submodule_ladicCharacterLine (χ : H →* Eˣ) :
    IsSimpleOrder (Submodule E (ladicCharacterLine χ)) :=
  inferInstanceAs (IsSimpleOrder (Submodule E E))

/-- The character line is irreducible. -/
theorem isIrreducible_ladicCharacterLine (χ : H →* Eˣ) :
    Representation.IsIrreducible (ladicCharacterLine χ).representation :=
  isIrreducible_of_isSimpleOrder_submodule _

/-- A continuous character line has a continuous character. -/
theorem continuous_of_isLadicContinuous_ladicCharacterLine [TopologicalSpace H] {χ : H →* Eˣ}
    (hχ : IsLadicContinuous ℓ (ladicCharacterLine χ)) : Continuous fun h => (χ h : E) := by
  let : TopologicalSpace (Module.End E E) := moduleTopology E (Module.End E E)
  have : IsModuleTopology E (Module.End E E) := ⟨rfl⟩
  have h1 : Continuous fun h : H => (χ h : E) • (1 : Module.End E E) := hχ
  have hev : Continuous (LinearMap.applyₗ (R := E) (M := E) (M₂ := E) (1 : E)) :=
    IsModuleTopology.continuous_of_linearMap _
  refine (hev.comp h1).congr fun h => ?_
  change (χ h : E) * 1 = (χ h : E)
  exact mul_one _

/-- A character line with a finite model has its values in a finite extension of `ℚ_ℓ`. -/
theorem exists_finite_of_isLadicDefinedOverFiniteExtension_ladicCharacterLine {χ : H →* Eˣ}
    (hχ : IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine χ)) :
    ∃ M : IntermediateField ℚ_[ℓ] E, FiniteDimensional ℚ_[ℓ] M ∧ ∀ h, (χ h : E) ∈ M := by
  obtain ⟨M, hM, b, hb⟩ := hχ
  refine ⟨M, hM, fun h => ?_⟩
  let j : Fin (Module.finrank E (ladicCharacterLine χ)) :=
    ⟨0, by rw [finrank_ladicCharacterLine]; exact Nat.one_pos⟩
  have hj := hb h j j
  rw [show (ladicCharacterLine χ).representation h (b j) = (χ h : E) • b j from rfl, map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hj
  exact hj

/-- Twisting a continuous representation by a continuous character keeps it continuous. -/
theorem isLadicContinuous_twist [TopologicalSpace H] {χ : H →* Eˣ}
    (hχ : Continuous fun h => (χ h : E)) {A : FiniteRepresentation.{0, uH, uV} E H}
    (hA : IsLadicContinuous ℓ A) : IsLadicContinuous ℓ (FiniteRepresentation.twist χ A) := by
  let : TopologicalSpace (Module.End E A) := moduleTopology E (Module.End E A)
  have : IsModuleTopology E (Module.End E A) := ⟨rfl⟩
  change Continuous (fun h : H => (χ h : E) • A.representation h)
  exact hχ.smul hA

/-- Twisting a representation with a finite model by a character with values in a finite
extension keeps a finite model. -/
theorem isLadicDefinedOverFiniteExtension_twist {χ : H →* Eˣ}
    (hχ : ∃ M : IntermediateField ℚ_[ℓ] E, FiniteDimensional ℚ_[ℓ] M ∧ ∀ h, (χ h : E) ∈ M)
    {A : FiniteRepresentation.{0, uH, uV} E H} (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (FiniteRepresentation.twist χ A) := by
  obtain ⟨L, hL, b, hb⟩ := hA
  obtain ⟨M, hM, hχ⟩ := hχ
  have := hL
  have := hM
  refine ⟨L ⊔ M, inferInstance, b, ?_⟩
  intro g i j
  change b.repr ((χ g : E) • A.representation g (b j)) i ∈ L ⊔ M
  rw [map_smul]
  exact mul_mem (IsConcreteLE.le_iff.mp le_sup_right (hχ g))
    (IsConcreteLE.le_iff.mp le_sup_left (hb g i j))

end Line

section LineSlope

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- If the character line is its own slope-`u` summand, `u > 0`, then `χ` is trivial on the
preimage of `G^{u+}` and nontrivial at some element mapped into `G^u`. -/
theorem ladicCharacterLine_break {χ : H →* Eˣ} {u : ℝ} (hu : 0 < u)
    (htop : slopeSummand f (ladicCharacterLine χ) u = ⊤) :
    (∀ h, f h ∈ upperPlusRamificationGroup K Ω u → χ h = 1) ∧
      ∃ h₀, f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω u ∧ χ h₀ ≠ 1 := by
  unfold slopeSummand at htop
  rw [ite_eq_right hu.ne', ite_eq_left hu, inf_eq_top_iff] at htop
  obtain ⟨hfix, hker⟩ := htop
  have hpos : 0 < Module.finrank E (ladicCharacterLine χ) := by
    rw [finrank_ladicCharacterLine]
    exact Nat.one_pos
  have : Nontrivial (ladicCharacterLine χ) := Module.nontrivial_of_finrank_pos hpos
  refine ⟨fun h hh => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : ladicCharacterLine χ)
    have h1 := mem_fixedVectors_iff.mp (hfix ▸ Submodule.mem_top :
      x ∈ fixedVectors (ladicCharacterLine χ).representation
        ((upperPlusRamificationGroup K Ω u).comap f)) h hh
    rw [ladicCharacterLine_representation_apply, ← sub_eq_zero,
      show (χ h : E) • x - x = ((χ h : E) - 1) • x by rw [sub_smul, one_smul],
      smul_eq_zero] at h1
    exact Units.val_eq_one.mp (sub_eq_zero.mp (h1.resolve_right hx))
  · by_contra hne
    have hne' : ∀ h₀, f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω u → χ h₀ = 1 :=
      fun h₀ hh₀ => by_contra fun h => hne ⟨h₀, hh₀, h⟩
    have hbot : Representation.Coinvariants.ker ((ladicCharacterLine χ).representation.comp
        ((localAbsoluteUpperRamificationGroup K Ω u).comap f).subtype) = ⊥ := by
      refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
      rintro _ ⟨⟨g, x⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]
      change (ladicCharacterLine χ).representation (g : H) x = x
      rw [ladicCharacterLine_representation_apply, hne' g g.2, Units.val_one, one_smul]
    exact bot_ne_top (hbot.symm.trans hker)

end LineSlope

end Langlands.Henniart.Laumon
