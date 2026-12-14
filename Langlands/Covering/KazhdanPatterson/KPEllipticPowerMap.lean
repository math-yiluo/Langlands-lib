import Langlands.Covering.KazhdanPatterson.KPEllipticTorusIndex
import Langlands.Covering.KazhdanPatterson.KPTorusPowerQuotient
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCompactWindow
import Mathlib.Topology.LocalAtTarget

/-! # Lifting powers between elliptic central quotients -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (T : WeylTorus F r)

local notation "B" => Subgroup.comap (projection G) T.val
local notation "Z" => Subgroup.subgroupOf (Subgroup.center (NormalizedTwoCocycle.Extension G)) B
local notation "W" => Subgroup.subgroupOf (Subgroup.center (GeneralLinear r F)) T.val

private theorem power_map (D : LocalSplitData (projection G)) (hr : 0 < r)
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
    (hT : ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val)
    (hz : ∀ b : G.Extension, b ∈ Subgroup.center G.Extension ↔
      ∃ u : Fˣ, projection G b = scalar (u ^ scalarCenterExponent n r c)) :
    letI := D.topology
    ∃ φ : (T.val ⧸ W) →* (B ⧸ Z), Continuous φ ∧ φ.range.FiniteIndex ∧
      (φ.range.index : ℝ) = ((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2 ∧
      (∀ (t : T.val) (b : B), projection G b.val = t.val ^ n →
        φ (QuotientGroup.mk t) = QuotientGroup.mk b) ∧
      (∀ (b : B) (z : Subgroup.center G.Extension) (x : GeneralLinear r F),
        IsRegularSemisimple (projection G b.val) → projection G b.val = projection G z.val * x ^ n →
        QuotientGroup.mk b ∈ φ.range) := by
  let := D.topology
  let : CommGroup T.val := { (inferInstance : Group T.val) with
    mul_comm := fun x y => Subtype.ext (T.val_commute x y).eq }
  let π := (projection G).subgroupComap T.val
  have hc : Continuous π := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
  have ho : IsOpenMap π := D.isOpenMap_projection.restrictPreimage T.val
  have hs : Function.Surjective π := by
    intro t
    obtain ⟨b, hb⟩ := projection_surjective G t.val
    exact ⟨⟨b, show projection G b ∈ T.val by rw [hb]; exact t.property⟩, Subtype.ext hb⟩
  have hk : π.ker ≤ Z := by
    intro b hb
    apply G.ker_projection_le_center
    exact congrArg Subtype.val (show π b = 1 from hb)
  have hw (t : T.val) (ht : t ∈ W) : t ^ n ∈ Subgroup.map π Z := by
    change t.val ∈ Subgroup.center (GeneralLinear r F) at ht
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at ht
    obtain ⟨a, ha⟩ := ht
    have he : projection G (scalarPowerLift G n a) = (t ^ n : T.val).val := by
      rw [projection_scalarPowerLift, map_pow, Subgroup.coe_pow]
      exact congrArg (· ^ n) ha
    exact ⟨⟨scalarPowerLift G n a, by rw [Subgroup.mem_comap, he]; exact (t ^ n : T.val).property⟩,
      scalarPowerLift_mem_center G n hA a, Subtype.ext he⟩
  obtain ⟨φ, hφ, hval, him, hi⟩ := kpTorusPowerQuotient π W Z n hc ho hs hk hw
  let U := (powMonoidHom (α := T.val) n).range ⊔ Subgroup.map π Z
  have hu (t : T.val) : t ∈ U ↔ ∃ (y : T.val) (u : Fˣ),
      y.val ^ n * scalar (u ^ scalarCenterExponent n r c) = t.val := by
    rw [Subgroup.mem_sup]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨u, he⟩ := (hz b.val).mp hb
      exact ⟨y, u, by rw [← he]; rfl⟩
    · rintro ⟨y, u, he⟩
      obtain ⟨b, hb⟩ := projection_surjective G (scalar (u ^ scalarCenterExponent n r c))
      have hm : projection G b ∈ T.val := by
        obtain ⟨g, _, ht⟩ := hT
        rw [hb, ← ht]
        exact scalar_mem_glCentralizer _ _
      exact ⟨y ^ n, ⟨y, rfl⟩, _, ⟨⟨b, hm⟩, (hz b).mpr ⟨u, hb⟩, rfl⟩,
        Subtype.ext (show y.val ^ n * projection G b = t.val by rw [hb, he])⟩
  obtain ⟨hf, _, hidx⟩ := kpEllipticTorusIndex F r n hr hζ c T hT U hu
  refine ⟨φ, hφ, ⟨by rw [hi]; exact hf.index_ne_zero⟩, by rw [hi]; exact hidx,
    fun t b hb => hval t b (Subtype.ext hb), ?_⟩
  intro b z x hreg he
  obtain ⟨u, hz'⟩ := (hz z.val).mp z.property
  rw [hz', (show Commute (scalar (u ^ scalarCenterExponent n r c)) (x ^ n) from
    Matrix.GeneralLinearGroup.scalar_commute _ _).eq] at he
  have hx : x ∈ T.val := by
    rw [← T.glCentralizer_eq (γ := π b) hreg, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff]
    change Commute x (projection G b.val)
    rw [he]
    exact ((Commute.refl x).pow_right n).mul_right (Matrix.GeneralLinearGroup.scalar_commute _ _).symm
  exact (him b).mpr ((hu (π b)).mpr ⟨⟨x, hx⟩, u, he.symm⟩)

end

/-- The power map on an elliptic torus lifts continuously modulo the covering center.
Its image contains every good regular class and has index `(n/C)^2`. -/
def KPEllipticPowerMapStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (T : WeylTorus F r),
    (∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val) →
    letI := D.topology
    let L := T.val.comap (projection G)
    let Z := (Subgroup.center G.Extension).subgroupOf L
    let W := (Subgroup.center (GeneralLinear r F)).subgroupOf T.val
    ∃ φ : (T.val ⧸ W) →* (L ⧸ Z), Continuous φ ∧ φ.range.FiniteIndex ∧
      (φ.range.index : ℝ) = ((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2 ∧
      (∀ (t : T.val) (b : L), projection G b.val = t.val ^ n →
        φ (QuotientGroup.mk t) = QuotientGroup.mk b) ∧
      (∀ b : L, IsRegularSemisimple (projection G b.val) →
        IsGoodCoverElement (projection G) b.val → QuotientGroup.mk b ∈ φ.range)

theorem kpEllipticPowerMap : KPEllipticPowerMapStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D T hT
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  obtain ⟨ζ, hζ'⟩ := id hζ
  have hprim := (mem_primitiveRoots (NeZero.pos n)).mp hζ'
  have hu : IsPrimitiveRoot (Units.mk0 ζ (hprim.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hprim
  have hz := cover_mem_center_iff_scalarCenterExponent G H c hG hr (hilbertParameter_skew hζ hH)
    n (NeZero.pos n) hn hA (hilbertParameter_radical hζ hA hH) hu
  obtain ⟨φ, hφ, hf, hi, hv, hs⟩ := power_map G T D hr hζ hA c hT hz
  refine ⟨φ, hφ, hf, hi, hv, ?_⟩
  intro b hb hg
  obtain ⟨z, x, he, _⟩ := kpGoodRegularSupport F n hζ hn hA H hH r hr c hc ψ hψ b.val hb hg
  exact hs b z x hb he

end Langlands.KazhdanPatterson
