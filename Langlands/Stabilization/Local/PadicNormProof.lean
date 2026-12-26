import Langlands.Stabilization.Local.PadicNorm
import Langlands.Stabilization.Local.FixedPowerProof
import Langlands.ClassFieldTheory.Local.NormExistenceProof
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceAssembly
import Langlands.ClassFieldTheory.Local.UniverseZero.UniverseZeroModel
import Langlands.ClassFieldTheory.Local.FiniteArtinTransport
import Langlands.LocalField.Normalization.Proof
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Data.ZMod.QuotientGroup

/-! # A Galois-stable local norm subgroup -/

namespace Langlands.Stabilization.Local.PadicNorm

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms
open LocalClassField Multiplicative

universe u

private theorem index {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : G →* Multiplicative ℤ) (hd : IsCompact (d.ker : Set G)) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (x : G) (hx : x ∈ H) (hpos : (d x).toAdd ≠ 0) :
    H.FiniteIndex := by
  have hmap : (H.map d).index ≠ 0 := by
    have hle : AddSubgroup.zmultiples (d x).toAdd ≤ (H.map d).toAddSubgroup :=
      AddSubgroup.zmultiples_le.mpr (show d x ∈ H.map d from ⟨x, hx, rfl⟩)
    have ht := AddSubgroup.index_dvd_of_le hle
    rw [Int.index_zmultiples] at ht
    change (H.map d).index ∣ (d x).toAdd.natAbs at ht
    exact ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr hpos) ht
  rw [Subgroup.index_map] at hmap
  have hrel : H.relIndex d.ker ≠ 0 := by
    let : CompactSpace d.ker := isCompact_iff_compactSpace.mp hd
    let : DiscreteTopology (d.ker ⧸ H.subgroupOf d.ker) :=
      QuotientGroup.discreteTopology (hH.preimage continuous_subtype_val)
    let : Finite (d.ker ⧸ H.subgroupOf d.ker) := finite_of_compact_of_discrete
    exact Nat.card_pos.ne'
  constructor
  rw [← Subgroup.relIndex_mul_index (show H ≤ H ⊔ d.ker from le_sup_left),
    Subgroup.relIndex_sup_left]
  exact mul_ne_zero hrel (left_ne_zero_of_mul hmap)

variable {p : ℕ} [Fact p.Prime] (F K : PadicField.{u} p)

private theorem nonarch :
    letI := K.canonicalTopologicalData.topology
    NonarchimedeanGroup K.Carrierˣ := by
  let T := K.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let : NonarchimedeanRing K.Carrier := by
    convert! ValuativeRel.nonarchimedeanRing K.Carrier using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation K.Carrier)
  let : TotallyDisconnectedSpace K.Carrierˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine ⟨?_⟩
  intro U hU
  obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨H, hH⟩

variable [Algebra F.Carrier K.Carrier] [IsGalois F.Carrier K.Carrier]

open FiniteArtinTransport in
private theorem extension_of_stable (H : Subgroup K.Carrierˣ)
    (ho : letI := K.canonicalTopologicalData.topology
          IsOpen (H : Set K.Carrierˣ)) (hi : H.FiniteIndex)
    (hs : ∀ (g : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b,
      Units.mapEquiv g.toRingEquiv.toMulEquiv b ∈ H ↔ b ∈ H) :
    ∃ E : IntermediateField K.Carrier (AlgebraicClosure K.Carrier),
      FiniteDimensional K.Carrier E ∧ IsAbelianGalois K.Carrier E ∧
      IsGalois F.Carrier (E.restrictScalars F.Carrier) ∧
      (Units.map (Algebra.norm K.Carrier (S := E))).range = H := by
  obtain ⟨E, ⟨hE, hab, hn⟩, hu⟩ := ClassFieldTheory.Local.normSubgroupExistence p K H ho hi
  let := hE
  let := hab
  let L : FiniteAbelianExtension K.Carrier :=
    ⟨{ toIntermediateField := E, finiteDimensional := hE, isGalois := inferInstance }, inferInstance⟩
  refine ⟨E, hE, hab, ?_, hn⟩
  have hnormal : Normal F.Carrier (E.restrictScalars F.Carrier) := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro τ
    let g := τ.restrictNormal K.Carrier
    have hg : (algebraMap K.Carrier (AlgebraicClosure K.Carrier)).comp g.toRingEquiv.toRingHom =
        τ.toRingEquiv.toRingHom.comp (algebraMap K.Carrier (AlgebraicClosure K.Carrier)) :=
      RingHom.ext fun x => τ.restrictNormal_commutes K.Carrier x
    let L' := extension g.toRingEquiv τ.toRingEquiv hg L
    let : FiniteDimensional K.Carrier (intermediateField g.toRingEquiv τ.toRingEquiv hg E) :=
      L'.field.finiteDimensional
    have heq : L'.field.toIntermediateField = E := by
      apply hu
      refine ⟨L'.field.finiteDimensional,
        { toIsGalois := L'.field.isGalois, toIsMulCommutative := L'.property }, ?_⟩
      ext b
      obtain ⟨a, rfl⟩ := (Units.mapEquiv g.toRingEquiv.toMulEquiv).surjective b
      rw [hs]
      refine (mem_normSubgroup_map_iff g.toRingEquiv
        (fieldEquiv g.toRingEquiv τ.toRingEquiv hg E)
        (fieldEquiv_compatible g.toRingEquiv τ.toRingEquiv hg E) a).trans ?_
      exact iff_of_eq (congrArg (fun U : Subgroup K.Carrierˣ => a ∈ U) hn)
    rintro _ ⟨x, hx, rfl⟩
    change τ x ∈ E
    rw [← heq]
    change τ.symm (τ x) ∈ E
    rwa [AlgEquiv.symm_apply_apply]
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  exact { to_normal := hnormal }

theorem realize : Statement.{u} := by
  intro p _ F K _ _ _ _ D θ σ hσ
  let T := K.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := nonarch K
  let : CharZero K.Carrier := Algebra.charZero_of_charZero (Padic p) K.Carrier
  intro χ hχ hd
  obtain ⟨hcont, hcompact⟩ := WeilReciprocityExistence.orderHom_continuous_isCompact_ker K T
  let q : K.Carrierˣ := Units.mk0 (p : K.Carrier)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  let ρ : Multiplicative ℤ →* ℂˣ :=
    { toFun := fun m => two ^ m.toAdd
      map_one' := zpow_zero _
      map_mul' := fun a b => zpow_add _ a.toAdd b.toAdd }
  let η : K.Carrierˣ →ₜ* ℂˣ :=
    { toMonoidHom := ρ.comp T.orderHom
      continuous_toFun := (continuous_of_discreteTopology (f := ρ)).comp hcont }
  have hη : ∀ (g : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b,
      η (Units.mapEquiv g.toRingEquiv.toMulEquiv b) = η b := by
    intro g b
    change two ^ T.ord (g b) = two ^ T.ord b
    exact congrArg (fun m : ℤ => two ^ m)
      (UniverseZero.ord_eq_of_algEquiv (g.restrictScalars (Padic p)) T T b)
  have hq : ‖(η q : ℂ)‖ ≠ 1 := by
    change ‖((two ^ T.ord (p : K.Carrier) : ℂˣ) : ℂ)‖ ≠ 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    exact (one_lt_zpow₀ (show 1 < ‖(two : ℂ)‖ by change 1 < ‖(2 : ℂ)‖; norm_num)
      T.ord_prime_pos).ne'
  have hfix : ∀ g, (terms D θ σ hσ).first g (χ q) = χ q := by
    intro g
    rw [← hχ]
    exact congrArg χ (Units.ext (map_natCast g p))
  obtain ⟨hop, hpow⟩ := FixedPower.powers.{u,u} D θ
  obtain ⟨n, hn, hall⟩ := hpow σ hσ
  obtain ⟨φ, hφ, hφd, hp⟩ := hall (χ q) (hd q) hfix (η q) hq
  refine ⟨φ, η, hφ, hφd, ?_, ?_⟩
  · intro b hb
    change ρ (T.orderHom b) = 1
    rw [(T.mem_unitSubgroup_iff_orderHom b).mp hb, map_one]
  let δ := χ / φ.comp η
  let H := δ.toMonoidHom.ker
  have hmem (b) : b ∈ H ↔ χ b = φ (η b) := div_eq_one
  have hs (g : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b :
      Units.mapEquiv g.toRingEquiv.toMulEquiv b ∈ H ↔ b ∈ H := by
    rw [hmem, hmem, hχ, hη]
    rw [← hφ g (η b), ((terms D θ σ hσ).first g).injective.eq_iff, hφ]
  have hx : q ^ n ∈ H := by
    rw [hmem, map_pow, map_pow, map_pow, hp]
  have hpos : (T.orderHom (q ^ n)).toAdd ≠ 0 := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') T.ord_prime_pos.ne'
  have hi := index T.orderHom hcompact H (hop δ) _ hx hpos
  obtain ⟨E, hE, ha, hg, heq⟩ := extension_of_stable F K H (hop δ) hi hs
  exact ⟨E, hE, ha, hg, fun b => heq.symm ▸ hmem b⟩

end Langlands.Stabilization.Local.PadicNorm
