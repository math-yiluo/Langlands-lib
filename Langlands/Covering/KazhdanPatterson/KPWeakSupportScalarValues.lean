import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar

/-! # Scalar values from weak cuspidal support -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Weak classes have a well-defined scalar value on the lift of `a ^ n I`. -/
def kpWeakClassScalarValue (a : Fˣ) (cls : KPWeakClass hn K H c D ε) : ℂ := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 cls.1).Extension := (D cls.1).topology
  refine Quotient.liftOn cls.2 (fun V => kpScalarPowerValue V.1 a) ?_
  intro V W h
  exact scalarPowerClassValue_eq_of_weakEquivalence (fun s => 𝒢 s) D n hA ε hn a V.1 W.1 V.2 h

@[simp]
theorem kpWeakClassScalarValue_of {s : ℕ} (a : Fˣ) (V : KPFamilyRep K H c ε D s)
    (hV : letI := (D s).topology; V.obj.IsIrreducible) :
    kpWeakClassScalarValue hn K H c D ε hA a (kpWeakClassOf hn K H c D ε V hV) =
      kpScalarPowerValue V a := rfl

theorem kpWeakClassScalarValue_ne_zero (a : Fˣ) (cls : KPWeakClass hn K H c D ε) :
    kpWeakClassScalarValue hn K H c D ε hA a cls ≠ 0 := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  obtain ⟨s, q⟩ := cls
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  induction q using Quotient.inductionOn with
  | h V =>
    exact (scalarPowerClassValue_acts (fun t => 𝒢 t) D n hA s a V.1.obj V.2).1

set_option maxHeartbeats 4000000 in
/-- On an ambient scalar-power lift, the character of a metaplectic tensor is the
product of the scalar power values of its irreducible factors. -/
theorem IsGenuineMetaplecticTensorProduct.character_scalarPowerLift_eq_prod
    {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id _) (B.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (a : Fˣ) :
    (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) =
      ∏ i, kpScalarPowerValue (π i) a := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let b (i : Fin B.length) := kpScalarPowerValue (π i) a
  have hb (i : Fin B.length) :
      letI := (D (B.size i)).topology
      ∀ v : (π i).obj, (π i).obj.representation (scalarPowerLift (𝒢 (B.size i)) n a) v =
        b i • v :=
    (scalarPowerClassValue_acts (fun s => 𝒢 s) D n hA (B.size i) a (π i).obj (hπ i)).2
  let z : Subgroup.center (𝒢 r).Extension :=
    ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩
  let y := coveredLeviPowerEquiv B n (𝒢 r) (coveredLeviScalarPowerLift B n (𝒢 r) a)
  obtain ⟨_, hω, f, x, hx⟩ := hτ
  have h := (SmoothRep.hom f).isIntertwining _ _ y x
  rw [coveredLeviBlockPowerTensor_scalarPowerLift B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π hm a b hb x,
    map_smul] at h
  have hact : τ.obj.representation
      (⟨(z : (𝒢 r).Extension), center_le_leviPreimage B (𝒢 r) z.property⟩ : leviPreimage B (𝒢 r))
      (SmoothRep.hom f x) = (∏ i, b i) • SmoothRep.hom f x := h.symm
  exact smul_left_injective ℂ hx ((hω z (SmoothRep.hom f x)).symm.trans hact)

set_option maxHeartbeats 4000000 in
/-- The scalar power value of an irreducible representation is the product of the
values of the classes in any weak cuspidal support, with multiplicity. -/
theorem IsKPWeakCuspidalSupport.scalarPowerValue_eq_prod
    (hmd : ∀ (s : ℕ) (B : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (𝒢 s) (MonoidHom.id _)
      (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {V : KPFamilyRep K H c ε D r}
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    {S : Multiset (KPWeakClass hn K H c D ε)} (hS : IsKPWeakCuspidalSupport hn hA K H c D ε V S)
    (a : Fˣ) :
    kpScalarPowerValue V a = (S.map (kpWeakClassScalarValue hn K H c D ε hA a)).prod := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨B, hB, m, ω, π, hπ, τ, hτ, _, ⟨j, hj⟩, rfl⟩ := hS
  have hr : 0 < r := by
    have h := Finset.single_le_sum (f := B.size) (fun i _ => Nat.zero_le (B.size i))
      (Finset.mem_univ ⟨0, hB⟩)
    rw [B.sum_eq] at h
    exact (B.positive ⟨0, hB⟩).trans_le h
  obtain ⟨m', hm'⟩ := hmd r B hr
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m m' hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  let P := (kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ
  have hP := kpInduced_hasCentralCharacter (hn := hn) ω P τ hτ.2.1 ⟨Iso.refl _⟩
  rw [kpScalarPowerValue_eq_character V hV ω (hP.of_injective (SmoothRep.hom j) hj) hA a,
    hτ'.character_scalarPowerLift_eq_prod hn K H c D ε hA B hB π hπ m' hm' ω τ a]
  simp only [Multiset.map_map, Function.comp_apply, kpWeakClassScalarValue_of]
  rfl

set_option maxHeartbeats 4000000 in
/-- On the power of a lifted scalar in one block, a metaplectic tensor acts by the
product of the scalar values in the weak support of that block's factor, times
the coefficient relating the powered lift to the section lift. -/
theorem IsGenuineMetaplecticTensorProduct.blockScalarPower_action_of_weakSupport
    (hmd : ∀ (s : ℕ) (B : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (𝒢 s) (MonoidHom.id _)
      (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id _) (B.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (i : Fin B.length) (hπ : letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {S : Multiset (KPWeakClass hn K H c D ε)} (hS : IsKPWeakCuspidalSupport hn hA K H c D ε (π i) S)
    (a : Fˣ) :
    letI := (D r).topology
    ∀ v : τ.obj, τ.obj.representation
      (coveredLeviBlockScalarPower B (𝒢 r) (fun j => K (B.size j)) H c m n i a) v =
        ((ε.val (coverScalarPower (𝒢 (B.size i)) n a).left : ℂ) *
          (S.map (kpWeakClassScalarValue hn K H c D ε hA a)).prod) • v := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  rw [← hS.scalarPowerValue_eq_prod hn K H c D ε hA hmd hπ a]
  apply hτ.blockScalarPower_action B n (𝒢 r) hn (D r) ε
    (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB i a
  let : TopologicalSpace (𝒢 (B.size i)).Extension := (D (B.size i)).topology
  let t := coverScalarPower (𝒢 (B.size i)) n a
  let b := scalarPowerLift (𝒢 (B.size i)) n a
  have ht : inl (𝒢 (B.size i)) t.left * b = t := by
    have h := inl_mul_sectionMap (𝒢 (B.size i)) t
    change inl (𝒢 (B.size i)) t.left * sectionMap (𝒢 (B.size i))
      (projection (𝒢 (B.size i)) t) = t at h
    rw [show projection (𝒢 (B.size i)) t = _ from projection_coverScalarPower _ n a] at h
    exact h
  have hact := (scalarPowerClassValue_acts (fun s => 𝒢 s) D n hA (B.size i) a (π i).obj hπ).2
  intro v
  change (π i).obj.representation t v = ((ε.val t.left : ℂ) * kpScalarPowerValue (π i) a) • v
  calc
    (π i).obj.representation t v =
        (π i).obj.representation (inl (𝒢 (B.size i)) t.left * b) v :=
      congrArg (fun x => (π i).obj.representation x v) ht.symm
    _ = _ := by
      rw [map_mul, Module.End.mul_apply, hact, (π i).property, smul_smul]
      rfl

include hn hA in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The change from a section lift to a powered lift has a coefficient of unit modulus. -/
theorem norm_coverScalarPower_coefficient (s : ℕ) (a : Fˣ) :
    ‖(ε.val (coverScalarPower (𝒢 s) n a).left : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (fun h => hn (by rw [h, Nat.cast_zero]))
  rw [← Units.val_pow_eq_pow_val, ← map_pow, hA, map_one, Units.val_one]

end Langlands.KazhdanPatterson
