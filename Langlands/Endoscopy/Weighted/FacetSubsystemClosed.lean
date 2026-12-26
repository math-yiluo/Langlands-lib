import Langlands.Endoscopy.Weighted.FacetInclusion
import Langlands.Endoscopy.Weighted.FacetSubsystemTorus
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Closedness of the root set of a restricted chart -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

section Bracket

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem multiple_of_root_vector (a : p.rootIndex) {v w : Additive (lieKernel G K)}
    (hv : v ∈ weightSpace p.inclusion (p.rootDatum.root a)) (hv0 : v ≠ 0)
    (hw : w ∈ weightSpace p.inclusion (p.rootDatum.root a)) : ∃ t : K, w = t • v := by
  have hfin := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum a
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨v, hv⟩ : weightSpace p.inclusion (p.rootDatum.root a))
    (fun h => hv0 (congrArg Subtype.val h))).mp hfin ⟨w, hw⟩
  exact ⟨t, (congrArg Subtype.val ht).symm⟩

variable [LocallyOfFiniteType G.X.hom]

/-- Nonzero vectors in opposite root spaces bracket to a nonzero multiple of the
coroot tangent if two is nonzero in the field. -/
theorem SplitPinning.opposite_bracket (h2 : (2 : K) ≠ 0)
    (X : p.rootIndex → Additive (lieKernel G K))
    (hmem : ∀ a, X a ∈ weightSpace p.inclusion (p.rootDatum.root a))
    (hne : ∀ a, X a ≠ 0) (a : p.rootIndex) :
    ∃ κ : K, κ ≠ 0 ∧ ⁅X a, X (p.rootDatum.reflectionPerm a a)⁆ =
      κ • toralVector p (Lie.cocharacterTangent (p.rootDatum.coroot a)) := by
  let ξ := Lie.cocharacterTangent (p.rootDatum.coroot a)
  have hH : toralVector p ξ ≠ 0 := by
    intro hz
    have hb := PinnedOrbit.toral_bracket (p := p) ξ (hmem a)
    rw [hz, zero_lie, Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1,
      p.rootDatum.root_coroot_two, Int.cast_ofNat] at hb
    exact (smul_ne_zero h2 (hne a)) hb.symm
  obtain ⟨e, he, f, hf, hef⟩ := SplitKillingForm.exists_rootPair p.isConnectedReductive
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum a
  have ht : ⁅e, f⁆ = toralVector p ξ := by
    rw [hef]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.assoc (Lie.gmInfinitesimal (k := K) 1).val
      (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom p.inclusion.hom.hom).symm
  obtain ⟨c, hc⟩ := multiple_of_root_vector p a (hmem a) (hne a) he
  have hf' : f ∈ weightSpace p.inclusion (p.rootDatum.root (p.rootDatum.reflectionPerm a a)) := by
    rw [p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_self]
    exact hf
  obtain ⟨d, hd⟩ := multiple_of_root_vector p _ (hmem _) (hne _) hf'
  rw [hc, hd, smul_lie, lie_smul, smul_smul] at ht
  have hcd : c * d ≠ 0 := fun hz => hH (by rw [← ht, hz, zero_smul])
  exact ⟨(c * d)⁻¹, inv_ne_zero hcd, by rw [← ht, inv_smul_smul₀ hcd]⟩

/-- A Lie-stable subspace containing two root lines contains the root line of their
sum when this is a root and the first four positive integers are nonzero. -/
theorem SplitPinning.root_add_mem (X : p.rootIndex → Additive (lieKernel G K))
    (hmem : ∀ a, X a ∈ weightSpace p.inclusion (p.rootDatum.root a)) (hne : ∀ a, X a ≠ 0)
    (hK : ∀ n : ℕ, 0 < n → n < 5 → (n : K) ≠ 0)
    (V : Submodule K (Additive (lieKernel G K))) (hV : ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ ∈ V)
    {a b c : p.rootIndex} (ha : X a ∈ V) (hb : X b ∈ V)
    (hsum : p.rootDatum.root c = p.rootDatum.root a + p.rootDatum.root b) : X c ∈ V := by
  have h2 : (2 : K) ≠ 0 := by simpa using hK 2 (by decide) (by decide)
  obtain ⟨κ, hκ, he⟩ := SplitPinning.opposite_bracket p h2 X hmem hne a
  have hn := SplitPinning.lie_ne_zero p X hmem hne hK hκ
    (Lie.cocharacterTangent (p.rootDatum.coroot a)) (by
      intro ψ
      rw [Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1]) he
    (j := b) ⟨c, hsum⟩
  have hw := Lie.lie_mem_weightSpace_add p.inclusion (hmem a) (hmem b)
  rw [← hsum] at hw
  obtain ⟨s, hs⟩ := multiple_of_root_vector p c hw hn (hmem c)
  rw [hs]
  exact V.smul_mem s (hV _ ha _ hb)

end Bracket

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart W P} {w : Words W}

local notation "K" => SeparableClosure F
attribute [local instance] Facet.affineBaseChange Facet.relationsFinite

/-- A subset of the ambient root indices which is symmetric and closed under all
root sums that occur in the ambient set. -/
def ClosedSubsystem (D : BasedDatum.{i,x,y}) (R W : Set D.I) : Prop :=
  R ⊆ W ∧ (∀ x ∈ D.datum.root '' R, -x ∈ D.datum.root '' R) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ W, D.datum.root c = D.datum.root a + D.datum.root b → c ∈ R

private theorem natCast_closure_ne_zero (A : FieldFrame k F) (hp : 5 ≤ ringChar k)
    (n : ℕ) (hn : 0 < n) (h5 : n < 5) : (n : K) ≠ 0 := by
  intro he
  have hF : (n : F) = 0 := (algebraMap F K).injective (by rw [map_natCast, he, map_zero])
  have e : (n : FML.ringOfIntegers F) = 0 := Subtype.ext hF
  let f := A.residue.toRingHom.comp (IsLocalRing.residue (FML.ringOfIntegers F))
  have hk : (n : k) = 0 := by simpa only [map_natCast, map_zero] using congrArg f e
  rw [ringChar.spec] at hk
  have := Nat.le_of_dvd hn hk
  omega

/-- The differential of the subgroup inclusion, after aligning the tori, detects
precisely the root lines of the restricted chart. Its range is closed under brackets. -/
theorem Chart.Restricts.closedSubsystem {h : R ⊆ W} {j : C.G ⟶ M.G}
    (hj : M.Restricts C h j) {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) : ClosedSubsystem D R W := by
  refine ⟨h, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := C.L.index.surjective ⟨a, ha⟩
    let b := C.L.index (C.p.toSplitPinning.rootDatum.reflectionPerm i i)
    refine ⟨b, b.property, C.L.weight.injective ?_⟩
    change C.L.weight (D.datum.root (C.L.index _)) = C.L.weight (-D.datum.root (⟨a, ha⟩ : R))
    rw [← hi, C.L.root, map_neg, C.L.root, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  · intro a ha b hb c hc hsum
    let a' : W := ⟨a, h ha⟩
    let b' : W := ⟨b, h hb⟩
    let c' : W := ⟨c, hc⟩
    have h5 := five_le_of_good (a := a') (b := b') (d := c') hp hr hsum
    let q := hj.subsystem.placementWith C.p
    let V := LinearMap.range (Lie.targetMapLinear q.pinnedMap K)
    have hV : ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ ∈ V := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨⁅x, y⁆, Lie.targetMapLinear_lie q.pinnedMap x y⟩
    let p := M.p.toSplitPinning
    let X := fun i : p.rootIndex => M.raw (M.L.index i)
    have hmem (i : p.rootIndex) : X i ∈ weightSpace p.inclusion (p.rootDatum.root i) := by
      rw [← M.L.root]
      exact M.mem _
    have hroot (d : W) : p.rootDatum.root (M.L.index.symm d) = M.L.weight (D.datum.root d) := by
      rw [← M.L.root, Equiv.apply_symm_apply]
    have hs (d : W) : X (M.L.index.symm d) ∈ V ↔ d.val ∈ R := by
      dsimp only [X]
      rw [Equiv.apply_symm_apply]
      exact q.support hj.subsystem d
    apply (hs c').mp
    apply SplitPinning.root_add_mem p X hmem (fun i => M.nonzero _) (natCast_closure_ne_zero A h5)
      V hV ((hs a').mpr ha) ((hs b').mpr hb)
    rw [hroot, hroot, hroot, ← map_add]
    exact congrArg M.L.weight hsum

/-- A chart normalized by ambient words has a symmetric closed root set in good
residue characteristic. -/
theorem Chart.NormalizedBy.closedSubsystem (hC : C.NormalizedBy w) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    ClosedSubsystem D R W := by
  obtain ⟨M, h, j, _, hj⟩ := hC
  exact hj.closedSubsystem hp hr

end Langlands.Endoscopy.Weighted.Facet
