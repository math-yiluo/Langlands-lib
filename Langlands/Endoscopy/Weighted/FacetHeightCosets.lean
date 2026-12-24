import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.CoverMeasures

/-! # Height and finite action on cosets of a smaller compact -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

namespace CosetAverage

variable {G Γ L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group Γ] {K V : Subgroup G}
  (dg : Measure G) [dg.IsHaarMeasure]

/-- Average over an open compact decomposed into finitely many left cosets. -/
theorem cosets [Fintype L] (ho : IsOpen (V : Set G))
    (hc : IsCompact (K : Set G)) (x : L → K)
    (hx : ∀ g ∈ K, ∃! j, (x j).val⁻¹ * g ∈ V)
    (s : Set G) (hs : IsOpen s) (hsub : s ⊆ K) :
    dg.real s = ∑ j, dg.real ((fun b => (x j).val * b) ⁻¹' s ∩ (V : Set G)) := by
  let t (j : L) := s ∩ (fun g => (x j).val⁻¹ * g) ⁻¹' (V : Set G)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset L)) t := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun g ha hb => hab ((hx g (hsub ha.1)).unique ha.2 hb.2)
  have hm (j) : MeasurableSet (t j) :=
    (hs.inter (ho.preimage (continuous_const.mul continuous_id))).measurableSet
  have hf (j) : dg (t j) ≠ ⊤ :=
    ((measure_mono (show t j ⊆ K from fun g hg => hsub hg.1)).trans_lt hc.measure_lt_top).ne
  have hu : (⋃ j ∈ (Finset.univ : Finset L), t j) = s := by
    ext g
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · exact fun ⟨_, hg⟩ => hg.1
    · intro hg
      obtain ⟨j, hj, _⟩ := hx g (hsub hg)
      exact ⟨j, hg, hj⟩
  calc
    dg.real s = ∑ j, dg.real (t j) := by
      rw [← measureReal_biUnion_finset hd (fun j _ => hm j) (fun j _ => hf j), hu]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : (fun b => (x j).val * b) ⁻¹' t j =
          (fun b => (x j).val * b) ⁻¹' s ∩ (V : Set G) := by
        ext b
        simp only [t, Set.mem_inter_iff, Set.mem_preimage, inv_mul_cancel_left]
      rw [← he, Measure.real, Measure.real, measure_preimage_mul]

/-- The fibres of a finite action are equimeasurable on a right invariant test
if the right symmetry subgroup realizes all the action values. -/
theorem uniform [dg.IsMulRightInvariant] [DecidableEq Γ]
    (ho : IsOpen (V : Set G)) (hc : IsCompact (V : Set G))
    (ρ : V →* Γ) (hρ : IsLocallyConstant ρ) (A : Finset Γ)
    (hA : ∀ b, ρ b ∈ A) (s : Set G) (hs : IsOpen s)
    (hlift : ∀ a ∈ A, ∃ y : V, ρ y = a ∧ ∀ g, g * y.val ∈ s ↔ g ∈ s)
    (z : Γ) :
    dg.real {g | ∃ hg : g ∈ V, g ∈ s ∧ ρ ⟨g, hg⟩ = z} =
      if z ∈ A then dg.real (s ∩ (V : Set G)) / A.card else 0 := by
  let t (a : Γ) := {g | ∃ hg : g ∈ V, g ∈ s ∧ ρ ⟨g, hg⟩ = a}
  have hm (a) : MeasurableSet (t a) := by
    have he : t a = s ∩ Subtype.val '' {g : V | ρ g = a} := by
      ext g
      constructor
      · rintro ⟨hg, h, ha⟩
        exact ⟨h, ⟨g, hg⟩, ha, rfl⟩
      · rintro ⟨h, b, hb, rfl⟩
        exact ⟨b.property, h, hb⟩
    rw [he]
    exact (hs.inter (ho.isOpenMap_subtype_val _ (hρ.isOpen_fiber a))).measurableSet
  have hf (a) : dg (t a) ≠ ⊤ :=
    ((measure_mono (show t a ⊆ (V : Set G) from fun _ ⟨hg, _⟩ => hg)).trans_lt
      hc.measure_lt_top).ne
  have hd : Set.PairwiseDisjoint (↑A) t := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    rintro g ⟨_, _, ha⟩ ⟨_, _, hb⟩
    exact hab (ha.symm.trans hb)
  have hu : (⋃ a ∈ A, t a) = s ∩ (V : Set G) := by
    ext g
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
    constructor
    · exact fun ⟨_, _, hg, h, _⟩ => ⟨h, hg⟩
    · exact fun ⟨h,hg⟩ => ⟨_, hA ⟨g,hg⟩, hg, h, rfl⟩
  have eq (a) (ha : a ∈ A) : dg.real (t a) = dg.real (t 1) := by
    obtain ⟨y, hy, hy'⟩ := hlift a ha
    have he : (fun g => g * y.val) ⁻¹' t a = t 1 := by
      ext g
      constructor
      · rintro ⟨hg, h, hρg⟩
        have hg' : g ∈ V := (V.mul_mem_cancel_right y.property).mp hg
        refine ⟨hg', (hy' g).mp h, ?_⟩
        change ρ ((⟨g,hg'⟩ : V) * y) = a at hρg
        rwa [map_mul, hy, mul_eq_right] at hρg
      · rintro ⟨hg, h, hρg⟩
        refine ⟨V.mul_mem hg y.property, (hy' g).mpr h, ?_⟩
        change ρ ((⟨g,hg⟩ : V) * y) = a
        rw [map_mul, hρg, one_mul, hy]
    rw [← he, Measure.real, Measure.real, measure_preimage_mul_right]
  change dg.real (t z) = _
  split_ifs with hz
  · have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨z, hz⟩).ne'
    rw [eq z hz, eq_div_iff hp, ← hu, measureReal_biUnion_finset hd
      (fun a _ => hm a) (fun a _ => hf a), Finset.sum_congr rfl eq,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have he : t z = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro g ⟨hg, _, e⟩
      exact hz (e ▸ hA ⟨g,hg⟩)
    simp [he]

/-- Every action value on `V` is realized by an element also in `B`. -/
def Lifts (ρ : V →* Γ) (B : Subgroup G) : Prop :=
  ∀ x : V, ∃ y : V, y.val ∈ B ∧ ρ y = ρ x

/-- Passing to the kernel of the action does not change a normalized
probability if each value has a lift preserving the event on the right. -/
theorem kernel_probability [dg.IsMulRightInvariant] (ho : IsOpen (V : Set G))
    (hc : IsCompact (V : Set G)) (ρ : V →* Γ) (hρ : IsLocallyConstant ρ)
    {B : Subgroup G} (hl : Lifts ρ B) (s : Set G) (hs : IsOpen s)
    (hinv : ∀ g y, y ∈ B → (g * y ∈ s ↔ g ∈ s)) :
    dg.real (s ∩ (ρ.ker.map V.subtype : Set G)) / dg.real (ρ.ker.map V.subtype) =
      dg.real (s ∩ (V : Set G)) / dg.real V := by
  classical
  let : CompactSpace V := isCompact_iff_compactSpace.mp hc
  let A := hρ.range_finite.toFinset
  have hA (x : V) : ρ x ∈ A := hρ.range_finite.mem_toFinset.mpr ⟨x,rfl⟩
  have h1 : (1 : Γ) ∈ A := by simpa using hA 1
  have hm (t : Set G) (ht : IsOpen t) (hi : ∀ g y, y ∈ B → (g * y ∈ t ↔ g ∈ t)) :
      dg.real (t ∩ (ρ.ker.map V.subtype : Set G)) = dg.real (t ∩ (V : Set G)) / A.card := by
    have he : t ∩ (ρ.ker.map V.subtype : Set G) =
        {g | ∃ hg : g ∈ V, g ∈ t ∧ ρ ⟨g, hg⟩ = 1} := by
      ext g
      constructor
      · rintro ⟨h, b, hb, rfl⟩
        exact ⟨b.property, h, hb⟩
      · rintro ⟨hg, h, hb⟩
        exact ⟨h, ⟨g,hg⟩, hb, rfl⟩
    rw [he, uniform dg ho hc ρ hρ A hA t ht _ 1, ite_eq_left h1]
    intro a ha
    obtain ⟨x, rfl⟩ := hρ.range_finite.mem_toFinset.mp ha
    obtain ⟨y, hy, heq⟩ := hl x
    exact ⟨y, heq, fun g => hi g y.val hy⟩
  have h0 := hm Set.univ isOpen_univ (by simp)
  simp only [Set.univ_inter] at h0
  have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨1,h1⟩).ne'
  rw [hm s hs hinv, h0, div_div_div_cancel_right₀ hp]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- Representatives of the values of a homomorphism give representatives of
left cosets of its kernel. -/
theorem transversal (ρ : K →* Γ) (hV : ∀ g : K, g.val ∈ V ↔ ρ g = 1)
    (A : Subgroup Γ) (hr : ρ.range = A) (x : A → K) (hx : ∀ a, ρ (x a) = a.val) :
    ∀ g ∈ K, ∃! a, (x a).val⁻¹ * g ∈ V := by
  intro g hg
  let b : K := ⟨g,hg⟩
  refine ⟨⟨ρ b, hr.le ⟨b,rfl⟩⟩, ?_, ?_⟩
  · apply (hV ((x ⟨ρ b, hr.le ⟨b,rfl⟩⟩)⁻¹ * b)).mpr
    rw [map_mul, map_inv, hx]
    exact inv_mul_cancel _
  · intro a ha
    have he := (hV ((x a)⁻¹ * b)).mp ha
    rw [map_mul, map_inv, hx, inv_mul_eq_one] at he
    exact Subtype.ext he

/-- Normalized probability of a joint event, from the conditional
probabilities on left cosets where the action is constant. -/
theorem joint [Fintype L] [DecidableEq Γ] (hVK : V ≤ K) (ho : IsOpen (V : Set G))
    (hopen : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (x : L → K)
    (hx : ∀ g ∈ K, ∃! j, (x j).val⁻¹ * g ∈ V)
    (ρ : K →* Γ) (hρ : IsLocallyConstant ρ) (hV : ∀ b : K, b.val ∈ V → ρ b = 1)
    (s : Set G) (hs : IsOpen s) (z : Γ) :
    dg.real {g | ∃ hg : g ∈ K, g ∈ s ∧ ρ ⟨g,hg⟩ = z} / dg.real K =
      (∑ j, if ρ (x j) = z then
        dg.real ((fun b => (x j).val * b) ⁻¹' s ∩ (V : Set G)) / dg.real V else 0) /
        Fintype.card L := by
  let t := {g | ∃ hg : g ∈ K, g ∈ s ∧ ρ ⟨g,hg⟩ = z}
  have ht : IsOpen t := by
    have he : t = s ∩ Subtype.val '' {g : K | ρ g = z} := by
      ext g
      constructor
      · rintro ⟨hg, h, ha⟩
        exact ⟨h, ⟨g, hg⟩, ha, rfl⟩
      · rintro ⟨h, b, hb, rfl⟩
        exact ⟨b.property, h, hb⟩
    rw [he]
    exact hs.inter (hopen.isOpenMap_subtype_val _ (hρ.isOpen_fiber z))
  have hmass : dg.real K = Fintype.card L * dg.real V := by
    rw [cosets dg ho hc x hx _ hopen (Set.Subset.refl _)]
    have he (j : L) : (fun b => (x j).val * b) ⁻¹' (K : Set G) ∩ (V : Set G) = (V : Set G) :=
      Set.inter_eq_self_of_subset_right fun _ hb => K.mul_mem (x j).property (hVK hb)
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [cosets dg ho hc x hx t ht (fun _ ⟨hg, _⟩ => hg), hmass, div_mul_eq_div_div_swap, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have htest (b : G) (hb : b ∈ V) :
      (x j).val * b ∈ t ↔ (x j).val * b ∈ s ∧ ρ (x j) = z := by
    have he : ρ (x j * (⟨b,hVK hb⟩ : K)) = ρ (x j) := by
      rw [map_mul, hV ⟨b,hVK hb⟩ hb, mul_one]
    constructor
    · rintro ⟨_, h, h'⟩
      exact ⟨h, he.symm.trans h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨K.mul_mem (x j).property (hVK hb), h, he.trans h'⟩
  split_ifs with hj
  · have he : (fun b => (x j).val * b) ⁻¹' t ∩ (V : Set G) =
        (fun b => (x j).val * b) ⁻¹' s ∩ (V : Set G) := by
      ext b
      by_cases hb : b ∈ V <;> simp [hb, htest, hj]
    rw [he]
  · have he : (fun b => (x j).val * b) ⁻¹' t ∩ (V : Set G) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun b h => hj ((htest b h.2).mp h.1).2
    simp [he]

end CosetAverage
namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  (J : Y.Parabolic T q)

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

/-- Refinement of the averaging subgroup by an action visible in the special compact. -/
theorem heightMass_kernel {Γ : Type*} [Group Γ] (K : Subgroup (rationalPoints Y.C.G))
    (ho : IsOpen (K : Set (rationalPoints Y.C.G)))
    (hc : IsCompact (K : Set (rationalPoints Y.C.G)))
    (ρ : K →* Γ) (hρ : IsLocallyConstant ρ)
    (hl : CosetAverage.Lifts ρ Y.base.model.integralPoints)
    (n : rationalPoints Y.C.G) (H : t.flat e T) :
    J.Q.heightMass (ρ.ker.map K.subtype) n (J.L.eval t e H) =
      J.Q.heightMass K n (J.L.eval t e H) := by
  let dg := RationalLie.groupHaar Y.base.model
  let : dg.IsMulRightInvariant := RationalLie.haar_right Y.C.redG dg
  let s := {x | J.Q.height (n * x) = J.L.eval t e H}
  have hs : IsOpen s := (J.Q.locallyConstant_height.comp_continuous
    (continuous_const.mul continuous_id)).isOpen_fiber _
  have hi (g y) (hy : y ∈ Y.base.model.integralPoints) : g * y ∈ s ↔ g ∈ s := by
    simp only [s, Set.mem_ofPred_eq, ← mul_assoc, J.Q.height_mul_of_mem_integralPoints _ hy]
  have he := CosetAverage.kernel_probability dg ho hc ρ hρ hl s hs hi
  rw [Set.inter_comm s, Set.inter_comm s] at he
  exact he

/-- A joint law from conditional height probabilities on left cosets.
The representatives can refine the fibres of `ρ`. -/
theorem jointHeightMass_cosets {Γ L : Type*} [Group Γ] [DecidableEq Γ] [Fintype L]
    (U : Y.At Z) (K : Subgroup (rationalPoints Y.C.G)) (hle : K ≤ U.compact.K)
    (ho : IsOpen (K : Set (rationalPoints Y.C.G))) (x : L → U.compact.K)
    (hx : ∀ g ∈ U.compact.K, ∃! j, (x j).val⁻¹ * g ∈ K)
    (ρ : U.compact.K →* Γ) (hρ : IsLocallyConstant ρ)
    (hK : ∀ b : U.compact.K, b.val ∈ K → ρ b = 1)
    (n : rationalPoints Y.C.G) (H : t.flat e T) (σ : Γ) :
    J.Q.jointHeightMass U.compact.K n ρ (J.L.eval t e H) σ =
      (∑ j, if ρ (x j) = σ then J.Q.heightMass K (n * (x j).val) (J.L.eval t e H)
        else 0) / Fintype.card L := by
  let s := {x | J.Q.height (n * x) = J.L.eval t e H}
  have hs : IsOpen s := (J.Q.locallyConstant_height.comp_continuous
    (continuous_const.mul continuous_id)).isOpen_fiber _
  refine (CosetAverage.joint (RationalLie.groupHaar Y.base.model) hle ho U.compact.isOpen
    U.compact.isCompact x hx ρ hρ hK s hs σ).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Set.inter_comm]
  simp only [LocalParabolic.heightMass, mul_assoc]
  rfl

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
