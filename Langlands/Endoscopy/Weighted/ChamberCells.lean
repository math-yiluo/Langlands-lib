import Langlands.Endoscopy.Weighted.LatticeTruncation

/-! # Finite cells for the chamber heights and truncated masses -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory
open scoped Classical ENNReal
universe u v w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Truncation
variable {V : Type*} [NormedAddCommGroup V] (Γ : AddSubgroup V)

/-- The lattice elements whose translate of the parameter belongs to the body. -/
abbrev Hit (K : Set V) (ξ : V) := {γ : Γ // γ +ᵥ ξ ∈ K}

theorem finite_hit [DiscreteTopology Γ] {K : Set V} (hK : IsCompact K) (ξ : V) :
    Finite (Hit Γ K ξ) := by
  have he : Topology.IsClosedEmbedding (fun γ : Γ => γ +ᵥ ξ) :=
    (Homeomorph.addRight ξ).isClosedEmbedding.comp
      Γ.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal
  exact (he.isCompact_preimage hK).finite_of_discrete

theorem weight_eq_card [DiscreteTopology Γ] {K : Set V} (hK : IsCompact K) (ξ : V) :
    weight Γ K ξ = (Nat.card (Hit Γ K ξ) : ℝ) := by
  let s : Set Γ := {γ | γ +ᵥ ξ ∈ K}
  have : Finite s := finite_hit Γ hK ξ
  let := Fintype.ofFinite s
  have e : hits Γ K ξ = ∑' _ : s, (1 : ℝ≥0∞) := by
    refine Eq.trans ?_ (tsum_subtype s (1 : Γ → ℝ≥0∞)).symm
    apply tsum_congr
    intro γ
    simp only [Set.indicator, Pi.one_apply, s, Set.mem_ofPred_eq]
  change (hits Γ K ξ).toReal = (Nat.card s : ℝ)
  rw [e, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ENNReal.toReal_natCast, Nat.card_eq_fintype_card]

end Truncation

namespace HeightBlock
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E}

/-- A finite partition of a set containing the support in each class.
Only differences of chamber heights must be constant on each cell. -/
structure ChamberCells (B : HeightBlock.{u,v,w} a) (R : Finset E) where
  I : B.C → Type w
  [finite : ∀ c, Fintype (I c)]
  region : ∀ c, I c → Set (B.X c)
  sample : ∀ c, I c → B.X c
  mem : ∀ c i, sample c i ∈ region c i
  measurable : ∀ c i, MeasurableSet (region c i)
  disjoint : ∀ c, Pairwise fun i j => Disjoint (region c i) (region c j)
  volume : ∀ c i, B.ν c (region c i) ≠ ∞
  cover : ∀ c t, B.f c t ≠ 0 → ∃ i, t ∈ region c i
  density : ∀ c i t, t ∈ region c i → B.f c t = B.f c (sample c i)
  differences : ∀ c i t, t ∈ region c i → ∀ P Q : parabolics R a,
    B.H c t P.val - B.H c t Q.val = B.H c (sample c i) P.val - B.H c (sample c i) Q.val

namespace ChamberCells
attribute [instance] finite
variable {B : HeightBlock.{u,v,w} a} (A : B.ChamberCells R)

def point (a : Submodule ℝ E) (R : Finset E) (z : ℂ) :
    (HeightBlock.point.{u,v,w} a z).ChamberCells R where
  I _ := PUnit
  region _ _ := Set.univ
  sample _ _ := PUnit.unit
  mem _ _ := Set.mem_univ _
  measurable _ _ := MeasurableSet.univ
  disjoint _ := by
    intro i j h
    exact (h (Subsingleton.elim i j)).elim
  volume _ _ := by simp [HeightBlock.point]
  cover _ _ _ := ⟨PUnit.unit, Set.mem_univ _⟩
  density _ _ _ _ := rfl
  differences _ _ _ _ _ _ := rfl

def product {C : HeightBlock.{u,x,y} a} (D : C.ChamberCells R)
    (hs : ∀ c, SFinite (C.ν c)) : (B.product C).ChamberCells R where
  I c := A.I c.1 × D.I c.2
  region c i := A.region c.1 i.1 ×ˢ D.region c.2 i.2
  sample c i := (A.sample c.1 i.1, D.sample c.2 i.2)
  mem c i := ⟨A.mem c.1 i.1, D.mem c.2 i.2⟩
  measurable c i := (A.measurable c.1 i.1).prod (D.measurable c.2 i.2)
  disjoint c := by
    intro i j hij
    rw [Set.disjoint_prod]
    by_cases h : i.1 = j.1
    · exact Or.inr (D.disjoint c.2 (fun he => hij (Prod.ext h he)))
    · exact Or.inl (A.disjoint c.1 h)
  volume c i := by
    have := hs c.2
    simp only [HeightBlock.product, Measure.prod_prod]
    exact ENNReal.mul_ne_top (A.volume c.1 i.1) (D.volume c.2 i.2)
  cover c t h := by
    obtain ⟨i, hi⟩ := A.cover c.1 t.1 (left_ne_zero_of_mul h)
    obtain ⟨j, hj⟩ := D.cover c.2 t.2 (right_ne_zero_of_mul h)
    exact ⟨(i, j), hi, hj⟩
  density c i t ht := congrArg₂ (· * ·) (A.density _ _ _ ht.1) (D.density _ _ _ ht.2)
  differences c i t ht P Q := by
    simp only [HeightBlock.product, Pi.add_apply, add_sub_add_comm]
    exact congrArg₂ (· + ·) (A.differences _ _ _ ht.1 P Q) (D.differences _ _ _ ht.2 P Q)

def restrict {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {b : Submodule ℝ E'} {S : Finset E'}
    (C : ChamberRestriction S b R a) (d : ℝ) : (C.block d B).ChamberCells S where
  I := A.I
  region := A.region
  sample := A.sample
  mem := A.mem
  measurable := A.measurable
  disjoint := A.disjoint
  volume := A.volume
  cover := A.cover
  density := A.density
  differences c i t ht P Q := by
    simp only [ChamberRestriction.block, ChamberRestriction.heights, ← smul_sub, ← map_sub]
    exact congrArg (fun z => d • C.project z)
      (A.differences c i t ht ⟨_, C.mem _ P.property⟩ ⟨_, C.mem _ Q.property⟩)

/-- The integrated density on a cell, before truncation. -/
def mass (c : B.C) (i : A.I c) : ℂ :=
  ((B.ν c).real (A.region c i) : ℂ) * B.f c (A.sample c i)

variable {L : Submodule ℝ E} {Γ : AddSubgroup ↥(a ⊓ Lᗮ)} {P : parabolics R a}

theorem weight_eq (h : B.IntegralBase P L Γ) (Q : Finset E) (c : B.C) (i : A.I c)
    (t : B.X c) (ht : t ∈ A.region c i) (ξ : ↥(a ⊓ Lᗮ)) :
    Truncation.weight Γ (B.faceBody R L Q c t) ξ =
      Truncation.weight Γ (B.faceBody R L Q c (A.sample c i)) ξ := by
  have hb : (B.based P).H c t = (B.based P).H c (A.sample c i) := by
    funext S
    by_cases hs : S ∈ parabolics R a
    · simp only [based, hs, ite_true]
      exact A.differences c i t ht ⟨S, hs⟩ P
    · simp [based, hs]
  have he : (B.based P).faceBody R L Q c t = (B.based P).faceBody R L Q c (A.sample c i) := by
    unfold faceBody
    rw [hb]
  have hw := congrArg (fun K => Truncation.weight Γ K ξ) he
  simpa only [based_faceBody, Truncation.weight, Truncation.hits_translate Γ _ (h c t),
    Truncation.hits_translate Γ _ (h c (A.sample c i))] using hw

theorem truncatedFace [DiscreteTopology Γ] (h : B.IntegralBase P L Γ)
    (Q : Finset E) (c : B.C) (ξ : ↥(a ⊓ Lᗮ)) :
    B.truncatedFace R L Q Γ c ξ = ∑ i : A.I c,
      (Nat.card (Truncation.Hit Γ (B.faceBody R L Q c (A.sample c i)) ξ) : ℂ) * A.mass c i := by
  let g (t : B.X c) := (Truncation.weight Γ (B.faceBody R L Q c t) ξ : ℂ) * B.f c t
  have hg (i : A.I c) : Set.EqOn g (fun _ => g (A.sample c i)) (A.region c i) :=
    fun t ht => congrArg₂ (· * ·) (congrArg Complex.ofReal (A.weight_eq h Q c i t ht ξ))
      (A.density c i t ht)
  have hi (i : A.I c) : IntegrableOn g (A.region c i) (B.ν c) :=
    (integrableOn_const (A.volume c i)).congr_fun (hg i).symm (A.measurable c i)
  have hz (t : B.X c) (ht : t ∉ ⋃ i, A.region c i) : g t = 0 := by
    have hf : B.f c t = 0 := Classical.byContradiction fun hn =>
      ht (Set.mem_iUnion.mpr (A.cover c t hn))
    exact mul_eq_zero_of_right _ hf
  change (∫ t, g t ∂B.ν c) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype (A.measurable c) (A.disjoint c) hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : IsCompact (B.faceBody R L Q c (A.sample c i)) :=
    (Set.finite_range _).isCompact_convexHull ℝ
  rw [setIntegral_congr_fun (A.measurable c i) (hg i), setIntegral_const]
  simp only [g, mass, Complex.real_smul, Truncation.weight_eq_card Γ hk, Complex.ofReal_natCast]
  ring

end ChamberCells
end HeightBlock
end Langlands.Endoscopy.Weighted
