import Langlands.Endoscopy.ECR.DiscreteDetection

/-! # Proof of detection on discrete parameters from Jacquet comparisons -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o a b c
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

namespace SignOccurrence
variable {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S}

/-- Without a non-good part, the exchanged summands are the good blocks, each
recorded once with its base and length. -/
theorem jordanMultiset_of_bad_eq_zero (hb : X.param.bad = 0) :
    X.jordanMultiset = Finset.univ.val.map fun j => (X.base j, X.length j) := by
  have hblocks : X.param.blocks = Finset.univ.val.map X.param.block := by
    simp [Parameter.blocks, Catalog.expand, hb]
  rw [jordanMultiset, hblocks, Multiset.bind_map]
  refine (Multiset.bind_congr (g := fun j => {(X.base j, X.length j)}) ?_).trans
    (Multiset.bind_singleton _ _)
  intro j _
  rw [X.blocks.realizes]
  exact (congrArg (Multiset.map fun ρ => (ρ, C.arthurDim (X.param.block j)))
    (X.blocks.good j).baseSupport_eq).trans (Multiset.map_singleton _ _)

theorem mem_jordanMultiset_of_bad_eq_zero (hb : X.param.bad = 0)
    {ρ : IrreducibleBasis.{l,0} (weilSubgroup F E)} {n : ℕ} :
    (ρ, n) ∈ X.jordanMultiset ↔ ∃ j, X.base j = ρ ∧ X.length j = n := by
  simp [jordanMultiset_of_bad_eq_zero hb, Multiset.mem_map]

/-- A discrete parameter contains no pair `ρ ⊕ cρ^∨` of length-one summands. -/
theorem Discrete.no_length_one_pair (hd : X.Discrete) (ρ : IrreducibleBasis.{l,0} (weilSubgroup F E)) :
    ¬({(ρ, 1), (s.conjugateDual ρ, 1)} : Multiset _) ≤ X.jordanMultiset := by
  intro hle
  rw [jordanMultiset_of_bad_eq_zero hd.1, Multiset.insert_eq_cons] at hle
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hle (Multiset.mem_cons_self _ _))
  -- Cancel the first occurrence, even when the two bases coincide.
  have hu : (Finset.univ : Finset X.param.I).val = j ::ₘ (Finset.univ.val.erase j) :=
    (Multiset.cons_erase (Finset.mem_univ j)).symm
  rw [hu, Multiset.map_cons, hj, Multiset.cons_le_cons_iff, Multiset.singleton_le] at hle
  obtain ⟨k, hk, hk'⟩ := Multiset.mem_map.mp hle
  have hkj : k ≠ j := (Finset.univ.nodup.mem_erase_iff.mp hk).1
  have hbase : X.base k = X.base j := by
    rw [(Prod.mk.inj hk').1, ← (Prod.mk.inj hj).1]
    exact X.blocks.fixed j
  exact hkj (hd.2 k j hbase ((Prod.mk.inj hk').2.trans (Prod.mk.inj hj).2.symm))

end SignOccurrence

namespace CuspidalJacquet
variable (J : CuspidalJacquet.{u,v,w,l,g,r,a,b,c} S E)
    (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- A positive Jacquet multiplicity gives a nonzero selected coefficient. -/
theorem derivative_ne_zero {ρ : J.Cusp} {x : ℝ} {σ : J.Rep}
    (h : 0 < J.jacquet (J.source X) (J.twist ρ x, σ)) : J.derivative X ρ x ≠ 0 := by
  intro h0
  have hσ := congrArg (fun f => f σ) h0
  simp only [derivative, Finsupp.mapRange_apply, Finsupp.curry_apply,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_eq_zero] at hσ
  exact h.ne' hσ

variable {J X}

/-- A packet derivative computing a nonzero coefficient is nonzero. -/
theorem ne_zero_of_computes {keep : Finset X.param.I} {d : X.param.I → ℕ}
    {A : X.PacketDerivative keep d} {ρ : J.Cusp} {x : ℝ} (hA : J.Computes X A ρ x)
    (hn : J.derivative X ρ x ≠ 0) : A.D (X.old.label X.index) ≠ 0 := by
  intro h0
  apply hn
  rw [← hA, h0, Finsupp.embDomain_zero]

/-- At exponent zero, tempered induction would force a pair of length-one blocks. -/
theorem Comparisons.derivative_zero_of_discrete {T : X.DerivativeTests}
    (H : J.Comparisons X T) (hd : X.Discrete) (ρ : J.Cusp) : J.derivative X ρ 0 = 0 := by
  by_contra hne
  obtain ⟨σ, hjac, hind⟩ := H.lift ρ hne
  have hC : J.Casselman σ := by
    intro τ δ hτδ
    obtain ⟨υ, hυ, hc⟩ := H.coarsen ρ σ hjac τ δ hτδ
    have ht := H.tempered _ _ hυ
    rwa [hc, J.central_twist, mul_zero, zero_add] at ht
  exact hd.no_length_one_pair (J.base ρ) (H.induction ρ σ hC hind)

end CuspidalJacquet

/-- Positive rank at an allowed discrete occurrence forces a nonzero lowering
or removal test, given a first constituent and the Jacquet comparisons. -/
theorem discreteDetection
    (J : CuspidalJacquet.{u,v,w,l,g,r,a,b,c} S E)
    (allows : SignOccurrence.{u,v,w,i,l,g,r,o} R S → Prop)
    (rank : ∀ G, S.Irr G → ℕ)
    (tests : ∀ X, allows X → X.Discrete → X.DerivativeTests) :
    DiscreteDetectionStatement J allows rank tests := by
  intro hfirst hcomp X hx hd hpos
  have H := hcomp X hx hd
  obtain ⟨ρ, x, σ, hσ⟩ := hfirst X hx hd hpos
  have hne : J.derivative X ρ x ≠ 0 := J.derivative_ne_zero X hσ
  have hx0 : 0 ≤ x := by
    have ht := H.tempered _ _ hσ
    rw [J.central_twist] at ht
    have hdeg : (0 : ℝ) < ((J.degree ρ).val : ℝ) := by exact_mod_cast (J.degree ρ).pos
    exact (mul_nonneg_iff_of_pos_left hdeg).mp ht
  have hxpos : 0 < x := hx0.lt_of_ne fun heq => by
    subst x
    exact hne (H.derivative_zero_of_discrete hd ρ)
  -- A weight in the interior of a string need not give its original length.
  obtain ⟨n, hn, t, ht⟩ := H.support ρ x hxpos hne
  obtain ⟨j, hbj, -⟩ := (SignOccurrence.mem_jordanMultiset_of_bad_eq_zero hd.1).mp hn
  have hcsd : s.conjugateDual (J.base ρ) = J.base ρ := by
    rw [← hbj]
    exact X.blocks.fixed j
  have htn : 2 * t.val + 1 < n := by
    have hr : ((2 * t.val + 1 : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have hmx : 2 * x + 1 = ((n - 2 * t.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  -- Vanishing for a missing block now forces the exact length 2x + 1.
  have hmem : (J.base ρ, n - 2 * t.val) ∈ X.jordanMultiset := by
    by_contra hno
    exact hne (H.missing ρ x _ hxpos hmx hcsd hno)
  obtain ⟨k, hbk, hlk⟩ := (SignOccurrence.mem_jordanMultiset_of_bad_eq_zero hd.1).mp hmem
  have hk2 : 2 ≤ X.length k := by omega
  have hkx : 2 * x + 1 = (X.length k : ℝ) := by rw [hlk, hmx]
  rcases hk2.lt_or_eq with hgt | heq
  · exact .inl ⟨k, hgt, CuspidalJacquet.ne_zero_of_computes (H.lower ρ x k hgt hbk hkx) hne⟩
  · exact .inr ⟨k, heq.symm,
      CuspidalJacquet.ne_zero_of_computes (H.remove ρ x k heq.symm hbk hkx) hne⟩

end Langlands.Endoscopy.ECR
