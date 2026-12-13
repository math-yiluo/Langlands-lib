import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Resultant
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Packing
import Langlands.Representation.Character.SeparationProof

/-!
# Restriction to the singular locus and a strict trace estimate
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarmonicAnalysis Hecke.TestFunction

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
local notation "G" => GeneralLinear n E

lemma compact_bounded {C : Set G} (hC : IsCompact C) : ∃ R : ℕ, ∀ g ∈ C, Bounded hp R g := by
  have h : IsLocallyConstant (coord hp (n := n)) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨(x * ·) '' (compactK E n : Set G),isOpenMap_mul_left x _ (compactK E n).isOpen,
      ⟨1,one_mem _,mul_one _⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact coord_right hp _ hk
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hfin := (h.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite
  obtain ⟨r,hr⟩ := (hfin.biUnion (fun a _ => Set.finite_range (fun i => |a i|))).bddAbove
  refine ⟨r.toNat,fun g hg i => le_trans ?_ (show r ≤ (r.toNat : ℤ) by omega)⟩
  exact hr (Set.mem_biUnion (show coord hp g ∈ _ from ⟨⟨g,hg⟩,rfl⟩) ⟨i,rfl⟩)

variable {k : Type} [Field k] [Algebra k E] [TopologicalSpace k] [IsModuleTopology k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

include hc in
lemma detect_control (R : ℕ) : ∃ s : ℤ, ∀ r : ℕ+, ∀ g : G, Bounded hp R g →
    (∃ u ∈ (principal hp n r).1, detect c (u*g).val = 0) →
      valuation E (detect c g.val) ≤ valuation E (π : E)^(s+r) := by
  obtain ⟨s,h⟩ := polynomial_estimate hp (symbolic E n) (-(R:ℤ))
  refine ⟨s,?_⟩
  rintro r g hg ⟨u,hu,he⟩
  have huv := (mem_principal hp r).mp hu
  have h1 := (bounded_iff hp).mp hg |>.1
  have h2 := (At.integral huv hp.1 (by omega)).mul h1
  rw [zero_add,← Units.val_mul] at h2
  have h3 := Level.mul huv h1
  rw [sub_mul,one_mul,← Units.val_mul,add_comm] at h3
  have bound {r : ℤ} {A : Matrix (Fin n) (Fin n) E} (hA : Level (valuation E) π r A) :
      ∀ i, valuation E (entries c A i) ≤ valuation E (π : E)^r := by
    rintro ⟨_|_,i,j⟩
    · exact hA i j
    rw [entries,val_c c hc]; exact hA _ _
  have hx : ∀ i, valuation E (entries c (u*g).val i - entries c g.val i) ≤
      valuation E (π : E)^(-(R:ℤ)+r) := by
    rintro ⟨_|_,i,j⟩
    · exact h3 i j
    rw [entries,entries,← map_sub,val_c c hc]; exact h3 _ _
  have ht := (h r _ _ (bound h2) (bound h1) hx).2
  change valuation E (detect c (u*g).val - detect c g.val) ≤ _ at ht
  rwa [he,zero_sub,(valuation E).map_neg] at ht

variable [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]

include hc in
theorem tube (f : SchwartzBruhat G) :
    ∃ (R : ℕ) (s : ℤ) (r₀ : ℕ+) (F : ℝ), 0 ≤ F ∧ ∀ r : ℕ+, r₀ ≤ r →
      ∃ φ : SchwartzBruhat G, (∀ u ∈ (principal hp n r).1, ∀ g, φ (u*g) = φ g) ∧
        (∀ g, detect c g.val = 0 → φ g = f g) ∧ (∀ g, ‖φ g‖ ≤ F) ∧
        (∀ g, φ g ≠ 0 → g ∈ Function.support f ∧ Bounded hp R g ∧
          valuation E (detect c g.val) ≤ valuation E (π : E)^(s+r)) := by
  classical
  obtain ⟨R,hR⟩ := compact_bounded hp (isCompact_support f)
  obtain ⟨s,hs⟩ := detect_control (n := n) hp c hc R
  obtain ⟨K,_,_,hK⟩ := commonCompactOpenBiInvariance G {f} ⊤
  obtain ⟨r₀,_,hr⟩ := (principal_basis hp n).mem_iff.mp K.mem_nhds_one
  obtain ⟨F,hF⟩ := ((isCompact_support f).image f.continuous.norm).bddAbove
  refine ⟨R,s,r₀,max 0 F,le_max_left _ _,fun r hrr => ?_⟩
  let U := (principal hp n r).1
  let P (g : G) := ∃ u ∈ U, detect c (u*g).val = 0
  let φ (g : G) := if P g then f g else 0
  have hinv (u : G) (hu : u ∈ U) (g : G) : φ (u*g) = φ g := by
    have he : P (u*g) ↔ P g := by
      constructor
      · rintro ⟨w,hw,h⟩
        exact ⟨w*u,U.mul_mem hw hu,by rwa [mul_assoc]⟩
      rintro ⟨w,hw,h⟩
      exact ⟨w*u⁻¹,U.mul_mem hw (U.inv_mem hu),by rwa [← mul_assoc,inv_mul_cancel_right]⟩
    have he' : f (u*g) = f g := (hK f (Finset.mem_singleton_self f)).1
      ⟨u,hr (principal_mono hp hrr hu)⟩ g
    simp only [φ,he,he']
  have hsub : Function.support φ ⊆ Function.support f := by
    intro g hg hf
    exact hg (by simp [φ,hf])
  have hl : IsLocallyConstant φ := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨(· * g) '' (U : Set G),isOpenMap_mul_right g _ U.isOpen,⟨1,U.one_mem,one_mul _⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hinv u hu g
  have hcomp : HasCompactSupport φ := (isCompact_support f).of_isClosed_subset (isClosed_tsupport φ) (closure_minimal hsub (isCompact_support f).isClosed)
  refine ⟨⟨φ,hl,hcomp⟩,hinv,?_,?_,?_⟩
  · intro g hg
    exact ite_eq_left (show P g from ⟨1,U.one_mem,by rwa [one_mul]⟩)
  · intro g
    change ‖φ g‖ ≤ _
    by_cases h : φ g = 0
    · rw [h,norm_zero]; exact le_max_left _ _
    rw [show φ g = f g by unfold φ at *; split_ifs at * <;> first | rfl | contradiction]
    exact (hF ⟨g,hsub h,rfl⟩).trans (le_max_right _ _)
  · intro g hg
    have h := hsub (show φ g ≠ 0 from hg)
    refine ⟨h,hR g h,hs r g (hR g h) ?_⟩
    by_contra hn
    exact hg (show φ g = 0 from ite_eq_right (show ¬ P g from hn))

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel MeasureTheory MeasureTheory.Measure HarmonicAnalysis

section
variable {X G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

lemma compact_integrand (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (Q : finiteRankEnd V) (A : Module.End ℂ V) (f : SchwartzBruhat G) :
    IsCompact (Function.support (fun g => f g * blockTrace Q (ρ g ∘ₗ A))) := by
  have hl : IsLocallyConstant (fun g => blockTrace Q (ρ g ∘ₗ A)) := by
    let b := Module.finBasis ℂ Q.val.range
    let c (i : Fin (Module.finrank ℂ Q.val.range)) : Module.Dual ℂ V :=
      (b.coord i).comp Q.val.rangeRestrict
    have he (T : Module.End ℂ V) : blockTrace Q (T ∘ₗ A) = ∑ i, c i (T (A (b i))) := by
      rw [blockTrace_eq, LinearMap.trace_eq_matrix_trace ℂ b]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
      rfl
    simp_rw [he]
    generalize (Finset.univ : Finset (Fin (Module.finrank ℂ Q.val.range))) = I
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact IsLocallyConstant.const _
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((Hecke.orbitMap_locallyConstant ρ (hρ.1 (A (b i)))).comp (c i)).comp₂ ih (· + ·)
  exact Hecke.TestFunction.isCompact_support ⟨_,f.locallyConstant.comp₂ hl (· * ·),
    f.hasCompactSupport.mul_right⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma sum_estimate (I : Finset X) (F : X → G → ℂ) (V₀ : X → ℝ) (P T M : ℝ)
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hF : ∀ i, IsCompact (Function.support (F i)))
    (hB : ∀ i ∈ I, ∀ g ∈ Function.support (F i), ‖F i g‖ ≤ T)
    (hV : ∀ i ∈ I, μ.real (Function.support (F i)) ≤ V₀ i)
    (hM : P * ∑ i ∈ I, V₀ i ≤ M) :
    P * ‖∑ i ∈ I, ∫ g, F i g ∂μ‖ ≤ T * M := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hP) (show P * (T * ∑ i ∈ I, V₀ i) ≤ T * M by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hM hT)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← setIntegral_support]
  exact (norm_setIntegral_le_of_norm_le_const (hF i).measure_lt_top (hB i hi)).trans
    (mul_le_mul_of_nonneg_left (hV i hi) hT)
end

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "G" => GeneralLinear n E

lemma sum_by_type (W : Vertex hp n → ℝ) (P U : ℝ) (r : ℕ)
    (h : ∀ a, P * ∑ x ∈ ofType hp a, W x ≤ U) :
    P * ∑ x ∈ ball hp n (n*r), W x ≤ ((2*n*(r:ℝ)+1)^n) * U := by
  classical
  have hd : (box n (n*r) : Set (Fin n → ℤ)).PairwiseDisjoint (ofType hp) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact hab (((mem_type hp).mp h1).symm.trans ((mem_type hp).mp h2))
  rw [ball,Finset.sum_biUnion hd, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun a _ => h a)).trans
  rw [Finset.sum_const,nsmul_eq_mul,card_box]
  push_cast
  exact le_of_eq (by ring)

variable [T2Space (Matrix (Fin n) (Fin n) E)] [LocallyCompactSpace (Matrix (Fin n) (Fin n) E)]
  [SecondCountableTopology (Matrix (Fin n) (Fin n) E)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) E)] [BorelSpace (Matrix (Fin n) (Fin n) E)]
  (ν : Measure (Matrix (Fin n) (Fin n) E)) [ν.IsAddHaarMeasure]
  {k : Type} [Field k] [Algebra k E] [TopologicalSpace k] [IsModuleTopology k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

lemma saved_mass {S : Vertex hp n → Set G} (hS : ∀ x, IsCompact (S x)) {R m D h r : ℕ}
    (hB : ∀ x ∈ ball hp n (n*r), ∀ g ∈ S x, Bounded hp R g ∧
      Bounded hp m ((rep x)⁻¹*g*theta c hc n (rep x)))
    (z : Digits h → E) (hz : ∀ i, valuation E (z i) ≤ 1)
    (ho : ∀ (u : G), u ∈ integral E n → ∀ (x : Vertex hp n) (M : Mat)
      (J : Finset (Digits h)), (∀ i ∈ J, ∃ g ∈ S x,
        M = g.val + z i • (perturb c hc u (torus π (direction n))).val) → J.card ≤ D) :
    (2:ℝ)^h * scale ν (leftAut (shift π n 1)) ^ depth n R m *
      (∑ x ∈ ball hp n (n*r), ν.real (Units.val '' S x)) ≤
        ((2*n*(r:ℝ)+1)^n) * (D * ν.real (Units.val '' (integral E n : Set G))) := by
  classical
  let T (x : Vertex hp n) := if x ∈ ball hp n (n*r) then S x else ∅
  have he (x) (hx : x ∈ ball hp n (n*r)) : T x = S x := ite_eq_left hx
  have ht (x) : IsCompact (T x) := by unfold T; split; exact hS x; exact isCompact_empty
  have hm (x) (g) (hg : g ∈ T x) : x ∈ ball hp n (n*r) ∧ g ∈ S x := by
    simpa [T] using hg
  rw [Finset.sum_congr (s₂ := ball hp n (n*r)) (g := fun x => ν.real (Units.val '' T x))
    rfl (fun x hx => by rw [he x hx])]
  apply sum_by_type
  intro a
  have hw := mass_by_type hp ν c hc Finset.univ z hz a (direction n) (fun i => Int.natCast_nonneg _)
    T ht (R := R) (m := m) (D := D)
    (fun x g hg => hB x (hm x g hg).1 g (hm x g hg).2)
    (fun u hu x M J hJ => ho u hu x M J fun i hi => by
      obtain ⟨g,hg,e⟩ := hJ i hi
      exact ⟨g,(hm x g hg).2,e⟩)
  simpa only [Finset.card_univ,Digits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] using hw

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice

private lemma exp_dominates (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q) :
    ∃ L : ℕ, ∀ N : ℕ, 1 ≤ N → a*b^N < (2:ℝ)^(L*N) * (p*q^N) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (max b (a*b/p) / q) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hq,max_lt_iff,div_lt_iff₀ hp] at hL
  refine ⟨L,fun N hN => ?_⟩
  rw [pow_mul,mul_left_comm,← mul_pow]
  induction N, hN using Nat.le_induction with
  | base => simpa [mul_comm p] using hL.2
  | succ N _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hL.1.le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right ih (by positivity))

private lemma poly_bound (n N : ℕ) :
    (2*(n:ℝ)*(N:ℝ)^2+1)^n ≤ (2*(n:ℝ)+1)^n * ((4:ℝ)^n)^N := by
  have hn : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hs : (N:ℝ)^2 ≤ (4:ℝ)^N := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn _
  rw [← pow_mul,mul_comm n, pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) (one_le_pow₀ (by norm_num))

theorem choose_levels (C B S : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : 0 < S)
    (n R m r₀ : ℕ) (s b w : ℤ) :
    ∃ N h : ℕ, 1 ≤ N ∧ r₀ ≤ N^2 ∧ b < s + ((N^2 : ℕ):ℤ) - w * (2*(h:ℤ)) ∧
      C * B^(2*(m*N)+3) * (2*(n:ℝ)*((N^2:ℕ):ℝ)+1)^n <
      (2:ℝ)^h * S^(depth n R (m*N)) := by
  let a := C * B^3 * (2*(n:ℝ)+1)^n
  let y := B^(2*m) * (4:ℝ)^n
  let u := 1+R+2*n*R
  let v := m+2*n*m
  obtain ⟨L,hL⟩ := exp_dominates a y (S^u) (S^v) (by unfold a; positivity)
    (by unfold y; positivity) (by positivity) (by positivity)
  let N := 1 + r₀ + (b-s).toNat + (w*2*L).toNat
  have hN : 1 ≤ N := by unfold N; omega
  refine ⟨N,L*N,hN,?_,?_,?_⟩
  · have : r₀ ≤ N := by unfold N; omega
    exact this.trans (by nlinarith)
  · have h1 : b-s < (N:ℤ) - w*2*L := by unfold N; omega
    have h2 : (1:ℤ) ≤ N := by omega
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (N:ℤ) - w*2*L by unfold N; omega)]
  have he : depth n R (m*N) = u + v*N := by unfold depth u v; ring
  rw [he,pow_add S,pow_mul S v]
  refine lt_of_le_of_lt ?_ (hL N hN)
  push_cast
  refine (mul_le_mul_of_nonneg_left (poly_bound n N) (by positivity : 0 ≤ C * B^(2*(m*N)+3))).trans ?_
  unfold a y
  rw [mul_pow (B^(2*m)), ← pow_mul B,pow_add B,← mul_assoc 2 m N]
  exact le_of_eq (by ring)

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel MeasureTheory MeasureTheory.Measure HarmonicAnalysis BaseChange

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n E) V)
  (hρ : IsAdmissible ρ)
local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "G" => GeneralLinear n E

lemma starting_level (hi : ρ.IsIrreducible) :
    ∃ d : ℕ+, 3 ≤ (d : ℤ) ∧ avg ρ hρ (principal hp n d) ≠ 0 := by
  have : Nontrivial V := CharacterSeparation.nontrivial_of_isIrreducible hi
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨K,hK⟩ := hρ.1 v
  obtain ⟨r,_,hr⟩ := (principal_basis hp n).mem_iff.mp K.mem_nhds_one
  let d : ℕ+ := max r 3
  refine ⟨d,Int.ofNat_le.mpr (show (3:ℕ+) ≤ d from le_max_right _ _),fun h => hv ?_⟩
  have he : avg ρ hρ (principal hp n d) v = v := by
    apply Compact.averageMap_id ρ hρ.1 (principal hp n d).1 (principal hp n d).2
    exact fun g => hK ⟨g.val,hr (principal_mono hp (show r ≤ d from le_max_left _ _) g.property)⟩
  rw [← he,h]; rfl

variable [T2Space (Matrix (Fin n) (Fin n) E)] [LocallyCompactSpace (Matrix (Fin n) (Fin n) E)]
  [SecondCountableTopology (Matrix (Fin n) (Fin n) E)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) E)] [BorelSpace (Matrix (Fin n) (Fin n) E)]
  (ν : Measure (Matrix (Fin n) (Fin n) E)) [ν.IsAddHaarMeasure]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)] [MeasurableSpace (GeneralLinear n E)]
  [BorelSpace (GeneralLinear n E)] (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
  {k : Type} [Field k] [Algebra k E] [TopologicalSpace k] [IsModuleTopology k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x) [CharZero E]
  (A : Module.End ℂ V) (hA : ∀ x, A * ρ x = ρ (theta c hc n x) * A)

set_option maxHeartbeats 1400000 in
include hp ν hA in
theorem cut_test (hi : ρ.IsIrreducible) (f : SchwartzBruhat G) :
    ∃ φ : SchwartzBruhat G, (∀ g, detect c g.val = 0 → φ g = f g) ∧
      twistedDistribution μ ρ hρ A φ ≠ 1 := by
  classical
  obtain ⟨d,hd,hu⟩ := starting_level hp ρ hρ hi
  obtain ⟨R,s,r₀,F,hF,hTube⟩ := tube hp c hc f
  obtain ⟨B,C,hB,hC,hGrowth⟩ := block_growth hp ρ hρ hd c hc A hA
  obtain ⟨D,b,hSave⟩ := saving (n:=n) c hc hp
  obtain ⟨l,hl,hchart⟩ := chart_compact ν μ (isOpenEmbedding_generalLinearVal E E n)
    (compactK E n) (isCompact_integralRange E n) (Hecke.TestFunction.isCompact_support f)
  let Z := ν.real (Units.val '' (integral E n : Set G))
  let p := scale ν (leftAut (shift π n 1))
  have hZ : 0 ≤ Z := measureReal_nonneg
  have hP : 0 < p := scale_pos ν _
  have hB' := zero_le_one.trans hB
  have hC' := zero_le_one.trans hC
  obtain ⟨N,h,hN,hr,hchoice,hsmall⟩ := choose_levels (F*C*l*D*Z) B p (by positivity) hB' hP
    n R (distCoeff n R) r₀.val s b (weight n + D)
  let r : ℕ+ := ⟨N^2,by positivity⟩
  let m := distCoeff n R * N
  obtain ⟨φ,hleft,he,hφ,ht⟩ := hTube r hr
  refine ⟨φ,he,fun hone => ?_⟩
  obtain ⟨z,hz,ho⟩ := hSave h
  let Q (x : Vertex hp n) (g : G) := φ g * blockTrace (proj hp ρ hρ hd x) (ρ g ∘ₗ A)
  let S (x) := Function.support (Q x)
  have hs (x) : IsCompact (S x) := compact_integrand ρ hρ _ A φ
  have ht' {x g} (hg : g ∈ S x) := ht g (left_ne_zero_of_mul hg)
  have hb (x) (hx : x ∈ ball hp n (n*r.val)) (g) (hg : g ∈ S x) :
      Bounded hp R g ∧ Bounded hp m ((rep x)⁻¹*g*theta c hc n (rep x)) := by
    refine ⟨(ht' hg).2.1,?_⟩
    simpa only [m,Nat.cast_mul] using diagonal_bound hp c hc ρ hρ A hA hd
      (R:=R) (ht' hg).2.1 hx hN (show r.val ≤ N^2 from le_rfl) (right_ne_zero_of_mul hg)
  have hmass := saved_mass hp ν c hc (R:=R) (m:=m) (D:=D) hs hb z hz
    (fun u hu x M J hJ => ho u hu M J (s+r) hchoice fun i hi => by
      obtain ⟨g,hg,e⟩ := hJ i hi
      exact ⟨g.val,(ht' hg).2.2,e⟩)
  have hsum := sum_estimate μ (ball hp n (n*r.val)) Q (fun x => l * ν.real (Units.val '' S x))
    (2^h * p^depth n R m) (F*(C*B^(2*m+3))) (l*((2*n*(r.val:ℝ)+1)^n*(D*Z)))
    (by positivity) (by positivity) hs (by
      intro x hx g hg
      rw [show Q x g = _ * _ from rfl,norm_mul]
      exact mul_le_mul (hφ g) (hGrowth m g x (hb x hx g hg).2) (norm_nonneg _) hF)
    (fun x _ => hchart _ (hs x) fun _ hg => (ht' hg).1) (by
      rw [← Finset.mul_sum,mul_left_comm]; exact mul_le_mul_of_nonneg_left hmass hl)
  have heq : ∑ x ∈ ball hp n (n*r.val), ∫ g, Q x g ∂μ = 1 :=
    (finite_trace hp ρ hρ hd hi hu μ A r φ hleft).symm.trans hone
  rw [heq,norm_one,mul_one] at hsum
  apply hsmall.not_ge
  apply hsum.trans
  change F*(C*B^(2*m+3)) * (l*((2*n*(r.val:ℝ)+1)^n*(D*Z))) ≤
    F*C*l*D*Z * B^(2*m+3) * (2*n*(r.val:ℝ)+1)^n
  exact le_of_eq (by ring)

end Langlands.Shimura.ClozelPadicPlace.Lattice
