import Langlands.Representation.Aubert.Twisted.DiagonalTrace
import Langlands.Endoscopy.TwistedAubert.EulerTrace
import Langlands.Representation.Aubert.Twisted.ComplexAction

/-! # Signed character identities of the twisted induction--Jacquet complex -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General BaseChange MeasureTheory HarmonicAnalysis

universe uI uG uV

section Orbits

variable {ι : Type uI} [LinearOrder ι]

/-- The number of orbits of an involution `a` on a stable finite set `s`: every
orbit contains exactly one element `i` with `i ≤ a i`. -/
def orbitCount (a : Equiv.Perm ι) (s : Finset ι) : ℕ := (s.filter fun i => i ≤ a i).card

/-- For an involution stabilizing `s`, the orientation sign is the sign of the
induced permutation of `s`, so `(-1)^|s|` times it is `(-1)` to the number of orbits. -/
theorem neg_one_pow_card_mul_orientationSign (a : Equiv.Perm ι) (ha : Function.Involutive a)
    (s : Finset ι) (hs : s.map a.toEmbedding = s) :
    (-1 : ℂ) ^ s.card * orientationSign a s = (-1 : ℂ) ^ orbitCount a s := by
  have haa : ∀ i, a (a i) = i := ha
  have mem : ∀ i ∈ s, a i ∈ s := fun i hi => by
    rw [← hs]
    exact Finset.mem_map_of_mem _ hi
  let inv := (s ×ˢ s).filter fun p : ι × ι => p.1 < p.2 ∧ a p.2 < a p.1
  have hcount : inversionCount a s = inv.card := rfl
  have hnon : (-1 : ℂ) ^ (inv.filter fun p => ¬ p.2 = a p.1).card = 1 := by
    rw [← Finset.prod_const]
    refine Finset.prod_involution (fun p _ => (a p.2, a p.1)) (fun _ _ => by norm_num) ?_ ?_ ?_
    · intro p hp _ heq
      simp only [Finset.mem_filter] at hp
      apply hp.2
      have h1 : a p.2 = p.1 := congrArg Prod.fst heq
      rw [← h1, haa]
    · intro p hp
      simp only [inv, Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨mem _ h2, mem _ h1⟩, h4, by rwa [haa, haa]⟩, fun h => h5 ?_⟩
      rw [haa] at h
      exact h.symm
    · intro p _
      simp [haa]
  have hfix : (inv.filter fun p => p.2 = a p.1).card = (s.filter fun i => i < a i).card := by
    refine Finset.card_nbij' (fun p => p.1) (fun i => (i, a i)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [inv, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨⟨h1, _⟩, h3, _⟩, h5⟩ := hp
      exact ⟨h1, h5 ▸ h3⟩
    · intro i hi
      simp only [inv, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hi ⊢
      exact ⟨⟨⟨hi.1, mem _ hi.1⟩, hi.2, by rw [haa]; exact hi.2⟩, by simp⟩
    · intro p hp
      simp only [inv, Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2.symm
    · intro i _
      rfl
  have hswap : (s.filter fun i => ¬ i ≤ a i).card = (s.filter fun i => i < a i).card := by
    refine Finset.card_nbij' a a ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, not_le] at hi ⊢
      exact ⟨mem _ hi.1, by rw [haa]; exact hi.2⟩
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, not_le] at hi ⊢
      exact ⟨mem _ hi.1, by rw [haa]; exact hi.2⟩
    · intro i _
      exact haa i
    · intro i _
      exact haa i
  have hsplit := Finset.card_filter_add_card_filter_not (s := inv)
    (fun p : ι × ι => p.2 = a p.1)
  have hs' := Finset.card_filter_add_card_filter_not (s := s) (fun i => i ≤ a i)
  rw [orientationSign, hcount, ← hsplit, pow_add, hnon, mul_one, hfix, orbitCount, ← hs',
    hswap, ← pow_add, add_assoc, ← two_mul, pow_add, pow_mul]
  norm_num

end Orbits

section Traces

variable {ι : Type uI} [Fintype ι] [LinearOrder ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable {P M U : Finset ι → Subgroup G}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (A : SmoothRep.{0, uG, max uG uV} ℂ G)

omit [Fintype ι] [LinearOrder ι] in
theorem degreeRepresentation_apply (k : ℕ) (g : G)
    (x : Complex.Degree P M U h hclosed A k) (u : {t : Finset ι // t.card = k}) :
    Complex.degreeRepresentation P M U h hclosed A k g x u =
      Complex.termRepresentation P M U h hclosed A u.1 g (x u) := rfl

/-- The inclusion of a term into its homogeneous degree. -/
def termInclusion (k : ℕ) (t : {t : Finset ι // t.card = k}) :
    (Complex.termRepresentation P M U h hclosed A t.1).IntertwiningMap
      (Complex.degreeRepresentation P M U h hclosed A k) where
  toLinearMap := LinearMap.single ℂ (fun s : {t : Finset ι // t.card = k} =>
    Complex.Term P M U h hclosed A s.1) t
  isIntertwining' g := LinearMap.ext fun v => funext fun u => by
    change Pi.single (M := fun s : {t : Finset ι // t.card = k} =>
        Complex.Term P M U h hclosed A s.1) t
        (Complex.termRepresentation P M U h hclosed A t.1 g v) u =
      Complex.termRepresentation P M U h hclosed A u.1 g
        (Pi.single (M := fun s : {t : Finset ι // t.card = k} =>
          Complex.Term P M U h hclosed A s.1) t v u)
    by_cases hu : u = t
    · subst hu
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hu, map_zero]

omit [Fintype ι] in
theorem termInclusion_apply (k : ℕ) (t : {t : Finset ι // t.card = k})
    (v : Complex.Term P M U h hclosed A t.1) :
    termInclusion h hclosed A k t v = Pi.single (M := fun s : {t : Finset ι // t.card = k} =>
      Complex.Term P M U h hclosed A s.1) t v := rfl

/-- The projection of a homogeneous degree onto one term. -/
def termProjection (k : ℕ) (t : {t : Finset ι // t.card = k}) :
    (Complex.degreeRepresentation P M U h hclosed A k).IntertwiningMap
      (Complex.termRepresentation P M U h hclosed A t.1) where
  toLinearMap := LinearMap.proj (R := ℂ) (φ := fun s : {t : Finset ι // t.card = k} =>
    Complex.Term P M U h hclosed A s.1) t
  isIntertwining' _ := LinearMap.ext fun _ => rfl

theorem sum_inclusion_projection (k : ℕ) :
    ∑ t, (termInclusion h hclosed A k t).toLinearMap ∘ₗ
      (termProjection h hclosed A k t).toLinearMap = LinearMap.id :=
  LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]
    exact Finset.univ_sum_single x

omit [Fintype ι] in
variable {h hclosed A} in
/-- A term of an admissible homogeneous degree is admissible. -/
theorem termAdmissible
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (s : Finset ι) : IsAdmissible (Complex.termRepresentation P M U h hclosed A s) :=
  isAdmissible_of_injective (termInclusion h hclosed A s.card ⟨s, rfl⟩)
    (fun x y hxy => by
      have hc := congrFun hxy ⟨s, rfl⟩
      rwa [termInclusion_apply, termInclusion_apply, Pi.single_eq_same,
        Pi.single_eq_same] at hc) (hadm _)

/-- The complex as a diagram for the alternating trace, with compatible operators. -/
def traceDiagram (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (op : ∀ k, Module.End ℂ (Complex.Degree P M U h hclosed A k))
    (hop : ∀ k x, op (k + 1) (Complex.differential P M U h hclosed hδ hP hU A k x) =
      Complex.differential P M U h hclosed hδ hP hU A k (op k x)) :
    Endoscopy.TwistedAubert.TraceDiagram.{uG, max uI uG uV} G where
  V k := Complex.Degree P M U h hclosed A k
  ρ k := Complex.degreeRepresentation P M U h hclosed A k
  adm := hadm
  d k := Complex.differential P M U h hclosed hδ hP hU A k
  op := op
  comm := hop

omit [LinearOrder ι] in
/-- An alternating sum over degrees, with the degree-`k` part a sum over the subsets
of cardinality `k`, is the alternating sum over all subsets when nothing survives
beyond degree `m`. -/
theorem sum_degrees (m : ℕ) (F : Finset ι → ℂ) (hF : ∀ s : Finset ι, m < s.card → F s = 0) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * ∑ t : {t : Finset ι // t.card = k}, F t.1 =
      ∑ s : Finset ι, (-1 : ℂ) ^ s.card * F s := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset ι => s.card ≤ m)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s : Finset ι => ¬ s.card ≤ m)
    (fun s hs => by
      rw [Finset.mem_filter, not_le] at hs
      rw [hF s hs.2, mul_zero]), add_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
    (fun s hs => by
      rw [Finset.mem_filter] at hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.mul_sum]
  rw [← Finset.sum_subtype ((Finset.univ.filter fun s : Finset ι => s.card ≤ m).filter
    fun s => s.card = k) (p := fun s : Finset ι => s.card = k) (fun s => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hs => hs.2
      · exact fun hs => ⟨by omega, hs⟩) (fun s => (-1 : ℂ) ^ k * F s)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_filter] at hs
  rw [hs.2]

section Transport

variable (F : FamilyTwist P M U) (E : A →ₗ[ℂ] A)
  (hE : ∀ (g : G) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))

omit [Fintype ι] in
private theorem transport_single {k : ℕ} (t : {t : Finset ι // t.card = k})
    (ht : t.1.map F.a.toEmbedding = t.1) (v : Complex.Term P M U h hclosed A t.1) :
    ∀ (u : {t : Finset ι // t.card = k}) (_ : u = t) (hut : u.1.map F.a.toEmbedding = t.1),
      termTransport h hclosed F A A E hE hut
          (Pi.single (M := fun s : {t : Finset ι // t.card = k} =>
            Complex.Term P M U h hclosed A s.1) t v u) =
        termTransport h hclosed F A A E hE ht v := by
  intro u hu hut
  subst hu
  rw [Pi.single_eq_same]

omit [Fintype ι] [LinearOrder ι] in
private theorem map_symm_of_stable (a : Equiv.Perm ι) (s : Finset ι)
    (hs : s.map a.toEmbedding = s) : s.map a.symm.toEmbedding = s := by
  conv_lhs => rw [← hs]
  rw [Finset.map_map]
  convert Finset.map_refl
  ext i
  simp

omit [Fintype ι] in
/-- On a stable term, the diagonal block of the degree map is the orientation sign
times the natural transport. -/
theorem degreeTwist_single_of_stable {k : ℕ} (t : {t : Finset ι // t.card = k})
    (ht : t.1.map F.a.toEmbedding = t.1) (v : Complex.Term P M U h hclosed A t.1) :
    degreeTwist h hclosed hδ hP hU F A A E hE k (termInclusion h hclosed A k t v) t =
      orientationSign F.a t.1 • termTransport h hclosed F A A E hE ht v := by
  have hs := map_symm_of_stable F.a t.1 ht
  have hsign : orientationSign F.a (t.1.map F.a.symm.toEmbedding) = orientationSign F.a t.1 := by
    rw [hs]
  rw [degreeTwist_apply, hsign, termInclusion_apply]
  rw [transport_single h hclosed A F E hE t ht v
    ⟨t.1.map F.a.symm.toEmbedding, (DiagramTwist.card_map_symm (a := F.a) t.1).trans t.2⟩
    (Subtype.ext hs)]

omit [Fintype ι] in
/-- Off the stable terms the diagonal block of the degree map vanishes. -/
theorem degreeTwist_single_of_not_stable {k : ℕ} (t : {t : Finset ι // t.card = k})
    (ht : ¬ t.1.map F.a.toEmbedding = t.1) (v : Complex.Term P M U h hclosed A t.1) :
    degreeTwist h hclosed hδ hP hU F A A E hE k (termInclusion h hclosed A k t v) t = 0 := by
  rw [degreeTwist_apply, termInclusion_apply]
  have hne : (⟨t.1.map F.a.symm.toEmbedding,
      (DiagramTwist.card_map_symm (a := F.a) t.1).trans t.2⟩ :
        {t : Finset ι // t.card = k}) ≠ t := by
    intro heq
    apply ht
    have h1 : t.1.map F.a.symm.toEmbedding = t.1 := congrArg Subtype.val heq
    conv_lhs => rw [← h1]
    rw [Finset.map_map]
    convert Finset.map_refl
    ext i
    simp
  rw [Pi.single_eq_of_ne hne, map_zero, smul_zero]

end Transport

variable [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [Fintype ι] [LinearOrder ι] in
/-- Twisted distributions of an endomorphism of the zero space vanish. -/
theorem twistedDistribution_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) (T : Module.End ℂ V) :
    twistedDistribution μ ρ hρ T = 0 := by
  have hT : T = (0 : ℂ) • T := Subsingleton.elim _ _
  rw [hT, twistedDistribution_smul, zero_smul]

omit [Fintype ι] [LinearOrder ι] in
theorem twistedDistribution_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) :
    twistedDistribution μ ρ hρ 0 = 0 := by
  have hT : (0 : Module.End ℂ V) = (0 : ℂ) • (0 : Module.End ℂ V) := (zero_smul ℂ _).symm
  rw [hT, twistedDistribution_smul, zero_smul]

/-- Twisted Euler--Poincaré principle for the complex exact before degree `m`. -/
theorem alternating_degree
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (m : ℕ) (hexact : ∀ k < m,
      LinearMap.ker (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap =
        Complex.boundary P M U h hclosed hδ hP hU A k)
    (hterm : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m))
    (op : ∀ k, Module.End ℂ (Complex.Degree P M U h hclosed A k))
    (hop : ∀ k x, op (k + 1) (Complex.differential P M U h hclosed hδ hP hU A k x) =
      Complex.differential P M U h hclosed hδ hP hU A k (op k x))
    (T : Module.End ℂ (Complex.Terminal P M U h hclosed hδ hP hU A m))
    (hT : ∀ x, Complex.terminalProjection P M U h hclosed hδ hP hU A m (op m x) =
      T (Complex.terminalProjection P M U h hclosed hδ hP hU A m x))
    (f : SchwartzBruhat G) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k *
        twistedDistribution μ (Complex.degreeRepresentation P M U h hclosed A k) (hadm k)
          (op k) f =
      (-1 : ℂ) ^ m * twistedDistribution μ
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m) hterm T f := by
  refine (traceDiagram h hclosed hδ hP hU A hadm op hop).alternating_eq μ m hterm
    (Complex.terminalProjection P M U h hclosed hδ hP hU A m) ⟨fun i hi => ?_, ?_,
      Complex.terminalProjection_surjective P M U h hclosed hδ hP hU A m⟩ T hT f
  · have he := (hexact i hi).symm
    cases i <;> exact he
  · have he := (Complex.terminalProjection_ker P M U h hclosed hδ hP hU A m).symm
    clear hexact hterm hT T
    cases m <;> exact he

variable {A} in
/-- The ordinary character of a degree is the sum of the characters of its terms. -/
theorem degree_character
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (k : ℕ) (f : SchwartzBruhat G) :
    twistedDistribution μ (Complex.degreeRepresentation P M U h hclosed A k) (hadm k) 1 f =
      ∑ t : {t : Finset ι // t.card = k}, Character.distribution μ
        (Complex.termRepresentation P M U h hclosed A t.1) (termAdmissible hadm t.1) f := by
  rw [twistedDistribution_eq_sum_diagonal (ι := {t : Finset ι // t.card = k}) μ _ (hadm k)
    (fun t : {t : Finset ι // t.card = k} => Complex.termRepresentation P M U h hclosed A t.1)
    (fun t => termAdmissible hadm t.1) (termInclusion h hclosed A k)
    (termProjection h hclosed A k) (sum_inclusion_projection h hclosed A k), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hb : (termProjection h hclosed A k t).toLinearMap ∘ₗ (1 : Module.End ℂ _) ∘ₗ
      (termInclusion h hclosed A k t).toLinearMap = 1 :=
    LinearMap.ext fun v => Pi.single_eq_same (M := fun s : {t : Finset ι // t.card = k} =>
      Complex.Term P M U h hclosed A s.1) t v
  rw [hb, twistedDistribution_one]

section Transport

variable (F : FamilyTwist P M U) (E : A →ₗ[ℂ] A)
  (hE : ∀ (g : G) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))

variable {A} in
/-- The twisted trace of the natural transport on a stable term; zero on other terms. -/
def naturalTrace
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (s : Finset ι) : Distribution G :=
  if hs : s.map F.a.toEmbedding = s then
    twistedDistribution μ (Complex.termRepresentation P M U h hclosed A s) (termAdmissible hadm s)
      (termTransport h hclosed F A A E hE hs)
  else 0

set_option synthInstance.maxHeartbeats 400000 in
variable {A} in
/-- The twisted trace of the degree map is the signed sum of the natural traces of
the stable terms. -/
theorem degree_twisted
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (k : ℕ) (f : SchwartzBruhat G) :
    twistedDistribution μ (Complex.degreeRepresentation P M U h hclosed A k) (hadm k)
        (degreeTwist h hclosed hδ hP hU F A A E hE k) f =
      ∑ t : {t : Finset ι // t.card = k},
        orientationSign F.a t.1 * naturalTrace h hclosed μ F E hE hadm t.1 f := by
  rw [twistedDistribution_eq_sum_diagonal (ι := {t : Finset ι // t.card = k}) μ _ (hadm k)
    (fun t : {t : Finset ι // t.card = k} => Complex.termRepresentation P M U h hclosed A t.1)
    (fun t => termAdmissible hadm t.1) (termInclusion h hclosed A k)
    (termProjection h hclosed A k) (sum_inclusion_projection h hclosed A k), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t.1.map F.a.toEmbedding = t.1
  · have hb : (termProjection h hclosed A k t).toLinearMap ∘ₗ
        degreeTwist h hclosed hδ hP hU F A A E hE k ∘ₗ
          (termInclusion h hclosed A k t).toLinearMap =
        orientationSign F.a t.1 • termTransport h hclosed F A A E hE ht :=
      LinearMap.ext fun v => degreeTwist_single_of_stable h hclosed hδ hP hU A F E hE t ht v
    rw [hb, twistedDistribution_smul, naturalTrace, dite_eq_left ht, LinearMap.smul_apply, smul_eq_mul]
  · have hb : (termProjection h hclosed A k t).toLinearMap ∘ₗ
        degreeTwist h hclosed hδ hP hU F A A E hE k ∘ₗ
          (termInclusion h hclosed A k t).toLinearMap = 0 :=
      LinearMap.ext fun v => degreeTwist_single_of_not_stable h hclosed hδ hP hU A F E hE t ht v
    rw [hb, twistedDistribution_zero, naturalTrace, dite_eq_right ht, LinearMap.zero_apply,
      mul_zero]

end Transport

/-- **Inner identity.** If the complex is exact before degree `m` and every term
beyond degree `m` vanishes, the alternating sum of the characters of all terms is
`(-1)^m` times the character of the terminal cokernel in degree `m`. -/
theorem inner_identity
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (m : ℕ) (hexact : ∀ k < m,
      LinearMap.ker (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap =
        Complex.boundary P M U h hclosed hδ hP hU A k)
    (hvanish : ∀ s : Finset ι, m < s.card → Subsingleton (Complex.Term P M U h hclosed A s))
    (hterm : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m))
    (f : SchwartzBruhat G) :
    ∑ s : Finset ι, (-1 : ℂ) ^ s.card * Character.distribution μ
        (Complex.termRepresentation P M U h hclosed A s) (termAdmissible hadm s) f =
      (-1 : ℂ) ^ m * Character.distribution μ
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m) hterm f := by
  rw [← sum_degrees m _ (fun s hs => by
    have := hvanish s hs
    rw [← twistedDistribution_one, twistedDistribution_subsingleton, LinearMap.zero_apply])]
  simp_rw [← degree_character h hclosed μ hadm]
  rw [← twistedDistribution_one]
  exact alternating_degree h hclosed hδ hP hU A μ hadm m hexact hterm (fun _ => 1)
    (fun _ _ => rfl) 1 (fun _ => rfl) f

/-- **Outer identity.** Under the same hypotheses, for an involutive permutation of
the roots, the sum over the stable subsets `s` of `(-1)` to the number of orbits on
`s` times the natural twisted trace of the term is `(-1)^m` times the twisted trace
of the induced operator on the terminal cokernel. -/
theorem outer_identity (F : FamilyTwist P M U) (ha : Function.Involutive F.a)
    (E : A →ₗ[ℂ] A)
    (hE : ∀ (g : G) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (m : ℕ) (hexact : ∀ k < m,
      LinearMap.ker (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap =
        Complex.boundary P M U h hclosed hδ hP hU A k)
    (hvanish : ∀ s : Finset ι, m < s.card → Subsingleton (Complex.Term P M U h hclosed A s))
    (hterm : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m))
    (f : SchwartzBruhat G) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map F.a.toEmbedding = s),
        (-1 : ℂ) ^ orbitCount F.a s * naturalTrace h hclosed μ F E hE hadm s f =
      (-1 : ℂ) ^ m * twistedDistribution μ
        (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m) hterm
        (terminalTwist h hclosed hδ hP hU F A A E hE m) f := by
  have hzero : ∀ s : Finset ι, m < s.card → naturalTrace h hclosed μ F E hE hadm s f = 0 := by
    intro s hs
    have := hvanish s hs
    unfold naturalTrace
    split
    · rw [twistedDistribution_subsingleton, LinearMap.zero_apply]
    · rfl
  have hsum := sum_degrees m
    (fun s => orientationSign F.a s * naturalTrace h hclosed μ F E hE hadm s f)
    (fun s hs => by rw [hzero s hs, mul_zero])
  simp_rw [← degree_twisted h hclosed hδ hP hU μ F E hE hadm] at hsum
  rw [← alternating_degree h hclosed hδ hP hU A μ hadm m hexact hterm
    (degreeTwist h hclosed hδ hP hU F A A E hE)
    (degreeTwist_differential h hclosed hδ hP hU F A A E hE)
    (terminalTwist h hclosed hδ hP hU F A A E hE m) (fun _ => rfl) f, hsum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · next hs =>
    rw [← mul_assoc, neg_one_pow_card_mul_orientationSign F.a ha s hs]
  · next hs =>
    rw [naturalTrace, dite_eq_right hs, LinearMap.zero_apply, mul_zero, mul_zero]

end Traces

end Langlands.Aubert.Twisted
