import Langlands.Representation.Plancherel.DynamicOppositeContragredientScalar
import Langlands.Representation.Plancherel.StandardIntertwiningNonvanishing

/-! # Compact pairings against test sections supported on `(P ∩ K) Q` -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Plancherel

open Aubert.General Induction

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The set `(P ∩ K) Q` of points of `K`, for a subgroup `Q` of `K`. -/
def compactTestSupport (P : Subgroup G) (K : OpenSubgroup G) (Q : Subgroup K) : Set K :=
  {k | ∃ p ∈ P.comap K.toSubgroup.subtype, ∃ q ∈ Q, k = p * q}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- `(P ∩ K) Q` is open in `K` when `Q` is open. -/
theorem isOpen_compactTestSupport [IsTopologicalGroup G] (P : Subgroup G) (K : OpenSubgroup G)
    (Q : Subgroup K) (hQ : IsOpen (Q : Set K)) :
    IsOpen (compactTestSupport P K Q) := by
  have he : compactTestSupport P K Q =
      ⋃ p : P.comap K.toSubgroup.subtype, (fun x : K => (p : K) * x) '' (Q : Set K) := by
    ext k
    simp only [compactTestSupport, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      SetLike.mem_coe]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨⟨p, hp⟩, q, hq, rfl⟩
    · rintro ⟨p, q, hq, rfl⟩
      exact ⟨p, p.property, q, hq, rfl⟩
  rw [he]
  exact isOpen_iUnion fun p => (Homeomorph.mulLeft (p : K)).isOpenMap _ hQ

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- **The compact pairing against a test section.** Let `φ` be a compact-picture section for
`A` that is right invariant under an open subgroup `Q` of `K`, and let `φ̌` be a
compact-picture section for the smooth contragredient that equals `x̌` on `Q` and vanishes off
`(P ∩ K) Q`. Then `⟨φ, φ̌⟩ = μ((P ∩ K) Q) · x̌(φ(1))`, for the Haar probability `μ` on `K`. -/
theorem compactPictureDualPairing_eq_of_test (A : SmoothRep.{0, uG, uV} ℂ M)
    (Q : Subgroup K) (hQ : IsOpen (Q : Set K))
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient)
    (x : SmoothDual A.representation)
    (hφ : ∀ (q : Q) (k : K), eval _ _ φ (k * q) = eval _ _ φ k)
    (hφ'Q : ∀ q : Q, eval _ _ φ' q = x)
    (hφ'0 : ∀ k : K, k ∉ compactTestSupport P K Q → eval _ _ φ' k = 0) :
    compactPictureDualPairing h K hK A φ φ' =
      ((CompactInduction.measure K hK (compactTestSupport P K Q)).toReal : ℂ) *
        smoothDualPairing A.representation x (eval _ _ φ 1) := by
  have hS : MeasurableSet (compactTestSupport P K Q) :=
    (isOpen_compactTestSupport P K Q hQ).measurableSet
  unfold compactPictureDualPairing
  calc _ = ∫ k : K, (compactTestSupport P K Q).indicator
        (fun _ => smoothDualPairing A.representation x (eval _ _ φ 1)) k
          ∂CompactInduction.measure K hK := by
        refine integral_congr_ae (ae_of_all _ fun k => ?_)
        by_cases hk : k ∈ compactTestSupport P K Q
        · rw [Set.indicator_of_mem hk]
          obtain ⟨p, hp, q, hq, rfl⟩ := hk
          have h1 := eval_covariant (P.comap K.toSubgroup.subtype)
            (compactPictureInducingRepresentation h K A.contragredient) φ' ⟨p, hp⟩ (q : K)
          have h2 := eval_covariant (P.comap K.toSubgroup.subtype)
            (compactPictureInducingRepresentation h K A) φ ⟨p, hp⟩ (q : K)
          have h3 := hφ ⟨q, hq⟩ 1
          rw [one_mul] at h3
          refine (congrArg₂ (fun a b => smoothDualPairing A.representation a b)
            (h1.trans (congrArg _ (hφ'Q ⟨q, hq⟩))) (h2.trans (congrArg _ h3))).trans ?_
          change smoothDualPairing A.representation
              (smoothContragredient A.representation _ x) (A.representation _ _) = _
          change smoothDualPairing A.representation x
              (A.representation _⁻¹ (A.representation _ _)) = _
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        · rw [Set.indicator_of_notMem hk]
          refine (congrArg (fun a => smoothDualPairing A.representation a
            (eval _ (compactPictureInducingRepresentation h K A) φ k)) (hφ'0 k hk)).trans ?_
          change smoothDualPairing A.representation (0 : SmoothDual A.representation) _ = 0
          rw [map_zero, LinearMap.zero_apply]
    _ = _ := by rw [integral_indicator_const _ hS, Measure.real, Complex.real_smul]

end Langlands.Plancherel

namespace Langlands.Aubert.General.IsSemidirectDecomposition

/-- The common computation behind `levi_mem_mul_of_mul_mem` and
`conj_mem_of_mul_mem`: if `m ∈ M_b` and `x = n u` with `n ∈ P`, `u ∈ Ū` satisfy `x m ∈ P Q`,
then `m = p' k₁` with `p' ∈ P`, `k₁ ∈ Q ∩ P_b`, and `m⁻¹ u m ∈ Q`. -/
theorem exists_mul_of_mul_mem {G : Type*} [Group G] {P Pb Mb Ub Ubar Q : Subgroup G}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : P ≤ Pb)
    (hdisj : ∀ x : G, x ∈ Pb → x ∈ Ubar → x = 1)
    (hnorm : ∀ m ∈ Mb, ∀ u ∈ Ubar, m⁻¹ * u * m ∈ Ubar)
    (hQ : ∀ k ∈ Q, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ ∃ k₂ ∈ Q, k₂ ∈ Ubar ∧ k = k₁ * k₂)
    {m n u : G} (hm : m ∈ Mb) (hn : n ∈ P) (hu : u ∈ Ubar)
    (hxm : ∃ p ∈ P, ∃ k ∈ Q, n * u * m = p * k) :
    (∃ p' ∈ P, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ m = p' * k₁) ∧ m⁻¹ * u * m ∈ Q := by
  obtain ⟨p, hp, k, hk, he⟩ := hxm
  obtain ⟨k₁, hk₁Q, hk₁P, k₂, hk₂Q, hk₂U, rfl⟩ := hQ k hk
  have hmPb : m ∈ Pb := hb.levi_le hm
  -- `z = (n⁻¹ p k₁)⁻¹ m` lies in `P_b` and in `Ū`.
  have hz1 : (n⁻¹ * p * k₁)⁻¹ * m ∈ Pb :=
    Pb.mul_mem (Pb.inv_mem (Pb.mul_mem (Pb.mul_mem (Pb.inv_mem (hPPb hn)) (hPPb hp)) hk₁P)) hmPb
  have hz2 : (n⁻¹ * p * k₁)⁻¹ * m = k₂ * (m⁻¹ * u * m)⁻¹ := by
    have he' : u * m = n⁻¹ * p * k₁ * k₂ := by
      calc u * m = n⁻¹ * (n * u * m) := by group
        _ = n⁻¹ * p * k₁ * k₂ := by rw [he]; group
    calc (n⁻¹ * p * k₁)⁻¹ * m = (n⁻¹ * p * k₁)⁻¹ * (u * m) * (m⁻¹ * u * m)⁻¹ := by group
      _ = k₂ * (m⁻¹ * u * m)⁻¹ := by rw [he']; group
  have hz3 : (n⁻¹ * p * k₁)⁻¹ * m ∈ Ubar := by
    rw [hz2]; exact Ubar.mul_mem hk₂U (Ubar.inv_mem (hnorm m hm u hu))
  have hz := hdisj _ hz1 hz3
  refine ⟨⟨n⁻¹ * p, P.mul_mem (P.inv_mem hn) hp, k₁, hk₁Q, hk₁P, ?_⟩, ?_⟩
  · have := hz
    rw [inv_mul_eq_one] at this
    exact this.symm
  · rw [hz2] at hz
    rw [← mul_inv_eq_one.mp hz]
    exact hk₂Q

/-- **Levi part of a product in `P Q`.** Let `P_b = M_b ⋉ U_b` be a semidirect decomposition,
`P ≤ P_b` a subgroup containing `U_b`, `Ū` a subgroup meeting `P_b` trivially and normalized by
`M_b`, and `Q` a subgroup with `Q = (Q ∩ P_b)(Q ∩ Ū)` whose intersection with `P_b` projects into
`Q`. If `m ∈ M_b` and `x = n u` with `n ∈ P`, `u ∈ Ū` satisfy `x m ∈ P Q`, then
`m ∈ (P ∩ M_b)(Q ∩ M_b)`. -/
theorem levi_mem_mul_of_mul_mem {G : Type*} [Group G] {P Pb Mb Ub Ubar Q : Subgroup G}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : P ≤ Pb) (hUbP : Ub ≤ P)
    (hdisj : ∀ x : G, x ∈ Pb → x ∈ Ubar → x = 1)
    (hnorm : ∀ m ∈ Mb, ∀ u ∈ Ubar, m⁻¹ * u * m ∈ Ubar)
    (hQ : ∀ k ∈ Q, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ ∃ k₂ ∈ Q, k₂ ∈ Ubar ∧ k = k₁ * k₂)
    (hQM : ∀ k : Pb, (k : G) ∈ Q → ((hb.projection k : Mb) : G) ∈ Q)
    {m x : G} (hm : m ∈ Mb) (hx : ∃ n ∈ P, ∃ u ∈ Ubar, x = n * u)
    (hxm : ∃ p ∈ P, ∃ k ∈ Q, x * m = p * k) :
    ∃ p ∈ P, p ∈ Mb ∧ ∃ k ∈ Q, k ∈ Mb ∧ m = p * k := by
  obtain ⟨n, hn, u, hu, rfl⟩ := hx
  obtain ⟨⟨p', hp'P, k₁, hk₁Q, hk₁P, hm'⟩, -⟩ :=
    hb.exists_mul_of_mul_mem hPPb hdisj hnorm hQ hm hn hu hxm
  have hmPb : m ∈ Pb := hb.levi_le hm
  -- Project to the Levi factor `M_b`.
  have hproj : (⟨m, hmPb⟩ : Pb) = ⟨p', hPPb hp'P⟩ * ⟨k₁, hk₁P⟩ := Subtype.ext hm'
  have hpm := congrArg (fun y : Pb => ((hb.projection y : Mb) : G)) hproj
  simp only [map_mul, Subgroup.coe_mul] at hpm
  have hlevi : hb.projection ⟨m, hmPb⟩ = ⟨m, hm⟩ := hb.projection_levi ⟨m, hm⟩
  rw [hlevi] at hpm
  refine ⟨((hb.projection ⟨p', hPPb hp'P⟩ : Mb) : G), ?_, (hb.projection _).2,
    ((hb.projection ⟨k₁, hk₁P⟩ : Mb) : G), hQM ⟨k₁, hk₁P⟩ hk₁Q, (hb.projection _).2, hpm⟩
  have hu' := hb.projection_inv_mul_mem ⟨p', hPPb hp'P⟩
  have : ((hb.projection ⟨p', hPPb hp'P⟩ : Mb) : G) =
      p' * (((hb.projection ⟨p', hPPb hp'P⟩ : Mb) : G)⁻¹ * p')⁻¹ := by group
  rw [this]
  exact P.mul_mem hp'P (P.inv_mem (hUbP hu'))

/-- **Opposite part of a product in `P Q`.** Under the hypotheses of `exists_mul_of_mul_mem`, if
`m ∈ M_b`, `u ∈ Ū` and `n ∈ P` satisfy `n u m ∈ P Q`, then `m⁻¹ u m ∈ Q`. -/
theorem conj_mem_of_mul_mem {G : Type*} [Group G] {P Pb Mb Ub Ubar Q : Subgroup G}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : P ≤ Pb)
    (hdisj : ∀ x : G, x ∈ Pb → x ∈ Ubar → x = 1)
    (hnorm : ∀ m ∈ Mb, ∀ u ∈ Ubar, m⁻¹ * u * m ∈ Ubar)
    (hQ : ∀ k ∈ Q, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ ∃ k₂ ∈ Q, k₂ ∈ Ubar ∧ k = k₁ * k₂)
    {m n u : G} (hm : m ∈ Mb) (hn : n ∈ P) (hu : u ∈ Ubar)
    (hxm : ∃ p ∈ P, ∃ k ∈ Q, n * u * m = p * k) : m⁻¹ * u * m ∈ Q :=
  (hb.exists_mul_of_mul_mem hPPb hdisj hnorm hQ hm hn hu hxm).2

end Langlands.Aubert.General.IsSemidirectDecomposition

namespace Langlands.Plancherel.StandardIntertwining

open Aubert.General Induction

universe uG' uV'

section TestSupport

variable {G : Type uG'} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) (U' : Subgroup G)
  (A : Langlands.SmoothRep.{0, uG', uV'} ℂ M)
  (Q : OpenSubgroup G) (hQ : IsCompact (Q : Set G)) (v : A)
  (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h hU A)
    (conjOpenSubgroup P Q 1).toSubgroup)
  [MeasurableSpace (QuotientSpace (U := U) U')]
  (ν : MeasureTheory.Measure (QuotientSpace (U := U) U'))

/-- The test vector is right invariant under `Q`. -/
theorem sourceTestVector_eval_mul_right (x : G) (k : Q) :
    eval P (leviInflatedInducingRepresentation h hU A)
        (sourceTestVector h hU A Q hQ v hv) (x * (k : G)) =
      eval P (leviInflatedInducingRepresentation h hU A)
        (sourceTestVector h hU A Q hQ v hv) x :=
  compactDoubleCosetSection_mul P (leviInflatedInducingRepresentation h hU A) Q hQ 1 v hv k x

/-- A representing function of the standard integral of the test vector is right invariant
under `Q`. -/
theorem HasIntegral.eval_mul_sourceTestVector (hM : IsClosed (M : Set G))
    {Jf : G → A} (hJ : HasIntegral h hU U' A ν (sourceTestVector h hU A Q hQ v hv) Jf)
    (g : G) (k : Q) : Jf (g * (k : G)) = Jf g := by
  have hint : integrand h hU U' A (g * (k : G)) (sourceTestVector h hU A Q hQ v hv) =
      integrand h hU U' A g (sourceTestVector h hU A Q hQ v hv) := by
    funext q
    induction q using Quotient.inductionOn with
    | h u' =>
      rw [integrand_mk, integrand_mk, ← mul_assoc]
      exact sourceTestVector_eval_mul_right h hU A Q hQ v hv _ k
  have h1 := hJ (g * (k : G))
  rw [hint] at h1
  exact h1.unique (compactCofinal hM) A.property (hJ g)

/-- A representing function of the standard integral of the test vector vanishes at every
`g` such that no point of `U' g` lies in `P Q`. -/
theorem HasIntegral.eval_eq_zero_sourceTestVector (hM : IsClosed (M : Set G))
    {Jf : G → A} (hJ : HasIntegral h hU U' A ν (sourceTestVector h hU A Q hQ v hv) Jf)
    (g : G) (hg : ∀ x ∈ U', ¬ ∃ p ∈ P, ∃ k ∈ Q, x * g = p * k) : Jf g = 0 := by
  have hint : integrand h hU U' A g (sourceTestVector h hU A Q hQ v hv) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h u' =>
      rw [integrand_mk]
      exact sourceTestVector_eval_eq_zero h hU A Q hQ v hv _ (hg _ u'.property)
  have h1 := hJ g
  rw [hint] at h1
  exact h1.unique (compactCofinal hM) A.property HarmonicAnalysis.SmoothWeakIntegral.hasIntegral_zero

/-- **Support of the standard integral of the test vector on a Levi subgroup.** In the setting
of `IsSemidirectDecomposition.levi_mem_mul_of_mul_mem`, assume that every point of the target
radical `U'` is a product `n u` with `n ∈ P` and `u ∈ Ū`. Then a representing function of the
standard integral of the test vector vanishes at every `m ∈ M_b` outside
`(P ∩ M_b)(Q ∩ M_b)`. -/
theorem HasIntegral.eval_eq_zero_sourceTestVector_of_levi (hM : IsClosed (M : Set G))
    {Jf : G → A} (hJ : HasIntegral h hU U' A ν (sourceTestVector h hU A Q hQ v hv) Jf)
    {Pb Mb Ub Ubar : Subgroup G}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : P ≤ Pb) (hUbP : Ub ≤ P)
    (hdisj : ∀ x : G, x ∈ Pb → x ∈ Ubar → x = 1)
    (hnorm : ∀ m ∈ Mb, ∀ u ∈ Ubar, m⁻¹ * u * m ∈ Ubar)
    (hQf : ∀ k ∈ Q, ∃ k₁ ∈ Q, k₁ ∈ Pb ∧ ∃ k₂ ∈ Q, k₂ ∈ Ubar ∧ k = k₁ * k₂)
    (hQM : ∀ k : Pb, (k : G) ∈ Q → ((hb.projection k : Mb) : G) ∈ Q)
    (hU' : ∀ x ∈ U', ∃ n ∈ P, ∃ u ∈ Ubar, x = n * u)
    {m : G} (hm : m ∈ Mb) (hmQ : ¬ ∃ p ∈ P, p ∈ Mb ∧ ∃ k ∈ Q, k ∈ Mb ∧ m = p * k) :
    Jf m = 0 :=
  hJ.eval_eq_zero_sourceTestVector h hU U' A Q hQ v hv ν hM m fun x hx hxm =>
    hmQ (hb.levi_mem_mul_of_mul_mem hPPb hUbP hdisj hnorm hQf hQM hm (hU' x hx) hxm)

end TestSupport

end Langlands.Plancherel.StandardIntertwining

