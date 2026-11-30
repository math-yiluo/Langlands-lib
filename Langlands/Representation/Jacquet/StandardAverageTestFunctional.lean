import Langlands.Representation.Jacquet.StandardCasselmanConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.AdmissibleCoefficientSpace
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakCasselmanCoefficient

/-! # Compact-average test functionals and their constant terms -/

noncomputable section

universe u uV uW

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BruhatTits.SpecialCompact

section TestFunctional

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] standardCasselmanIsAffine standardCasselmanTopology
  standardCasselmanTopologicalGroup standardConstantTermT2Field standardConstantTermLocallyCompact
  standardConstantTermNonarchimedean

variable (hG : IsConnectedReductive G) {i : S.toGrp ⟶ G} (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {J : Set (characterLattice S)} {ζ : cocharacterLattice S}
  (hζ : IsStandardCocharacter i ν J ζ)
  {K0 : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
  (hB : CompactOpenNormalBasis K0 B)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {q : A.toGrp ⟶ S.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν J A q)
  (hmem : ∀ K ∈ B, StandardParabolicBasisMember i ν J q K)

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (rationalPoints G) V) (hρ : IsSmooth ρ)
  (σ : SmoothRep.{0, u, uW} ℂ (standardLeviPoints i ν J))
  (E : V →ₗ[ℂ] σ) (w : SmoothDual σ.representation)
  {K₁ : Subgroup (rationalPoints G)} (hK₁ : K₁ ∈ B)

/-- The linear form `v ↦ w(E(e_{K₁} v))`, where `e_{K₁}` is the normalized average over the
basis member `K₁`. -/
def averageTestLinear : V →ₗ[ℂ] ℂ :=
  smoothDualPairing σ.representation w ∘ₗ E ∘ₗ
    Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁) (hB.1 K₁ hK₁).2.2.2

theorem averageTestLinear_apply (v : V) :
    averageTestLinear hB ρ hρ σ E w hK₁ v =
      smoothDualPairing σ.representation w
        (E (Compact.averageMap ρ hρ (basisOpenSubgroup hB hK₁) (hB.1 K₁ hK₁).2.2.2 v)) :=
  rfl

/-- The test linear form is invariant under `K₁`. -/
theorem averageTestLinear_translate (k : rationalPoints G) (hk : k ∈ K₁) (v : V) :
    averageTestLinear hB ρ hρ σ E w hK₁ (ρ k v) = averageTestLinear hB ρ hρ σ E w hK₁ v := by
  rw [averageTestLinear_apply, averageTestLinear_apply]
  congr 2
  exact Compact.orbitMean_apply
    (ρ.comp (basisOpenSubgroup hB hK₁).toSubgroup.subtype) ⟨k, hk⟩ v

/-- **The compact-average test functional** `v ↦ w(E(e_{K₁} v))`, as a smooth linear form: it
is fixed by `K₁`. -/
def averageTestFunctional : SmoothDual ρ :=
  ⟨averageTestLinear hB ρ hρ σ E w hK₁, basisOpenSubgroup hB hK₁, fun k => by
    ext v
    change averageTestLinear hB ρ hρ σ E w hK₁ (ρ (k : rationalPoints G)⁻¹ v) = _
    exact averageTestLinear_translate hB ρ hρ σ E w hK₁ _ (K₁.inv_mem k.property) v⟩

theorem averageTestFunctional_apply (v : V) :
    smoothDualPairing ρ (averageTestFunctional hB ρ hρ σ E w hK₁) v =
      averageTestLinear hB ρ hρ σ E w hK₁ v :=
  rfl


set_option maxHeartbeats 2000000 in
include hmem in
/-- **The lattice computation of the test functional.** Let `E : V → σ` satisfy
`E(ρ(m u) x) = δ_{U_J}(m)^{1/2} σ(m) E(x)` for `m ∈ M_J(F)` and `u ∈ U_J(F)`, and let `w` and
`δ_{U_J}` be invariant under `K₁ ∩ M_J(F)`. For every `v` and `m₀ ∈ M_J(F)` there is `ε > 0` such
that `w(E(e_{K₁} ρ(m₀ a) v)) = δ_{U_J}(m₀ a)^{1/2} w(σ(m₀ a) E(v))` for every lattice point `a` of
the chamber `C_A^ε`. -/
theorem averageTestLinear_lattice
    (hE : ∀ (m : standardLeviPoints i ν J) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x))
    (hsmall : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      smoothContragredient σ.representation m w = w)
    (hdelta : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      standardHalfModulus i ν J m = 1)
    (v : V) (m₀ : standardLeviPoints i ν J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ CocharacterUniformizer.CAepsilon F A
        (standardParabolicComponentCharacters i ν J q) ε,
      averageTestLinear hB ρ hρ σ E w hK₁
          (ρ ((m₀ * standardComponentHom hA x : standardLeviPoints i ν J) : rationalPoints G) v) =
        standardHalfModulus i ν J (m₀ * standardComponentHom hA x) *
          smoothDualPairing σ.representation w
            (σ.representation (m₀ * standardComponentHom hA x) (E v)) := by
  obtain ⟨U₀, hU₀⟩ := hρ (ρ m₀ v)
  obtain ⟨K₂, hK₂B, hK₂U⟩ := hB.2.mem_iff.mp U₀.mem_nhds_one
  have hoc : IsClosed (standardOppositeUnipotentPoints i ν J : Set (rationalPoints G)) :=
    isClosed_rationalPoint_subgroup F _ (Standard.unipotentHom i (-ν) (Neg.neg '' J))
      (Standard.isRepresentedBy_unipotentHom i (-ν) (Neg.neg '' J))
      (Standard.isClosedSubgroup_unipotentHom i (-ν) (Neg.neg '' J))
  let ΓO : OpenSubgroup (standardOppositeUnipotentPoints i ν J) :=
    (basisOpenSubgroup hB hK₂B).comap (standardOppositeUnipotentPoints i ν J).subtype
      continuous_subtype_val
  have hΓO : IsCompact (ΓO : Set (standardOppositeUnipotentPoints i ν J)) :=
    hoc.isClosedEmbedding_subtypeVal.isCompact_preimage (hB.1 K₂ hK₂B).2.2.2
  obtain ⟨hfac, hcon⟩ := hmem K₁ hK₁
  obtain ⟨ε, hε, hO⟩ := hcon.2.2.2.2.2.2 ΓO hΓO
  refine ⟨ε, hε, fun x hx => ?_⟩
  set a : standardLeviPoints i ν J := standardComponentHom hA x with ha_def
  have ha : (a : rationalPoints G) ∈ standardComponentCAepsilon i ν J q ε := ⟨x, hx, rfl⟩
  have hfix : ∀ l ∈ K₁ ⊓ standardOppositeUnipotentPoints i ν J,
      ρ ((a : rationalPoints G)⁻¹ * l * a) (ρ m₀ v) = ρ m₀ v := by
    intro l hl
    obtain ⟨y, hy, hyeq⟩ := hO _ ha ⟨l, hl, rfl⟩
    have hyK : (y : rationalPoints G) ∈ K₂ := hy
    have h := hU₀ ⟨y, hK₂U hyK⟩
    have hyeq' : (y : rationalPoints G) = (a : rationalPoints G)⁻¹ * l * a := by
      simpa only [Subgroup.coe_subtype, inv_inv] using hyeq
    change ρ (y : rationalPoints G) (ρ m₀ v) = ρ m₀ v at h
    rw [← hyeq']
    exact h
  have hcomm : ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) =
      (a : rationalPoints G) * m₀ := by
    rw [← Subgroup.coe_mul, ← standardComponentHom_commute hA x m₀]
  have hstep1 : ∀ l ∈ K₁ ⊓ standardOppositeUnipotentPoints i ν J,
      ρ l⁻¹ (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v) =
        ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v := by
    intro l hl
    have hl' : l⁻¹ ∈ K₁ ⊓ standardOppositeUnipotentPoints i ν J := inv_mem hl
    have h := hfix l⁻¹ hl'
    rw [hcomm, map_mul, Module.End.mul_apply]
    calc ρ l⁻¹ (ρ (a : rationalPoints G) (ρ m₀ v))
        = ρ (l⁻¹ * (a : rationalPoints G)) (ρ m₀ v) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ ((a : rationalPoints G) * ((a : rationalPoints G)⁻¹ * l⁻¹ * a)) (ρ m₀ v) := by
          rw [show l⁻¹ * (a : rationalPoints G) =
            (a : rationalPoints G) * ((a : rationalPoints G)⁻¹ * l⁻¹ * a) by group]
      _ = ρ (a : rationalPoints G) (ρ ((a : rationalPoints G)⁻¹ * l⁻¹ * a) (ρ m₀ v)) := by
          rw [map_mul, Module.End.mul_apply]
      _ = ρ (a : rationalPoints G) (ρ m₀ v) := by rw [h]
  rw [averageTestLinear_apply]
  let K₁' := basisOpenSubgroup hB hK₁
  have : Finite (Compact.orbit (ρ.comp K₁'.toSubgroup.subtype)
      (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v)) :=
    Compact.finite_orbit_of_smooth ρ hρ K₁' (hB.1 K₁ hK₁).2.2.2 _
  refine HarishChandraSchwartz.map_orbitMean_of_forall_eq (ρ.comp K₁'.toSubgroup.subtype) _
    (smoothDualPairing σ.representation w ∘ₗ E) _ fun k => ?_
  obtain ⟨⟨l, m₁, n⟩, hk⟩ := hfac.2 ⟨(k : rationalPoints G)⁻¹, K₁.inv_mem k.2⟩
  have hk' : (k : rationalPoints G)⁻¹ = (l : rationalPoints G) * m₁ * n :=
    (congrArg Subtype.val hk).symm
  have hkeq : (k : rationalPoints G) = (n : rationalPoints G)⁻¹ * (m₁ : rationalPoints G)⁻¹ *
      (l : rationalPoints G)⁻¹ := by
    rw [← inv_inv (k : rationalPoints G), hk']
    group
  let m₁' : standardLeviPoints i ν J := ⟨(m₁ : rationalPoints G)⁻¹, inv_mem m₁.2.2⟩
  have hu : (m₁ : rationalPoints G) * (n : rationalPoints G)⁻¹ * (m₁ : rationalPoints G)⁻¹ ∈
      standardUnipotentPoints i ν J :=
    (Subgroup.mem_normalizer_iff.mp
      (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν J m₁.2.2) _).mp
      (inv_mem n.2.2)
  have hkeq' : (k : rationalPoints G) = (m₁' : rationalPoints G) *
      ((m₁ : rationalPoints G) * (n : rationalPoints G)⁻¹ * (m₁ : rationalPoints G)⁻¹) *
      (l : rationalPoints G)⁻¹ := by
    rw [hkeq]
    change _ = (m₁ : rationalPoints G)⁻¹ * _ * _
    group
  have hm₁K : (m₁' : rationalPoints G) ∈ K₁ := inv_mem m₁.2.1
  change smoothDualPairing σ.representation w
      (E (ρ (k : rationalPoints G) (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v))) = _
  rw [hkeq', map_mul, Module.End.mul_apply, hstep1 l l.2, hE m₁' _ hu, hdelta m₁' hm₁K, one_smul]
  have hw : smoothDualPairing σ.representation w (σ.representation m₁' (E (ρ
      ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v))) =
      smoothDualPairing σ.representation w (E (ρ
        ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v)) := by
    have h : w.val (σ.representation m₁'⁻¹⁻¹
        (E (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v))) =
        w.val (E (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v)) :=
      congrArg (fun t : SmoothDual σ.representation =>
        t.val (E (ρ ((m₀ * a : standardLeviPoints i ν J) : rationalPoints G) v)))
        (hsmall m₁'⁻¹ (by
          change (m₁ : rationalPoints G)⁻¹⁻¹ ∈ K₁
          rw [inv_inv]
          exact m₁.2.1))
    rw [inv_inv] at h
    exact h
  rw [hw]
  have h1 := hE (m₀ * a) 1 (one_mem _) v
  rw [mul_one] at h1
  rw [h1, map_smul, smul_eq_mul]

set_option maxHeartbeats 2000000 in
include hG hi hν hζ hmem in
open Langlands.Jacquet in
/-- **The constant term of a coefficient of the compact-average test functional.** Let `ρ` and
`σ` be admissible, let `E : V → σ` satisfy `E(ρ(m u) x) = δ_{U_J}(m)^{1/2} σ(m) E(x)` for
`m ∈ M_J(F)` and `u ∈ U_J(F)`, and let `w` and `δ_{U_J}` be invariant under `K₁ ∩ M_J(F)`. For
every stable pairing `b` of the standard data, the constant term along `P_J` of the coefficient
`g ↦ ℓ(ρ(g) v)` of the test functional `ℓ = w ∘ E ∘ e_{K₁}` is the coefficient
`m ↦ w(σ(m) E(v))` of `σ`. -/
theorem coefficientConstantTerm_averageTestFunctional (hρa : IsAdmissible ρ)
    (hσ : IsAdmissible σ.representation)
    {b : Coinvariants (smoothContragredient ρ) (standardOppositeUnipotentPoints i ν J) →ₗ[ℂ]
        Coinvariants ρ (standardUnipotentPoints i ν J) →ₗ[ℂ] ℂ}
    (hb : (standardCasselmanPairingData hG hi hν hζ hB hA hmem).IsStablePairing ρ hρ b)
    (hE : ∀ (m : standardLeviPoints i ν J) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x))
    (hsmall : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      smoothContragredient σ.representation m w = w)
    (hdelta : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      standardHalfModulus i ν J m = 1)
    (v : V) :
    (standardCasselmanPairingData hG hi hν hζ hB hA hmem).coefficientConstantTerm ρ b
        (standardRadicalModulus i ν J) (averageTestFunctional hB ρ hρ σ E w hK₁) v =
      fun m => smoothDualPairing σ.representation w (σ.representation m (E v)) := by
  set D := standardCasselmanPairingData hG hi hν hζ hB hA hmem with hD
  obtain ⟨-, -, -, y, ⟨hyCA, hy⟩, -⟩ := hA.strictElement_spec i ν hi hζ
  have hfin := (exists_strictly_contracting_point hi hζ hA).1
  set gL : standardLeviPoints i ν J := standardComponentHom hA y with hgL
  let Z : Subgroup (standardLeviPoints i ν J) := Subgroup.zpowers gL
  have hZ : ∀ z ∈ Z, ∀ m : standardLeviPoints i ν J, z * m = m * z := fun z hz m =>
    standardComponentHom_range_central hA z (Subgroup.zpowers_le.mpr (MonoidHom.mem_range.mpr ⟨y, rfl⟩) hz) m
  let s : Z := ⟨gL, Subgroup.mem_zpowers gL⟩
  have hspow : ∀ r : ℕ, ((s ^ r : Z) : standardLeviPoints i ν J) =
      standardComponentHom hA (y ^ r) := fun r => by
    rw [Subgroup.coe_pow, map_pow]
  have hS : Subgroup.closure ({s} : Set Z) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    have e : z = s ^ k := by
      apply Subtype.ext
      rw [Subgroup.coe_zpow]
      exact hk.symm
    rw [e]
    exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton s)) k
  refine HarishChandraSchwartz.eq_of_mem_coefficientFunctionSpace_of_eqOn_cones Z hZ
    (hb.exists_admissible_coefficientConstantTerm
      (standardCasselmanPairingData_admits hG hi hν hζ hB hA hmem ρ hρa)
      (standardRadicalModulus i ν J) isOpen_ker_standardRadicalModulus hρa
      (hasIwahoriContractionBasis_standard hi hζ hB hA hmem) _ v)
    ⟨σ, hσ, HarishChandraSchwartz.matrixCoefficient_mem_coefficientFunctionSpace σ w (E v)⟩
    hS fun m => ?_
  obtain ⟨ε₁, hε₁, e₁⟩ := standard_lattice_asymptotics hG hi hν hζ hB hA hmem ρ hρa hb (ρ m v)
    (averageTestFunctional hB ρ hρ σ E w hK₁)
  obtain ⟨ε₂, hε₂, e₂⟩ :=
    averageTestLinear_lattice hB hA hmem ρ hρ σ E w hK₁ hE hsmall hdelta v m
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp
    (eventually_pow_mem_standardCone hfin hy (lt_min hε₁ hε₂))
  refine ⟨{z | ∃ r, r₀ ≤ r ∧ z = s ^ r}, ⟨s ^ r₀, r₀, le_rfl, rfl⟩, ?_, ?_⟩
  · rintro c ⟨r, hr, rfl⟩ x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨r + 1, hr.trans (Nat.le_succ r), (pow_succ s r).symm⟩
  · rintro c ⟨r, hr, rfl⟩
    have hx := hr₀ r hr
    have hlat₁ : y ^ r ∈ CocharacterUniformizer.CAepsilon F A
        (standardParabolicComponentCharacters i ν J q) ε₁ :=
      ⟨pow_mem hyCA r, fun α hα => (hx α hα).trans_le (min_le_left _ _)⟩
    have hlat₂ : y ^ r ∈ CocharacterUniformizer.CAepsilon F A
        (standardParabolicComponentCharacters i ν J q) ε₂ :=
      ⟨pow_mem hyCA r, fun α hα => (hx α hα).trans_le (min_le_right _ _)⟩
    rw [hspow r]
    have hpt : ρ ((m * standardComponentHom hA (y ^ r) : standardLeviPoints i ν J) :
        rationalPoints G) v = ρ (rationalPoints.map (q ≫ i) (y ^ r)) (ρ m v) := by
      rw [← standardComponentHom_commute hA (y ^ r) m]
      change ρ (rationalPoints.map (q ≫ i) (y ^ r) * (m : rationalPoints G)) v = _
      rw [map_mul, Module.End.mul_apply]
    have key := e₁ _ ⟨y ^ r, hlat₁, rfl⟩
    rw [← hpt] at key
    rw [← StablePairingData.inv_sqrt_mul_eq_coefficientConstantTerm D ρ b
      (standardRadicalModulus i ν J) _ v _ key, averageTestFunctional_apply, e₂ _ hlat₂]
    change (standardHalfModulus i ν J _)⁻¹ * (standardHalfModulus i ν J _ * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (standardHalfModulus_ne_zero _), one_mul]

include hB in
/-- **Small enough basis members.** For every smooth linear form `w` on `σ`, some member `K₁`
of the basis has `K₁ ∩ M_J(F)` inside the stabilizer of `w` and inside the kernel of `δ_{U_J}`;
so `K₁` satisfies the invariance hypotheses of `coefficientConstantTerm_averageTestFunctional`. -/
theorem exists_mem_basis_averageTest_hypotheses :
    ∃ K₁ ∈ B, (∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
        smoothContragredient σ.representation m w = w) ∧
      ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
        standardHalfModulus i ν J m = 1 := by
  obtain ⟨H, hH⟩ := isSmooth_smoothContragredient σ.representation w
  let O : Set (standardLeviPoints i ν J) :=
    (H : Set (standardLeviPoints i ν J)) ∩ ((standardRadicalModulus i ν J).ker : Set _)
  have hO : IsOpen O := H.isOpen.inter isOpen_ker_standardRadicalModulus
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.mp hO
  have hone : (1 : rationalPoints G) ∈ U := by
    have h : (1 : standardLeviPoints i ν J) ∈ O :=
      ⟨H.one_mem, (standardRadicalModulus i ν J).ker.one_mem⟩
    rw [← hUO] at h
    exact h
  obtain ⟨K₁, hK₁B, hK₁U⟩ := hB.2.mem_iff.mp (hU.mem_nhds hone)
  have hO' : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ → m ∈ O := by
    intro m hm
    rw [← hUO]
    exact hK₁U hm
  refine ⟨K₁, hK₁B, fun m hm => ?_, fun m hm => ?_⟩
  · exact (Representation.mem_invariants _ _).mp hH ⟨m, (hO' m hm).1⟩
  · have h1 : standardRadicalModulus i ν J m = 1 := MonoidHom.mem_ker.mp (hO' m hm).2
    simp [standardHalfModulus, h1]

omit [LocallyOfFiniteType G.X.hom] in
include hB in
/-- Compact open subgroups are cofinal among the open subgroups of `M_J(F)`: the intersections
of `M_J(F)` with the members of the basis `B` are compact open. -/
theorem standardLevi_compactOpen_cofinal (H : OpenSubgroup (standardLeviPoints i ν J)) :
    ∃ L : OpenSubgroup (standardLeviPoints i ν J),
      IsCompact (L : Set (standardLeviPoints i ν J)) ∧ L ≤ H := by
  obtain ⟨U, hU, hUH⟩ := isOpen_induced_iff.mp H.isOpen
  have hone : (1 : rationalPoints G) ∈ U := by
    have h : (1 : standardLeviPoints i ν J) ∈ (H : Set (standardLeviPoints i ν J)) := H.one_mem
    rw [← hUH] at h
    exact h
  obtain ⟨K, hKB, hKU⟩ := hB.2.mem_iff.mp (hU.mem_nhds hone)
  refine ⟨(basisOpenSubgroup hB hKB).comap (standardLeviPoints i ν J).subtype
    continuous_subtype_val, ?_, fun m hm => ?_⟩
  · exact (isClosed_standardLeviPoints i ν J).isClosedEmbedding_subtypeVal.isCompact_preimage
      (hB.1 K hKB).2.2.2
  · change m ∈ (H : Set (standardLeviPoints i ν J))
    rw [← hUH]
    exact hKU hm

open Langlands.Jacquet in
/-- A map through the normalized Jacquet module along `U_J` has the covariance required of `E`
in `averageTestLinear_lattice`: `α(ρ(m u) x) = δ^{1/2}(m) σ(m) α(x)` on Jacquet classes. -/
theorem jacquetComp_covariant
    (α : (normalizedActionOfModulus ρ (standardUnipotentPoints i ν J) (standardLeviPoints i ν J)
      (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν J)
      (standardRadicalModulus i ν J)).IntertwiningMap σ.representation)
    (m : standardLeviPoints i ν J) (u : rationalPoints G)
    (hu : u ∈ standardUnipotentPoints i ν J) (x : V) :
    (α.toLinearMap ∘ₗ Jacquet.mk ρ (standardUnipotentPoints i ν J))
        (ρ ((m : rationalPoints G) * u) x) =
      standardHalfModulus i ν J m • σ.representation m
        ((α.toLinearMap ∘ₗ Jacquet.mk ρ (standardUnipotentPoints i ν J)) x) := by
  have hmk : ∀ y : V, Jacquet.mk ρ (standardUnipotentPoints i ν J) (ρ (m : rationalPoints G) y) =
      standardHalfModulus i ν J m • normalizedActionOfModulus ρ (standardUnipotentPoints i ν J)
        (standardLeviPoints i ν J) (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν J)
        (standardRadicalModulus i ν J) m (Jacquet.mk ρ (standardUnipotentPoints i ν J) y) := by
    intro y
    have h1 : standardHalfModulus i ν J m *
        (((NNReal.sqrt (standardRadicalModulus i ν J m : ℝ≥0) : ℝ) : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (standardHalfModulus_ne_zero m)
    rw [normalizedActionOfModulus_mk, smul_smul, h1, one_smul]
  have hu' : Jacquet.mk ρ (standardUnipotentPoints i ν J) (ρ u x) =
      Jacquet.mk ρ (standardUnipotentPoints i ν J) x :=
    mk_apply_subgroup ρ (standardUnipotentPoints i ν J) ⟨u, hu⟩ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mul, Module.End.mul_apply, hmk, hu',
    map_smul]
  congr 1
  exact LinearMap.congr_fun (α.isIntertwining' m) _

end TestFunctional

section WeakPart

open Langlands.Jacquet Langlands.HarishChandraSchwartz

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] standardCasselmanIsAffine standardCasselmanTopology
  standardCasselmanTopologicalGroup standardConstantTermT2Field standardConstantTermLocallyCompact
  standardConstantTermNonarchimedean

variable (hG : IsConnectedReductive G) {i : S.toGrp ⟶ G} (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {J : Set (characterLattice S)} {ζ : cocharacterLattice S}
  (hζ : IsStandardCocharacter i ν J ζ)
  {K0 : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
  (hB : CompactOpenNormalBasis K0 B)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {q : A.toGrp ⟶ S.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν J A q)
  (hmem : ∀ K ∈ B, StandardParabolicBasisMember i ν J q K)

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (rationalPoints G) V) (hρ : IsSmooth ρ)

/-- **Dual-identity data for compact-average test functionals.** For a function
`L : V → SmoothDual ρ → X → ℂ` and a map `φ : X → M_J(F)`: there are an admissible smooth
representation `σ` of `M_J(F)` on which the split component acts by a unitary character, and a
linear map `E : V → σ` with `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)` for `m ∈ M_J(F)` and
`u ∈ U_J(F)`, such that `L(v, ℓ, x) = 0` whenever `E(v) = 0`, and a set `S` of smooth linear
forms on `σ` that separates the vectors of `σ` up to translation (for every `y ≠ 0` some `w ∈ S`
and `m ∈ M_J(F)` have `w(σ(m) y) ≠ 0`), such that for every `w ∈ S` some `K₁ ∈ B`, with
`K₁ ∩ M_J(F)` fixing `w` and inside the kernel of `δ`, satisfies `L(v, ℓ_w, x) = w(σ(φ x) E(v))`
for all `v` and `x`, where `ℓ_w` is the compact-average test functional `w ∘ E ∘ e_{K₁}`. -/
def AverageTestDualIdentity {X : Type*} (φ : X → standardLeviPoints i ν J)
    (L : V → SmoothDual ρ → X → ℂ) : Prop :=
  ∃ (σ : SmoothRep.{0, u, uV} ℂ (standardLeviPoints i ν J)) (E : V →ₗ[ℂ] σ),
    IsAdmissible σ.representation ∧
    (∃ ψ : rationalPoints A.toGrp →* ℂˣ, (∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1) ∧
      ∀ a y, σ.representation (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y) ∧
    (∀ (m : standardLeviPoints i ν J) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x)) ∧
    (∀ v, E v = 0 → ∀ ℓ x, L v ℓ x = 0) ∧
    ∃ S : Set (SmoothDual σ.representation),
      (∀ y : σ, y ≠ 0 → ∃ w ∈ S, ∃ m : standardLeviPoints i ν J,
        smoothDualPairing σ.representation w (σ.representation m y) ≠ 0) ∧
      ∀ w ∈ S, ∃ (K₁ : Subgroup (rationalPoints G)) (hK₁ : K₁ ∈ B),
        (∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
          smoothContragredient σ.representation m w = w) ∧
        (∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
          standardHalfModulus i ν J m = 1) ∧
        ∀ (v : V) (x : X), L v (averageTestFunctional hB ρ hρ σ E w hK₁) x =
          smoothDualPairing σ.representation w (σ.representation (φ x) (E v))

variable (σ : SmoothRep.{0, u, uW} ℂ (standardLeviPoints i ν J))
  (E : V →ₗ[ℂ] σ)

set_option hygiene false in
local notation "Dstd" => standardCasselmanPairingData hG hi hν hζ hB hA hmem

variable [WeaklyLocallyCompactSpace (standardCasselmanPairingData hG hi hν hζ hB hA hmem).M]
  (hj : ∀ a : rationalPoints A.toGrp,
    standardComponentHom hA a ∈ Subgroup.center (standardCasselmanPairingData hG hi hν hζ hB hA hmem).M)
  (hr : IsAdmissible (normalizedActionOfModulus ρ (Dstd).Nbar (Dstd).M (Dstd).hMNbar
    (standardRadicalModulus i ν J)))
  (hl : IsAdmissible ((Dstd).oppositeNormalizedAction ρ (standardRadicalModulus i ν J)))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- If the split component acts on `σ` by a unitary character, the coefficients of `σ` are their
own weak parts. -/
theorem weakPart_coefficient_of_unitary_scalar
    (ψ : rationalPoints A.toGrp →* ℂˣ) (hψ : ∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ a y, σ.representation (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    (w : SmoothDual σ.representation) (y : σ) :
    weakPart (standardComponentHom hA)
        (fun m => smoothDualPairing σ.representation w (σ.representation m y)) =
      fun m => smoothDualPairing σ.representation w (σ.representation m y) := by
  let ψ' : rationalPoints A.toGrp → ℂ := fun a => ((ψ a : ℂˣ) : ℂ)
  have hy : y ∈ jointGenEigenspace (σ.representation.comp (standardComponentHom hA)) ψ' := by
    rw [mem_jointGenEigenspace]
    intro a
    refine ⟨1, ?_⟩
    simp [ψ', hscalar]
  have h := weakPart_coefficient (standardComponentHom hA) σ.representation
    (smoothDualPairing σ.representation w) {ψ'} (fun _ => y)
    (fun χ hχ => by rw [Finset.mem_singleton.mp hχ]; exact hy)
  have hu : ψ' ∈ unitaryExponents (rationalPoints A.toGrp) := hψ
  simpa [Finset.filter_singleton, hu] using h

set_option maxHeartbeats 2000000 in
include hG hi hν hζ hmem in
/-- **The weak constant term of the compact-average test functional.** Under the hypotheses of
`coefficientConstantTerm_averageTestFunctional`, if moreover the split component acts on `σ` by a
unitary character `ψ`, the coefficient of the two unitary normalized Jacquet projections of `v`
and of `ℓ = w ∘ E ∘ e_{K₁}` is the coefficient `m ↦ w(σ(m) E(v))` of `σ`. -/
theorem unitaryCoefficientTensorConstantTerm_averageTestFunctional
    {K₁ : Subgroup (rationalPoints G)} (hK₁ : K₁ ∈ B) (w : SmoothDual σ.representation)
    (hρa : IsAdmissible ρ) (hσ : IsAdmissible σ.representation)
    (ψ : rationalPoints A.toGrp →* ℂˣ) (hψ : ∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ a y, σ.representation (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    {b : Coinvariants (smoothContragredient ρ) (Dstd).N →ₗ[ℂ] Coinvariants ρ (Dstd).Nbar →ₗ[ℂ] ℂ}
    (hb : (Dstd).IsStablePairing ρ hρ b)
    (hE : ∀ (m : standardLeviPoints i ν J) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x))
    (hsmall : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      smoothContragredient σ.representation m w = w)
    (hdelta : ∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
      standardHalfModulus i ν J m = 1)
    (v : V) :
    StablePairingData.unitaryCoefficientTensorConstantTerm (D := Dstd) (ρ := ρ)
        (standardRadicalModulus i ν J) (standardComponentHom hA) hj hr hl b
        (v ⊗ₜ[ℂ] averageTestFunctional hB ρ hρ σ E w hK₁) =
      fun m => smoothDualPairing σ.representation w (σ.representation m (E v)) := by
  have hAd : (Dstd).Admits ρ hρ :=
    standardCasselmanPairingData_admits hG hi hν hζ hB hA hmem ρ hρa
  have hfin : ∀ t, IsRightFinite (standardComponentHom hA).range
      ((Dstd).coefficientTensorConstantTerm ρ b (standardRadicalModulus i ν J) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x ℓ =>
      obtain ⟨Bρ, hBρ, hfBρ⟩ := hb.exists_admissible_coefficientConstantTerm hAd
        (standardRadicalModulus i ν J) isOpen_ker_standardRadicalModulus hρa
        (hasIwahoriContractionBasis_standard hi hζ hB hA hmem) ℓ x
      exact isRightFinite_of_mem_coefficientFunctionSpace hBρ _
        (standardComponentHom_range_central hA) hfBρ
    | add s t hs ht =>
      rw [map_add]
      exact hs.add ht
  have h1 := StablePairingData.weakPart_coefficientTensorConstantTerm_eq_unitary (D := Dstd)
    (standardRadicalModulus i ν J) (standardComponentHom hA) hj hr hl hAd hb hfin
    (v ⊗ₜ[ℂ] averageTestFunctional hB ρ hρ σ E w hK₁)
  have h2 : (Dstd).coefficientTensorConstantTerm ρ b (standardRadicalModulus i ν J)
      (v ⊗ₜ[ℂ] averageTestFunctional hB ρ hρ σ E w hK₁) =
        fun m => smoothDualPairing σ.representation w (σ.representation m (E v)) :=
    coefficientConstantTerm_averageTestFunctional hG hi hν hζ hB hA hmem ρ hρ σ E w hK₁ hρa hσ hb
      hE hsmall hdelta v
  rw [← h1, h2]
  exact weakPart_coefficient_of_unitary_scalar hA σ ψ hψ hscalar w (E v)

set_option maxHeartbeats 2000000 in
include hG hi hν hζ hmem in
/-- **Test functionals from a dual identity.** Let `E : V → σ` satisfy the hypotheses of
`unitaryCoefficientTensorConstantTerm_averageTestFunctional`, let `φ : X → M_J(F)` take the
value `1` at some point, and let `L(v, ℓ, x)` be a function that vanishes whenever `E(v) = 0`.
Let `S` be a set of smooth linear forms on `σ` such that for every `y ≠ 0` some `w ∈ S` and
`m ∈ M_J(F)` have `w(σ(m) y) ≠ 0`. Assume that for every `w ∈ S` some `K₁ ∈ B` satisfies the
invariance hypotheses and `L(v, ℓ_w, x) = w(σ(φ x) E(v))` for all `v` and `x`, where
`ℓ_w = w ∘ E ∘ e_{K₁}`.
If `L` does not vanish identically, some smooth linear form `ℓ` satisfies
`L(v, ℓ, x) = ` the coefficient of the unitary Jacquet projections of `v ⊗ ℓ` at `φ x`, for all
`v` and `x`, and `L(v, ℓ, x) ≠ 0` for some `v` and `x`. -/
theorem exists_averageTestFunctional_of_dualIdentity
    (hρa : IsAdmissible ρ) (hσ : IsAdmissible σ.representation)
    (ψ : rationalPoints A.toGrp →* ℂˣ) (hψ : ∀ a, ‖((ψ a : ℂˣ) : ℂ)‖ = 1)
    (hscalar : ∀ a y, σ.representation (standardComponentHom hA a) y = ((ψ a : ℂˣ) : ℂ) • y)
    {b : Coinvariants (smoothContragredient ρ) (Dstd).N →ₗ[ℂ] Coinvariants ρ (Dstd).Nbar →ₗ[ℂ] ℂ}
    (hb : (Dstd).IsStablePairing ρ hρ b)
    (hE : ∀ (m : standardLeviPoints i ν J) (u : rationalPoints G),
      u ∈ standardUnipotentPoints i ν J → ∀ x : V,
        E (ρ ((m : rationalPoints G) * u) x) =
          standardHalfModulus i ν J m • σ.representation m (E x))
    {X : Type*} (φ : X → standardLeviPoints i ν J) {x₀ : X} (hx₀ : φ x₀ = 1)
    (L : V → SmoothDual ρ → X → ℂ)
    (hLE : ∀ v, E v = 0 → ∀ ℓ x, L v ℓ x = 0)
    (S : Set (SmoothDual σ.representation))
    (hS : ∀ y : σ, y ≠ 0 → ∃ w ∈ S, ∃ m : standardLeviPoints i ν J,
      smoothDualPairing σ.representation w (σ.representation m y) ≠ 0)
    (hdual : ∀ w ∈ S, ∃ (K₁ : Subgroup (rationalPoints G))
      (hK₁ : K₁ ∈ B),
      (∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
        smoothContragredient σ.representation m w = w) ∧
      (∀ m : standardLeviPoints i ν J, (m : rationalPoints G) ∈ K₁ →
        standardHalfModulus i ν J m = 1) ∧
      ∀ (v : V) (x : X), L v (averageTestFunctional hB ρ hρ σ E w hK₁) x =
        smoothDualPairing σ.representation w (σ.representation (φ x) (E v)))
    (hne : ∃ (v : V) (ℓ : SmoothDual ρ) (x : X), L v ℓ x ≠ 0) :
    ∃ ℓ : SmoothDual ρ,
      (∀ (v : V) (x : X),
        StablePairingData.unitaryCoefficientTensorConstantTerm (D := Dstd) (ρ := ρ)
            (standardRadicalModulus i ν J) (standardComponentHom hA) hj hr hl b (v ⊗ₜ[ℂ] ℓ)
            (φ x) =
          L v ℓ x) ∧
      ∃ (v : V) (x : X), L v ℓ x ≠ 0 := by
  obtain ⟨v₀, ℓ₀, x₁, h₀⟩ := hne
  have hEv : E v₀ ≠ 0 := fun h => h₀ (hLE v₀ h ℓ₀ x₁)
  obtain ⟨w, hwS, m, hw⟩ := hS (E v₀) hEv
  obtain ⟨K₁, hK₁, hsmall, hdelta, hL⟩ := hdual w hwS
  refine ⟨averageTestFunctional hB ρ hρ σ E w hK₁, fun v x => ?_,
    ρ (m : rationalPoints G) v₀, x₀, ?_⟩
  · rw [hL v x, unitaryCoefficientTensorConstantTerm_averageTestFunctional hG hi hν hζ hB hA hmem
      ρ hρ σ E hj hr hl hK₁ w hρa hσ ψ hψ hscalar hb hE hsmall hdelta v]
  · have hEm := hE m 1 (standardUnipotentPoints i ν J).one_mem v₀
    rw [mul_one] at hEm
    rw [hL _ x₀, hx₀, map_one, Module.End.one_apply, hEm, map_smul, smul_eq_mul]
    exact mul_ne_zero (standardHalfModulus_ne_zero m) hw

set_option maxHeartbeats 2000000 in
include hG hi hν hζ hmem in
/-- **Test functionals from dual-identity data.** If `AverageTestDualIdentity hB hA ρ hρ φ L`
holds, `φ` takes the value `1`, `ρ` is admissible and `L` does not vanish identically, then for
every stable pairing `b` of the standard data some smooth linear form `ℓ` satisfies
`L(v, ℓ, x) = ` the coefficient of the unitary Jacquet projections of `v ⊗ ℓ` at `φ x`, for all
`v` and `x`, and `L(v, ℓ, x) ≠ 0` for some `v` and `x`. -/
theorem exists_averageTestFunctional_of_averageTestDualIdentity (hρa : IsAdmissible ρ)
    {b : Coinvariants (smoothContragredient ρ) (Dstd).N →ₗ[ℂ] Coinvariants ρ (Dstd).Nbar →ₗ[ℂ] ℂ}
    (hb : (Dstd).IsStablePairing ρ hρ b)
    {X : Type*} (φ : X → standardLeviPoints i ν J) {x₀ : X} (hx₀ : φ x₀ = 1)
    {L : V → SmoothDual ρ → X → ℂ} (hL : AverageTestDualIdentity hB hA ρ hρ φ L)
    (hne : ∃ (v : V) (ℓ : SmoothDual ρ) (x : X), L v ℓ x ≠ 0) :
    ∃ ℓ : SmoothDual ρ,
      (∀ (v : V) (x : X),
        StablePairingData.unitaryCoefficientTensorConstantTerm (D := Dstd) (ρ := ρ)
            (standardRadicalModulus i ν J) (standardComponentHom hA) hj hr hl b (v ⊗ₜ[ℂ] ℓ)
            (φ x) =
          L v ℓ x) ∧
      ∃ (v : V) (x : X), L v ℓ x ≠ 0 := by
  obtain ⟨σ, E, hσ, ⟨ψ, hψ, hscalar⟩, hE, hLE, S, hS, hdual⟩ := hL
  exact exists_averageTestFunctional_of_dualIdentity hG hi hν hζ hB hA hmem ρ hρ σ E hj hr hl
    hρa hσ ψ hψ hscalar hb hE φ hx₀ L hLE S hS hdual hne

end WeakPart

end Langlands.BruhatTits.SpecialCompact
