import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitSimpleAlgebraGammaReductionStatement
import Langlands.Algebra.BrauerDivisionUniqueness
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Topology.LocallyProfiniteProof
import Langlands.LocalField.Normalization.Proof

/-! # Proof of the reduction of non-split gamma factors to three premises

`nonsplitSimpleAlgebraGammaReduction` proves `NonsplitSimpleAlgebraGammaReductionStatement`.
Under the three premises, `zetaData_of_premises` shows by strong induction on the degree `n`
that every irreducible admissible representation of the unit group of a non-split central
simple algebra of degree `n` has zeta data: an absolutely cuspidal representation is covered by
the first premise; otherwise the third premise embeds it into a representation induced from the
two corners of an idempotent, which are non-split of smaller degree
(`exists_corner_degree`), the second premise gives zeta data for the induced representation,
and zeta data pass to subrepresentations (`HasSimpleZetaData.mono`,
`biSmoothMatrixCoefficients_le_of_injective`). Uniqueness of rational continuation turns zeta
data into gamma factors (`isSimpleGammaFactor_of_forall_exists`). -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

namespace Reduction

universe u

section CornerDegree

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- A corner at an idempotent `e ≠ 1` has smaller dimension than the algebra. -/
theorem finrank_corner_lt {e : A} (he : IsIdempotentElem e) (he1 : e ≠ 1) :
    Module.finrank K he.Corner < Module.finrank K A := by
  have hinj := Langlands.Brauer.cornerInclusion_injective (K := K) he
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => he1 ?_
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  obtain ⟨x, hx⟩ := hsurj 1
  have hmem := ((Subsemigroup.mem_corner_iff he).mp x.2).1
  rw [Langlands.Brauer.cornerInclusion_apply] at hx
  rw [hx, mul_one] at hmem
  exact hmem

variable [IsSimpleRing A]

/-- If a finite-dimensional simple `K`-algebra has dimension `n²` and is not
isomorphic to `M_n(K)`, a nontrivial idempotent corner has dimension `n'²` for
some `n' < n` and is not isomorphic to `M_{n'}(K)`. -/
theorem exists_corner_degree {n : ℕ} (hn : Module.finrank K A = n ^ 2)
    (hsplit : IsEmpty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K)) {e : A} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ n' : ℕ, Module.finrank K he.Corner = n' ^ 2 ∧ n' < n ∧
      IsEmpty (he.Corner ≃ₐ[K] Matrix (Fin n') (Fin n') K) := by
  classical
  obtain ⟨N, m, hN, hm, D, _, _, ⟨φB⟩, ⟨φC⟩⟩ :=
    Langlands.Brauer.exists_matrix_divisionRing_corner (K := K) he he0
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN.out
  let diag : D →ₗ[K] Matrix (Fin N) (Fin N) D :=
    { toFun := fun x => Matrix.diagonal fun _ => x
      map_add' := fun x y => by simp [Matrix.diagonal_add]
      map_smul' := fun c x => by
        ext i j
        by_cases hij : i = j <;> simp [hij] }
  have hdiag : Function.Injective diag := by
    intro x y hxy
    have := congrFun (congrFun hxy ⟨0, hNpos⟩) ⟨0, hNpos⟩
    simpa [diag] using this
  have hDfin : FiniteDimensional K D :=
    Module.Finite.of_injective (φB.symm.toLinearMap.comp diag) (φB.symm.injective.comp hdiag)
  set d := Module.finrank K D with hd_def
  have hB : n ^ 2 = N ^ 2 * d := by
    rw [← hn, φB.toLinearEquiv.finrank_eq, Module.finrank_matrix]
    simp only [Fintype.card_fin, hd_def]
    ring
  have hC : Module.finrank K he.Corner = m ^ 2 * d := by
    rw [φC.toLinearEquiv.finrank_eq, Module.finrank_matrix]
    simp only [Fintype.card_fin, hd_def]
    ring
  have hNn : N ∣ n := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨d, hB⟩
  obtain ⟨k, rfl⟩ := hNn
  have hd : d = k ^ 2 := by
    have h2 : N ^ 2 * k ^ 2 = N ^ 2 * d := by rw [← hB]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h2).symm
  have hdpos : 0 < d := Module.finrank_pos
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hd] at hdpos
  refine ⟨m * k, by rw [hC, hd]; ring, ?_, ?_⟩
  · have hlt := finrank_corner_lt (K := K) he he1
    rw [hC, hn, hd] at hlt
    have hlt' : (m * k) ^ 2 < (N * k) ^ 2 := by
      calc (m * k) ^ 2 = m ^ 2 * k ^ 2 := by ring
        _ < (N * k) ^ 2 := hlt
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlt'
  · refine ⟨fun ψ => ?_⟩
    obtain ⟨χ⟩ := Langlands.Brauer.nonempty_algEquiv_of_matrix_division (K := K) hm.out
      (mul_ne_zero hm.out hk0) (φC.symm.trans ψ)
    have hd1 : d = 1 := by
      rw [hd_def, χ.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hk1 : k = 1 := by
      rw [hd] at hd1
      simpa using hd1
    subst hk1
    exact hsplit.false ((φB.trans χ.mapMatrix).trans
      (Matrix.reindexAlgEquiv K K (finCongr (mul_one N).symm)))

end CornerDegree

section Representations

variable {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Schur's lemma: a central element acts by a scalar on an irreducible admissible
representation. -/
theorem exists_eq_smul_one_of_central (σ : Representation ℂ G V) (ha : IsAdmissible σ)
    (hi : σ.IsIrreducible) (z : G) (hz : ∀ g : G, z * g = g * z) :
    ∃ c : ℂ, σ z = c • 1 := by
  let f : σ.IntertwiningMap σ :=
    { toLinearMap := σ z
      isIntertwining' := fun g => by
        ext v
        change σ z (σ g v) = σ g (σ z v)
        rw [← Module.End.mul_apply, ← map_mul, hz g, map_mul, Module.End.mul_apply] }
  obtain ⟨c, hc, -⟩ := admissibleSchur_scalarEndomorphism σ ha hi f
  refine ⟨c, ?_⟩
  ext v
  have h := congrArg (fun φ : σ.IntertwiningMap σ => φ.toLinearMap v) hc
  simpa [f] using h

/-- Along an injective intertwining map into a smooth representation, the coefficients of a
smooth representation are coefficients of the target, when compact open subgroups are cofinal
among the open subgroups. -/
theorem biSmoothMatrixCoefficients_le_of_injective [IsTopologicalGroup G]
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (hπ : IsSmooth π) (hρ : IsSmooth ρ)
    (T : π.IntertwiningMap ρ) (hT : Function.Injective T.toLinearMap) :
    biSmoothMatrixCoefficients π ≤ biSmoothMatrixCoefficients ρ := by
  apply Submodule.span_le.mpr
  rintro f ⟨ℓ, v, rfl⟩
  obtain ⟨m, hm⟩ := contragredientMap_surjective_of_injective_of_compact_cofinal hcof hπ hρ T hT ℓ
  refine Submodule.subset_span ⟨m, ⟨T.toLinearMap v.val, hρ _⟩, ?_⟩
  funext g
  have hext := congrArg (fun φ : SmoothDual π => φ.val (π g v.val)) hm
  change m.val (T.toLinearMap (π g v.val)) = ℓ.val (π g v.val) at hext
  change m.val (ρ g (T.toLinearMap v.val)) = ℓ.val (π g v.val)
  rw [← hext]
  congr 1
  exact (LinearMap.congr_fun (T.isIntertwining' g) v.val).symm

end Representations

section ZetaData

open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.Automorphic.DivisionHeckeClass

variable {F : Type*} [Field F] [TopologicalSpace F] {B : Type*} [Ring B] [Algebra F B]
  [TopologicalSpace B] [MeasurableSpace B] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [MeasurableSpace B] in
theorem simpleCoefficients_subset {π : Representation ℂ Bˣ V} {ρ : Representation ℂ Bˣ W}
    (h : biSmoothMatrixCoefficients π ≤ biSmoothMatrixCoefficients ρ) :
    simpleCoefficients π ⊆ simpleCoefficients ρ :=
  fun _ hf => ⟨h hf.1, hf.2⟩

/-- Zeta data pass to every representation whose coefficients are among those of a
representation with zeta data. -/
theorem HasSimpleZetaData.mono {q : ℕ} {absF : F → ℝ} {n : ℕ} {ψ : UnitaryAdditiveCharacter F}
    {π : Representation ℂ Bˣ V} {ρ : Representation ℂ Bˣ W}
    (h : simpleCoefficients π ⊆ simpleCoefficients ρ)
    (hρ : HasSimpleZetaData q absF n ψ ρ) : HasSimpleZetaData q absF n ψ π := by
  obtain ⟨gam, hgam, meas, hmeas, H⟩ := hρ
  exact ⟨gam, hgam, meas, hmeas, fun Φ f hf => H Φ f (h hf)⟩

/-- Convergence, continuation and the functional equation for some continuations give the
functional equation for all continuations, by uniqueness of rational continuation. -/
theorem isSimpleGammaFactor_of_forall_exists {q : ℕ} (hq : 1 < q) {absF : F → ℝ} {n : ℕ}
    {ψ : UnitaryAdditiveCharacter F} {meas : Measure B} {C : Set (B → ℂ)} {gam : RatFunc ℂ}
    (H : ∀ Φ : SchwartzBruhat B, ∀ f ∈ C, ∃ R R' : RatFunc ℂ,
      HasShiftedSimpleZetaValue q absF n meas (Φ : B → ℂ) f R ∧
      HasShiftedSimpleZetaValue q absF n meas (simpleFourier ψ n meas (Φ : B → ℂ))
        (fun x => f (Ring.inverse x)) R' ∧
      GammaFunctionalEquation q 1 0 gam R R') :
    IsSimpleGammaFactor q absF n ψ meas C gam := by
  intro Φ f hf R R' hR hR'
  obtain ⟨R₀, R₀', h₀, h₀', hgfe⟩ := H Φ f hf
  obtain rfl : R = R₀ := HasRationalContinuation.unique hq hR.2 h₀.2
  obtain rfl : R' = R₀' := HasRationalContinuation.unique hq hR'.2 h₀'.2
  exact hgfe

end ZetaData

section UnitsTopology

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
  [TopologicalSpace B] [IsModuleTopology F B]

include F in
/-- Compact open subgroups are cofinal among the open subgroups of `Bˣ`. -/
theorem exists_isCompact_openSubgroup_le (K : OpenSubgroup Bˣ) :
    ∃ L : OpenSubgroup Bˣ, IsCompact (L : Set Bˣ) ∧ L ≤ K := by
  have : IsTopologicalGroup Bˣ := isTopologicalGroup_units F
  have : T2Space F := LocalFieldTopology.t2Space F
  have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have : T2Space B := Langlands.HarmonicAnalysis.t2Space_of_finiteDimensional F B
  have : LocallyCompactSpace B :=
    Langlands.HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F B
  have : TotallyDisconnectedSpace B :=
    (Langlands.HarmonicAnalysis.finiteDimensionalCoordinates F B).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  have : T2Space Bˣ := hval.isEmbedding.t2Space
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : TotallyDisconnectedSpace Bˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨H, hHc, hHK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Bˣ).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 K (K.isOpen.mem_nhds K.one_mem)
  exact ⟨H, hHc, hHK⟩

end UnitsTopology

section Main

open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

/-- Under the three premises, every irreducible admissible representation of the unit group of
a non-split central simple algebra over a finite extension of `ℚ_p` has zeta data. The proof is
by strong induction on the degree. -/
theorem zetaData_of_premises (hA : NonsplitAbsolutelyCuspidalZetaDataStatement)
    (hB : IdempotentInductionZetaDataStatement) (hC : IdempotentParabolicSubrepresentationStatement)
    (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData) :
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
        Langlands.IsAdmissible π → π.IsIrreducible →
        HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n ψ π := by
  let : TopologicalSpace F.Carrier := TF.topology
  let : ValuativeRel F.Carrier := TF.valuativeRel
  have : IsNonarchimedeanLocalField F.Carrier := TF.localField
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B _ _ _ hcen hsimp hdim hsplit
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  intro ψ V _ _ π hadm hirr
  by_cases hcusp : IsAbsolutelyCuspidal F.Carrier π
  · exact hA p F TF n B hcen hsimp hdim hsplit ψ V π hadm hirr hcusp
  simp only [IsAbsolutelyCuspidal, not_forall] at hcusp
  obtain ⟨e, he, he0, he1, hrel⟩ := hcusp
  obtain ⟨V', _, _, σ', V'', _, _, σ'', hσ'a, hσ'i, hσ''a, hσ''i, T, hT⟩ :=
    hC p F TF B hcen hsimp V π hadm hirr e he he0 he1 hrel
  have hf0 : 1 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm he1)
  have hf1 : 1 - e ≠ 1 := fun h => he0 (by simpa using h)
  obtain ⟨n', hn', hn'lt, hsplit'⟩ := exists_corner_degree hdim hsplit he he0 he1
  obtain ⟨n'', hn'', hn''lt, hsplit''⟩ := exists_corner_degree hdim hsplit he.one_sub hf0 hf1
  have hcen' : Algebra.IsCentral F.Carrier he.Corner := Langlands.Brauer.isCentral_corner he he0
  have hsimp' : IsSimpleRing he.Corner := Langlands.Brauer.isSimpleRing_corner F.Carrier he he0
  have hcen'' : Algebra.IsCentral F.Carrier he.one_sub.Corner :=
    Langlands.Brauer.isCentral_corner he.one_sub hf0
  have hsimp'' : IsSimpleRing he.one_sub.Corner :=
    Langlands.Brauer.isSimpleRing_corner F.Carrier he.one_sub hf0
  let : TopologicalSpace he.Corner := moduleTopology F.Carrier he.Corner
  let : TopologicalSpace he.one_sub.Corner := moduleTopology F.Carrier he.one_sub.Corner
  have hd' := ih n' hn'lt he.Corner hcen' hsimp' hn' hsplit' ψ V' σ' hσ'a hσ'i
  have hd'' := ih n'' hn''lt he.one_sub.Corner hcen'' hsimp'' hn'' hsplit'' ψ V'' σ'' hσ''a hσ''i
  have hs' : ∀ a : F.Carrierˣ, ∃ c : ℂ,
      σ' (Units.map (algebraMap F.Carrier he.Corner).toMonoidHom a) = c • 1 := fun a =>
    exists_eq_smul_one_of_central σ' hσ'a hσ'i _ fun g =>
      Units.ext (Algebra.commutes (a : F.Carrier) (g : he.Corner))
  have hs'' : ∀ a : F.Carrierˣ, ∃ c : ℂ,
      σ'' (Units.map (algebraMap F.Carrier he.one_sub.Corner).toMonoidHom a) = c • 1 := fun a =>
    exists_eq_smul_one_of_central σ'' hσ''a hσ''i _ fun g =>
      Units.ext (Algebra.commutes (a : F.Carrier) (g : he.one_sub.Corner))
  have hind := hB p F TF n B hcen hsimp hdim e he he0 he1 n' n'' hn' hn'' ψ V' σ' V'' σ''
    hσ'a hσ''a hs' hs'' hd' hd''
  have := isTopologicalGroup_units F.Carrier (B := B)
  refine HasSimpleZetaData.mono (simpleCoefficients_subset ?_) hind
  exact biSmoothMatrixCoefficients_le_of_injective
    (exists_isCompact_openSubgroup_le F.Carrier) π _ hadm.1
    (Induction.smoothInduced_smooth _ _) T hT

/-- **Proof of the reduction.** The zeta data of `zetaData_of_premises` give gamma factors, by
uniqueness of rational continuation. -/
theorem nonsplitSimpleAlgebraGammaReduction : NonsplitSimpleAlgebraGammaReductionStatement := by
  intro hA hB hC p _ F TF
  let : TopologicalSpace F.Carrier := TF.topology
  intro n B _ _ _ hcen hsimp hdim hsplit
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  intro ψ V _ _ π hadm hirr
  obtain ⟨gam, hgam, meas, hmeas, H⟩ :=
    zetaData_of_premises hA hB hC p F TF n B hcen hsimp hdim hsplit ψ V π hadm hirr
  exact ⟨gam, hgam, meas, hmeas, isSimpleGammaFactor_of_forall_exists
    (Langlands.PadicField.TopologicalData.residueCardinality_gt_one TF) H⟩

end Main
end Reduction

end Langlands.GodementJacquet.SimpleAlgebra
