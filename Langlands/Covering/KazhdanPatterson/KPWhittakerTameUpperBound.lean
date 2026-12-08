import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRange

/-! # An upper bound for functionals with the simple-reflection properties -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

variable {r n : ℕ} {c : ℤ}

/-- If a non-identity permutation fixes a class of `ℤ^{r+1}/Λ` for the dot action, then some
translate of the class is fixed by a simple transposition. A fixed class is fixed by a
transposition `(j, w⁻¹ j)`, which is conjugate to a simple one (`Equiv.Perm.isConj_swap`). -/
theorem exists_simpleSwap_smul_eq_of_smul_eq {w : Equiv.Perm (Fin (r + 1))}
    {a : KPWhittakerLatticeQuotient (r + 1) n c} (hw : w • a = a) (hw1 : w ≠ 1) :
    ∃ (v : Equiv.Perm (Fin (r + 1))) (i : Fin r), simpleSwap i • (v • a) = v • a := by
  obtain ⟨m, rfl⟩ := kpWhittakerLatticeClass_surjective a
  have hfix := (kpWhittakerLatticeClass_fixed_iff w m).mp hw
  obtain ⟨j₀, hj₀⟩ : ∃ j, w.symm j ≠ j := by
    by_contra h
    have h' : ∀ j, w.symm j = j := fun j => by
      by_contra hj
      exact h ⟨j, hj⟩
    apply hw1
    apply Equiv.ext
    intro j
    have := congrArg w (h' j)
    simp only [Equiv.apply_symm_apply] at this
    rw [Equiv.Perm.one_apply]
    exact this.symm
  set j₁ := w.symm j₀ with hj₁def
  have hne : j₀ ≠ j₁ := fun h => hj₀ h.symm
  -- the transposition fixes the class
  have ht : Equiv.swap j₀ j₁ • kpWhittakerLatticeClass (r + 1) n c m =
      kpWhittakerLatticeClass (r + 1) n c m := by
    rw [kpWhittakerLatticeClass_fixed_iff]
    intro j
    have h0 := hfix j₀
    simp only [kpDotAction, Equiv.symm_swap] at h0 ⊢
    rw [← hj₁def] at h0
    by_cases hj : j = j₀
    · subst hj
      rw [Equiv.swap_apply_left]
      exact h0
    · by_cases hj' : j = j₁
      · subst hj'
        rw [Equiv.swap_apply_right]
        have : m j₀ - kpWhittakerRho (r + 1) j₀ + kpWhittakerRho (r + 1) j₁ - m j₁ =
            -(m j₁ - kpWhittakerRho (r + 1) j₁ + kpWhittakerRho (r + 1) j₀ - m j₀) := by ring
        rw [this]
        exact dvd_neg.mpr h0
      · rw [Equiv.swap_apply_of_ne_of_ne hj hj']
        simp
  -- a simple transposition
  have hr : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    exact hne (Fin.ext (by omega))
  let i : Fin r := ⟨0, hr⟩
  have hi : (i.castSucc : Fin (r + 1)) ≠ i.succ := simpleSwap_castSucc_ne_succ i
  obtain ⟨v, hv⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hne hi)
  refine ⟨v, i, ?_⟩
  have hs : simpleSwap i = v * Equiv.swap j₀ j₁ * v⁻¹ := hv.symm
  rw [hs, mul_smul, mul_smul, inv_smul_smul, ht]

/-- A set of classes stable under the simple transpositions is stable under every permutation
(`Equiv.Perm.mclosure_swap_castSucc_succ`). -/
theorem smul_mem_of_forall_simpleSwap {Z : Set (KPWhittakerLatticeQuotient (r + 1) n c)}
    (hZ : ∀ (i : Fin r) (a), a ∈ Z → simpleSwap i • a ∈ Z) (w : Equiv.Perm (Fin (r + 1))) :
    ∀ a ∈ Z, w • a ∈ Z := by
  have hw : w ∈ Submonoid.closure (Set.range fun i : Fin r => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun a ha => hZ i a ha
  | one => exact fun a ha => by rwa [one_smul]
  | mul x y _ _ hx hy => exact fun a ha => by rw [mul_smul]; exact hx _ (hy a ha)

end Combinatorics

section Bound

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

instance (c : ℤ) : Finite (KPWhittakerFreeOrbits (r + 1) n c) := by
  unfold KPWhittakerFreeOrbits
  infer_instance

/-- The two properties of a space `R` of functionals on the inducing space with respect to the
simple transposition `s_i`, shared by the range of the transpose of a simple intertwiner at an
exceptional character: every `ℓ ∈ R` vanishes on the delta vectors of `s_i`-fixed classes, and for
a class moved by `s_i`, `ℓ` vanishes on the delta vectors of the class exactly when it vanishes on
those of its image. -/
def KPTameSimpleRangeProperty (c : ℤ) (i : Fin r)
    (R : letI := D.topology; Submodule ℂ (Module.Dual ℂ P.torusRepresentation.obj.obj)) : Prop :=
  (∀ x : T̃, simpleSwap i • kpTameClass σ c x = kpTameClass σ c x →
      ∀ ℓ ∈ R, ℓ (P.torusDelta hn x) = 0) ∧
    ∀ x x' : T̃, simpleSwap i • kpTameClass σ c x ≠ kpTameClass σ c x →
      kpTameClass σ c x' = simpleSwap i • kpTameClass σ c x →
      ∀ ℓ ∈ R, ℓ (P.torusDelta hn x) = 0 ↔ ℓ (P.torusDelta hn x') = 0

omit [NeZero n] in
/-- The properties pass to smaller spaces. -/
theorem KPTameSimpleRangeProperty.mono {c : ℤ} {i : Fin r}
    {R R' : letI := D.topology; Submodule ℂ (Module.Dual ℂ P.torusRepresentation.obj.obj)}
    (h : KPTameSimpleRangeProperty hn P c i R') (hle : R ≤ R') :
    KPTameSimpleRangeProperty hn P c i R :=
  ⟨fun x hx ℓ hℓ => h.1 x hx ℓ (hle hℓ), fun x x' hx hx' ℓ hℓ => h.2 x x' hx hx' ℓ (hle hℓ)⟩

set_option maxHeartbeats 4000000 in
/-- **The upper bound.** Let the inducing subgroup of `P` be the tame subgroup, and let `R` be a
space of functionals on the inducing space with `KPTameSimpleRangeProperty` for every simple
transposition. Then `dim R ≤ kpFreeDotOrbitImageCount (r + 1) n c`: evaluation at one delta vector
in each free orbit is injective on `R`, since zeros propagate along the orbit and every non-free
orbit contains a class fixed by a simple transposition. -/
theorem finrank_le_kpFreeDotOrbitImageCount (c : ℤ) (hT : P.subgroup = kpTameInducingSubgroup σ c)
    (R : letI := D.topology; Submodule ℂ (Module.Dual ℂ P.torusRepresentation.obj.obj))
    (hR : ∀ i : Fin r, KPTameSimpleRangeProperty hn P c i R) :
    letI := D.topology
    Module.finrank ℂ R ≤ kpFreeDotOrbitImageCount (r + 1) n c := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have h1 := fun i => (hR i).1
  have h2 := fun i => (hR i).2
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj :=
    P.finiteDimensional_torusRepresentation hn
  let X := KPWhittakerLatticeQuotient (r + 1) n c
  let O := KPWhittakerFreeOrbits (r + 1) n c
  let : Fintype O := Fintype.ofFinite O
  choose x hx using fun o : O => kpTameClass_surjective (σ := σ) c o.val.out
  let Φ : R →ₗ[ℂ] (O → ℂ) :=
    { toFun := fun ℓ o => (ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj)
        (P.torusDelta hn (x o))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ℓ hℓ
    have hΦ : ∀ o, (ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj) (P.torusDelta hn (x o)) = 0 :=
      fun o => congrFun (LinearMap.mem_ker.mp hℓ) o
    let Z : Set X := {a | ∀ y : T̃, kpTameClass σ c y = a →
      (ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj) (P.torusDelta hn y) = 0}
    have hZ : ∀ (i : Fin r) (a), a ∈ Z → simpleSwap i • a ∈ Z := by
      intro i a ha y hy
      by_cases hfix : simpleSwap i • a = a
      · exact ha y (hy.trans hfix)
      · obtain ⟨y₀, hy₀⟩ := kpTameClass_surjective (σ := σ) c a
        have h := h2 i y₀ y (by rw [hy₀]; exact hfix) (by rw [hy, hy₀]) ℓ ℓ.property
        exact h.mp (ha y₀ hy₀)
    have hall : ∀ a : X, a ∈ Z := by
      intro a
      by_cases hfree : ∃ b ∈ MulAction.orbit (Equiv.Perm (Fin (r + 1))) a,
          ∀ w : Equiv.Perm (Fin (r + 1)), w • b = b → w = 1
      · let o : O := ⟨Quotient.mk'' a, by
          obtain ⟨b, hb, hb1⟩ := hfree
          exact ⟨b, by rw [MulAction.orbitRel.Quotient.orbit_mk]; exact hb, hb1⟩⟩
        have hout : o.val.out ∈ Z := by
          intro y hy
          have hc : kpTameClass σ c (x o) = kpTameClass σ c y := (hx o).trans hy.symm
          rw [kpTameClass_eq_iff, ← hT] at hc
          have hmem : y * (x o)⁻¹ ∈ P.subgroup := (P.subgroup_normal).mem_comm hc
          have hd := P.torusDelta_mul_left hn hmem (x o)
          rw [inv_mul_cancel_right] at hd
          rw [hd, map_smul, hΦ o, smul_zero]
        have hmk : Quotient.mk'' o.val.out = (Quotient.mk'' a :
            MulAction.orbitRel.Quotient (Equiv.Perm (Fin (r + 1))) X) := Quotient.out_eq' _
        obtain ⟨w, hw⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp hmk)
        have h := smul_mem_of_forall_simpleSwap hZ w⁻¹ _ hout
        rw [← hw, inv_smul_smul] at h
        exact h
      · obtain ⟨w, hw, hw1⟩ : ∃ w : Equiv.Perm (Fin (r + 1)), w • a = a ∧ w ≠ 1 := by
          by_contra hno
          exact hfree ⟨a, MulAction.mem_orbit_self a, fun w hw => by
            by_contra hw1
            exact hno ⟨w, hw, hw1⟩⟩
        obtain ⟨v, i, hvi⟩ := exists_simpleSwap_smul_eq_of_smul_eq hw hw1
        have hva : v • a ∈ Z := fun y hy => h1 i y (by rw [hy]; exact hvi) ℓ ℓ.property
        have h := smul_mem_of_forall_simpleSwap hZ v⁻¹ _ hva
        rwa [inv_smul_smul] at h
    apply Subtype.ext
    exact P.eq_zero_of_forall_torusDelta hn _ fun y => hall _ y rfl
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [kpFreeDotOrbitImageCount_eq_card_freeOrbits, Nat.card_eq_fintype_card]
  exact h

end Bound

section SimpleRange

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
  (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 4000000 in
include hH in
/-- The range of the transpose of a convergent simple intertwiner at an exceptional character
has `KPTameSimpleRangeProperty` for its simple transposition
(`kpWhittakerTranspose_simple_range_torusDelta_eq_zero_of_fixed` and
`kpWhittakerTranspose_simple_range_torusDelta_eq_zero_iff`). -/
theorem kpWhittakerTranspose_simple_range_kpTameSimpleRangeProperty [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      KPTameSimpleRangeProperty hn P c i (LinearMap.range (kpWhittakerTranspose hn ψ I μ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  exact ⟨fun x hx => kpWhittakerTranspose_simple_range_torusDelta_eq_zero_of_fixed hn P i hg hζ hH ψ
      μF hμF hnull I hI c hA hσ hn1 hP hJ hψ0 hy hψy hT x hx μ,
    fun x x' hx hx' => kpWhittakerTranspose_simple_range_torusDelta_eq_zero_iff hn P i hg hζ hH ψ
      μF hμF hnull I hI c hA hσ hn1 hP hJ hψ0 hy hψy hT x x' hx hx' μ⟩

end SimpleRange

end Langlands.KazhdanPatterson
