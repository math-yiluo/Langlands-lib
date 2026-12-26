import Langlands.LocalFactor.ArchimedeanPresentation
import Langlands.LocalFactor.ComplexCharacterExistence
import Langlands.Weil.CommutingSemisimplicityProof
import Langlands.Weil.RealAbelianizationProof
import Langlands.Weil.Representation.SubquotientContinuity
import Langlands.Weil.Representation.TwistProperties
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Langlands.Endoscopy.Parameter.TwistPairs

/-!
# Existence of archimedean Weil block presentations

Every continuous finite-dimensional complex representation of `ComplexWeil`, or of
`RealWeil`, on which the complex Weil group acts by semisimple endomorphisms has a
presentation by the published character and real-induction blocks, with an actual
invertible linear intertwiner from the sum model.
-/

noncomputable section

universe uG uV

namespace Langlands.FiniteRepresentation

variable {G : Type uG} [Group G]

/-- The image of the action has compact closure in the usual topology of the
finite-dimensional complex endomorphism space. -/
def HasRelativelyCompactImage (A : FiniteRepresentation ℂ G) : Prop :=
  letI : TopologicalSpace (Module.End ℂ A) := moduleTopology ℂ (Module.End ℂ A)
  IsCompact (closure (Set.range A.representation))

end Langlands.FiniteRepresentation

namespace Langlands.LocalFactor.Archimedean

open Langlands.Weil.Archimedean

/-! ## Semisimplicity criteria -/

section Semisimplicity

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Polynomial in
/-- A non-semisimple operator has a Jordan pair: `T w = μ w` and `T v = μ v + w`
with `w ≠ 0`. -/
theorem exists_jordanPair_of_not_isSemisimple (T : Module.End ℂ V) (hT : ¬ T.IsSemisimple) :
    ∃ (μ : ℂ) (v w : V), w ≠ 0 ∧ T w = μ • w ∧ T v = μ • v + w := by
  have hsq : ¬ Squarefree (minpoly ℂ T) := fun h =>
    hT (Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval ℂ T))
  simp only [Squarefree, not_forall] at hsq
  obtain ⟨q, hqq, hqu⟩ := hsq
  have hdeg : q.degree ≠ 0 := fun h => hqu (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root q hdeg
  obtain ⟨r, hr⟩ : (X - C μ) * (X - C μ) ∣ minpoly ℂ T :=
    (mul_dvd_mul (dvd_iff_isRoot.mpr hμ) (dvd_iff_isRoot.mpr hμ)).trans hqq
  have hmin0 : minpoly ℂ T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  have hms : minpoly ℂ T = (X - C μ) * ((X - C μ) * r) := by rw [hr, mul_assoc]
  have hs0 : (X - C μ) * r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hms
    exact hmin0 hms
  have key : ∀ (p : ℂ[X]) (y : V),
      aeval T ((X - C μ) * p) y = T (aeval T p y) - μ • aeval T p y := by
    intro p y
    rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply]
  have hne : aeval T ((X - C μ) * r) ≠ 0 := by
    intro h
    have hd := minpoly.dvd ℂ T h
    have hle := natDegree_le_of_dvd hd hs0
    rw [hms, natDegree_mul (X_sub_C_ne_zero μ) hs0, natDegree_X_sub_C] at hle
    omega
  obtain ⟨y, hy⟩ : ∃ y, aeval T ((X - C μ) * r) y ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  refine ⟨μ, aeval T r y, aeval T ((X - C μ) * r) y, hy, ?_, ?_⟩
  · have h0 : aeval T ((X - C μ) * ((X - C μ) * r)) y = 0 := by
      rw [← hms, minpoly.aeval, LinearMap.zero_apply]
    rw [key] at h0
    exact sub_eq_zero.mp h0
  · rw [key]
    abel

/-- An operator `ρ g` is semisimple when all matrix coefficients of the whole
representation are bounded. -/
theorem isSemisimple_of_bounded {G : Type uG} [Group G] (ρ : Representation ℂ G V)
    (hb : ∀ (x : V) (φ : V →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ h : G, ‖φ (ρ h x)‖ ≤ C) (g : G) :
    Module.End.IsSemisimple (ρ g) := by
  by_contra hT
  obtain ⟨μ, v, w, hw0, hw, hv⟩ := exists_jordanPair_of_not_isSemisimple (ρ g) hT
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ V, ψ w ≠ 0 := by
    by_contra! h
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ w).mp h)
  set φ : V →ₗ[ℂ] ℂ := (ψ w)⁻¹ • ψ with hφdef
  have hφ : φ w = 1 := by
    simp [hφdef, hψ]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hw0
    have h := congrArg (ρ g⁻¹) hw
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, zero_smul, map_zero,
      Module.End.one_apply] at h
  have hpow : ∀ n : ℕ, ρ (g ^ n) w = μ ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hw, map_smul, ih, smul_smul, pow_succ']
  have hinv : ρ g⁻¹ w = μ⁻¹ • w := by
    have h := congrArg (ρ g⁻¹) hw
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_smul] at h
    calc ρ g⁻¹ w = μ⁻¹ • (μ • ρ g⁻¹ w) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • w := by rw [← h]
  have hpowinv : ∀ n : ℕ, ρ (g⁻¹ ^ n) w = μ⁻¹ ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hinv, map_smul, ih, smul_smul, pow_succ']
  obtain ⟨C, hC⟩ := hb w φ
  have hle : ∀ n : ℕ, ‖μ‖ ^ n ≤ C := by
    intro n
    have h := hC (g ^ n)
    rwa [hpow, map_smul, hφ, smul_eq_mul, mul_one, norm_pow] at h
  have hle' : ∀ n : ℕ, ‖μ‖⁻¹ ^ n ≤ C := by
    intro n
    have h := hC (g⁻¹ ^ n)
    rwa [hpowinv, map_smul, hφ, smul_eq_mul, mul_one, norm_pow, norm_inv] at h
  have hnorm : ‖μ‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 < ‖μ‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hμ0)).mpr hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
      exact absurd (hle' n) (not_le.mpr hn)
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt
      exact absurd (hle n) (not_le.mpr hn)
  have hpowv : ∀ n : ℕ, μ • ρ (g ^ n) v = μ ^ n • (μ • v + (n : ℂ) • w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hv, map_add, map_smul, smul_add,
        smul_comm μ μ, ih, hpow, Nat.cast_succ]
      module
  obtain ⟨C', hC'⟩ := hb v φ
  obtain ⟨n, hn⟩ := exists_nat_gt (C' + ‖φ v‖)
  have h1 : ‖φ (ρ (g ^ n) v)‖ = ‖μ * φ v + n‖ := by
    have h := congrArg φ (hpowv n)
    rw [map_smul, map_smul, map_add, map_smul, map_smul, hφ, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one] at h
    have h' := congrArg norm h
    rwa [norm_mul, norm_mul, norm_pow, hnorm, one_mul, one_pow, one_mul] at h'
  have h2 : (n : ℝ) ≤ ‖μ * φ v + n‖ + ‖φ v‖ := by
    have hn' : ‖((n : ℂ))‖ = n := Complex.norm_natCast n
    calc (n : ℝ) = ‖(μ * φ v + n) - μ * φ v‖ := by rw [add_sub_cancel_left, hn']
      _ ≤ ‖μ * φ v + n‖ + ‖μ * φ v‖ := norm_sub_le _ _
      _ = ‖μ * φ v + n‖ + ‖φ v‖ := by rw [norm_mul, hnorm, one_mul]
  have h3 := hC' (g ^ n)
  rw [h1] at h3
  linarith

end Semisimplicity

/-- Relatively compact image gives bounded matrix coefficients. -/
theorem bounded_of_hasRelativelyCompactImage {G : Type uG} [Group G]
    {A : FiniteRepresentation ℂ G} (hA : A.HasRelativelyCompactImage) (x : A)
    (φ : A →ₗ[ℂ] ℂ) : ∃ C : ℝ, ∀ h : G, ‖φ (A.representation h x)‖ ≤ C := by
  let : TopologicalSpace (Module.End ℂ A) := moduleTopology ℂ (Module.End ℂ A)
  let L : Module.End ℂ A →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ x
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  obtain ⟨C, hC⟩ := (hA : IsCompact (closure (Set.range A.representation))).exists_bound_of_continuousOn
    hL.continuousOn
  exact ⟨C, fun h => hC _ (subset_closure ⟨h, rfl⟩)⟩

/-- Every operator of a representation with relatively compact image is semisimple. -/
theorem isSemisimple_of_hasRelativelyCompactImage {G : Type uG} [Group G]
    {A : FiniteRepresentation ℂ G} (hA : A.HasRelativelyCompactImage) (g : G) :
    Module.End.IsSemisimple (A.representation g) :=
  isSemisimple_of_bounded A.representation (bounded_of_hasRelativelyCompactImage hA) g

/-- Scalar twisting preserves semisimplicity of each operator. -/
theorem isSemisimple_twist {G : Type uG} [Group G] {A : FiniteRepresentation ℂ G}
    (χ : G →* ℂˣ) {g : G} (h : Module.End.IsSemisimple (A.representation g)) :
    Module.End.IsSemisimple ((FiniteRepresentation.twist χ A).representation g) :=
  Module.End.IsSemisimple_smul (χ g : ℂ) h


/-! ## Joint eigenvectors and their characters -/

section Eigen

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A commuting family of semisimple operators on a nonzero space has a joint eigenvector. -/
theorem exists_joint_eigenvector [Nontrivial V] {ι : Type*} (f : ι → Module.End ℂ V)
    (hc : ∀ i j, Commute (f i) (f j)) (hs : ∀ i, (f i).IsSemisimple) :
    ∃ v : V, v ≠ 0 ∧ ∃ χ : ι → ℂ, ∀ i, f i v = χ i • v := by
  have h := joint_eigenspaces_span f hc hs
  by_contra! hno
  have hbot : (⨆ χ : ι → ℂ, ⨅ i, (f i).eigenspace (χ i)) = ⊥ := by
    refine iSup_eq_bot.mpr fun χ => (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    by_contra hv0
    obtain ⟨i, hi⟩ := hno v hv0 χ
    exact hi (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i))
  rw [hbot] at h
  exact bot_ne_top h

/-- Matrix coefficients of a continuous representation are continuous. -/
theorem continuous_coefficient {G : Type uG} [Group G] [TopologicalSpace G]
    {A : FiniteRepresentation ℂ G} (hA : A.IsContinuous) (x : A) (φ : A →ₗ[ℂ] ℂ) :
    Continuous fun g => φ (A.representation g x) := by
  let : TopologicalSpace (Module.End ℂ A) := moduleTopology ℂ (Module.End ℂ A)
  exact (IsModuleTopology.continuous_of_linearMap (φ ∘ₗ LinearMap.applyₗ x)).comp
    (hA : Continuous A.representation)

/-- The eigenvalues along a joint eigenvector form a continuous character. -/
theorem exists_eigencharacter {G : Type uG} [Group G] [TopologicalSpace G]
    (ρ : Representation ℂ G V) (hρ : ∀ (x : V) (φ : V →ₗ[ℂ] ℂ), Continuous fun g => φ (ρ g x))
    {v : V} (hv0 : v ≠ 0) {χ : G → ℂ} (hv : ∀ g, ρ g v = χ g • v) :
    ∃ η : G →ₜ* ℂˣ, ∀ g, (η g : ℂ) = χ g := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ V, ψ v ≠ 0 := by
    by_contra! h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp h)
  have hχ : χ = fun g => (ψ v)⁻¹ * ψ (ρ g v) := by
    funext g
    rw [hv, map_smul, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hψ, mul_one]
  have hmul : ∀ g h, χ (g * h) = χ g * χ h := by
    intro g h
    refine smul_left_injective ℂ hv0 ?_
    change χ (g * h) • v = (χ g * χ h) • v
    rw [← hv, map_mul, Module.End.mul_apply, hv, map_smul, hv, smul_smul, mul_comm]
  have hone : χ 1 = 1 := by
    refine smul_left_injective ℂ hv0 ?_
    change χ 1 • v = (1 : ℂ) • v
    rw [← hv, map_one, Module.End.one_apply, one_smul]
  have hne : ∀ g, χ g ≠ 0 := by
    intro g h
    have := hmul g g⁻¹
    rw [mul_inv_cancel, hone, h, zero_mul] at this
    exact one_ne_zero this
  have hcont : Continuous χ := by
    rw [hχ]
    exact continuous_const.mul (hρ v ψ)
  refine ⟨{ toFun := fun g => Units.mk0 (χ g) (hne g)
            map_one' := Units.ext hone
            map_mul' := fun g h => Units.ext (hmul g h)
            continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr hcont }, fun g => rfl⟩

end Eigen

/-! ## Internal direct sums of blocks -/

section Sum

variable {G : Type uG} [Group G]

/-- The line through `v` as an intertwiner from a representation on `ℂ` whose
value at `1` gives the eigenvalues of `v`. -/
def lineIntertwiner {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G ℂ)
    (ρ : Representation ℂ G V) (v : V) (hv : ∀ g, ρ g v = σ g 1 • v) : σ.IntertwiningMap ρ where
  toLinearMap := LinearMap.toSpanSingleton ℂ V v
  isIntertwining' g := LinearMap.ext_ring (by simp [hv])

theorem lineIntertwiner_apply {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G ℂ) (ρ : Representation ℂ G V) (v : V)
    (hv : ∀ g, ρ g v = σ g 1 • v) (a : ℂ) : lineIntertwiner σ ρ v hv a = a • v := rfl

theorem lineIntertwiner_injective {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G ℂ) (ρ : Representation ℂ G V) {v : V} (hv0 : v ≠ 0)
    (hv : ∀ g, ρ g v = σ g 1 • v) : Function.Injective (lineIntertwiner σ ρ v hv) :=
  smul_left_injective ℂ hv0

/-- The empty sum model presents a zero-dimensional representation. -/
def zeroEquiv [TopologicalSpace G] (V : FiniteRepresentation.{0, uG, uV} ℂ G) (hV : V.rank = 0) :
    FiniteRepresentation.Equiv (zeroRepresentation G).val V :=
  Representation.Equiv.mk
    (LinearEquiv.ofFinrankEq _ _ (by
      change Module.finrank ℂ (Fin 0 → ℂ) = V.rank
      rw [hV, Module.finrank_fin_fun]))
    (fun g => by
      apply LinearMap.ext
      intro x
      have hx : x = 0 := Subsingleton.elim (α := Fin 0 → ℂ) x 0
      rw [hx]
      simp)

/-- A block, embedded by an injective intertwiner, and a presented complement
assemble to an actual equivalence from the binary sum. -/
def sumEquivOfInjective {B M : FiniteRepresentation.{0, uG, 0} ℂ G}
    {V : FiniteRepresentation.{0, uG, uV} ℂ G}
    (T : B.representation.IntertwiningMap V.representation) (hT : Function.Injective T)
    {W : Subrepresentation V.representation} (hW : IsCompl T.range W)
    (e : M.representation.Equiv W.toRepresentation) :
    FiniteRepresentation.Equiv (FiniteRepresentation.sum B M) V :=
  Representation.Equiv.mk
    (((LinearEquiv.ofInjective T.toLinearMap hT).prodCongr e.toLinearEquiv).trans
      (Submodule.prodEquivOfIsCompl _ _ (FiniteIndexSemisimplicity.isCompl_toSubmodule hW)))
    (fun g => by
      apply LinearMap.ext
      rintro ⟨b, m⟩
      change T (B.representation g b) + (e (M.representation g m) : V) =
        V.representation g (T b + (e m : V))
      have he : (e (M.representation g m) : V) = V.representation g (e m) :=
        congrArg Subtype.val (e.toIntertwiningMap.isIntertwining _ _ g m)
      rw [T.isIntertwining, he, map_add])

theorem sumEquivOfInjective_apply {B M : FiniteRepresentation.{0, uG, 0} ℂ G}
    {V : FiniteRepresentation.{0, uG, uV} ℂ G}
    (T : B.representation.IntertwiningMap V.representation) (hT : Function.Injective T)
    {W : Subrepresentation V.representation} (hW : IsCompl T.range W)
    (e : M.representation.Equiv W.toRepresentation) (b : B) (m : M) :
    sumEquivOfInjective T hT hW e (b, m) = T b + (e m : V) := rfl

/-- In a semisimple continuous representation the image of an injective block
intertwiner has a continuous complement of complementary rank. -/
theorem exists_complement [TopologicalSpace G]
    (V : FiniteRepresentation.ContinuousObjects.{uG, uV} G)
    (hss : V.val.representation.IsSemisimpleRepresentation)
    {B : FiniteRepresentation.{0, uG, 0} ℂ G}
    (T : B.representation.IntertwiningMap V.val.representation) (hT : Function.Injective T) :
    ∃ W : Subrepresentation V.val.representation, IsCompl T.range W ∧
      (FiniteRepresentation.continuousSubrepresentation V W).val.rank + B.rank = V.val.rank := by
  obtain ⟨W, hW⟩ := hss.exists_isCompl T.range
  refine ⟨W, hW, ?_⟩
  have h1 := Submodule.finrank_add_eq_of_isCompl (FiniteIndexSemisimplicity.isCompl_toSubmodule hW)
  have h2 : Module.finrank ℂ (LinearMap.range T.toLinearMap) = Module.finrank ℂ B :=
    LinearMap.finrank_range_of_inj hT
  change Module.finrank ℂ W.toSubmodule + Module.finrank ℂ B = Module.finrank ℂ V.val
  change Module.finrank ℂ (LinearMap.range T.toLinearMap) + Module.finrank ℂ W.toSubmodule =
    Module.finrank ℂ V.val at h1
  omega

end Sum

/-! ## Complex presentations -/

/-- The empty presentation of a zero-dimensional representation. -/
def ComplexPresentation.ofRankZero (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : V.val.rank = 0) : ComplexPresentation V :=
  ⟨[], zeroEquiv V.val hV⟩

@[simp]
theorem ComplexPresentation.ofRankZero_blocks
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil) (hV : V.val.rank = 0) :
    (ComplexPresentation.ofRankZero V hV).blocks = [] := rfl

private theorem complexPresentation_nonempty_of_rank (n : ℕ) :
    ∀ V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil, V.val.rank = n →
      (∀ z, Module.End.IsSemisimple (V.val.representation z)) → Nonempty (ComplexPresentation V) := by
  induction n with
  | zero => exact fun V hV _ => ⟨ComplexPresentation.ofRankZero V hV⟩
  | succ n ih =>
    intro V hV hs
    let ρ := V.val.representation
    have : Nontrivial V.val := Module.finrank_pos_iff.mp (by
      change 0 < V.val.rank
      omega)
    have hc : ∀ a b : ComplexWeil, Commute (ρ a) (ρ b) := fun a b => (Commute.all a b).map ρ
    obtain ⟨v, hv0, χ, hv⟩ := exists_joint_eigenvector (fun z => ρ z) hc hs
    obtain ⟨η, hη⟩ := exists_eigencharacter ρ (continuous_coefficient V.property) hv0 hv
    let d := complexCharacterData η
    have hv' : ∀ z, ρ z v = (show ℂ from d.representation.val.representation z (1 : ℂ)) • v := by
      intro z
      rw [hv z]
      change χ z • v = ((η z : ℂ) * 1) • v
      rw [mul_one, hη]
    let T := lineIntertwiner d.representation.val.representation ρ v hv'
    have hT := lineIntertwiner_injective d.representation.val.representation ρ hv0 hv'
    have hss : ρ.IsSemisimpleRepresentation := (commutingSemisimplicity ρ hc).mpr hs
    obtain ⟨W, hW, hrank⟩ := exists_complement V hss T hT
    let W' := FiniteRepresentation.continuousSubrepresentation V W
    have hW'rank : W'.val.rank = n := by
      have h1 : d.representation.val.rank = 1 := d.representation_rank
      change W'.val.rank + d.representation.val.rank = V.val.rank at hrank
      omega
    have hW's : ∀ z, Module.End.IsSemisimple (W'.val.representation z) := fun z =>
      (hs z).restrict (fun x hx => W.apply_mem_toSubmodule z hx)
    obtain ⟨P⟩ := ih W' hW'rank hW's
    exact ⟨⟨d :: P.blocks, sumEquivOfInjective T hT hW P.intertwiner⟩⟩

/-- **Existence of complex presentations.** A continuous representation of the
complex Weil group acting by semisimple operators has a presentation by complex
character blocks. -/
theorem ComplexPresentation.nonempty_of_isSemisimple
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation z)) : Nonempty (ComplexPresentation V) :=
  complexPresentation_nonempty_of_rank _ V rfl hV

/-- A chosen complex presentation of a continuous semisimple representation. -/
def ComplexPresentation.ofIsSemisimple
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation z)) : ComplexPresentation V :=
  Classical.choice (ComplexPresentation.nonempty_of_isSemisimple V hV)

/-! ## Real presentations -/

/-- The empty presentation of a zero-dimensional representation. -/
def RealPresentation.ofRankZero (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : V.val.rank = 0) : RealPresentation V :=
  ⟨[], zeroEquiv V.val hV⟩

@[simp]
theorem RealPresentation.ofRankZero_blocks
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil) (hV : V.val.rank = 0) :
    (RealPresentation.ofRankZero V hV).blocks = [] := rfl

private theorem eq_ofComplex_of_parity_false {g : RealWeil} (h : g.parity = false) :
    g = RealWeil.ofComplex g.complexPart :=
  RealWeil.ext rfl h

private theorem eq_ofComplex_mul_j_of_parity_true {g : RealWeil} (h : g.parity = true) :
    g = RealWeil.ofComplex g.complexPart * RealWeil.j := by
  apply RealWeil.ext
  · change g.complexPart = g.complexPart * 1 * 1
    simp
  · exact h.trans rfl

private theorem star_neg_one : star (-1 : ComplexWeil) = -1 := by
  ext
  simp

/-- The plane spanned by `w` and `v`, as an intertwiner from the two-dimensional
induction model. -/
def planeIntertwiner {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ RealWeil V) (η : ComplexWeil →ₜ* ℂˣ) (w v : V)
    (hw : ∀ z, ρ (RealWeil.ofComplex z) w = (η z : ℂ) • w)
    (hv : ∀ z, ρ (RealWeil.ofComplex z) v = (η (star z) : ℂ) • v)
    (hjv : ρ RealWeil.j v = w) (hjw : ρ RealWeil.j w = (η (-1) : ℂ) • v) :
    (twoDimensionalAction η).IntertwiningMap ρ where
  toLinearMap := (LinearMap.toSpanSingleton ℂ V w).coprod (LinearMap.toSpanSingleton ℂ V v)
  isIntertwining' g := by
    apply LinearMap.ext
    rintro ⟨a, c⟩
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      twoDimensionalAction_apply]
    cases hb : g.parity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show ρ g = ρ (RealWeil.ofComplex g.complexPart) from
        congrArg ρ (eq_ofComplex_of_parity_false hb)]
      simp only [map_add, map_smul, hw, hv]
      module
    · simp only [↓reduceIte]
      rw [show ρ g = ρ (RealWeil.ofComplex g.complexPart * RealWeil.j) from
        congrArg ρ (eq_ofComplex_mul_j_of_parity_true hb), map_mul, Module.End.mul_apply]
      simp only [map_add, map_smul, hjv, hjw, hw, hv]
      module

private theorem realPresentation_nonempty_of_rank (n : ℕ) :
    ∀ V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil, V.val.rank = n →
      (∀ z, Module.End.IsSemisimple (V.val.representation (RealWeil.ofComplex z))) →
        Nonempty (RealPresentation V) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hV hs
  rcases Nat.eq_zero_or_pos n with hn | hpos
  · exact ⟨RealPresentation.ofRankZero V (hV.trans hn)⟩
  let ρ := V.val.representation
  have : Nontrivial V.val := Module.finrank_pos_iff.mp (by
    change 0 < V.val.rank
    omega)
  have hc : ∀ a b : ComplexWeil,
      Commute (ρ (RealWeil.ofComplex a)) (ρ (RealWeil.ofComplex b)) := fun a b =>
    ((Commute.all a b).map RealWeil.ofComplex).map ρ
  have hss : ρ.IsSemisimpleRepresentation :=
    (CommutingSemisimplicityStatement.realWeil commutingSemisimplicity ρ).mpr hs
  have hcoef : ∀ (x : V.val) (φ : V.val →ₗ[ℂ] ℂ), Continuous fun g => φ (ρ g x) :=
    continuous_coefficient V.property
  have hcoefC : ∀ (x : V.val) (φ : V.val →ₗ[ℂ] ℂ),
      Continuous fun z : ComplexWeil => φ (ρ (RealWeil.ofComplex z) x) := fun x φ =>
    (hcoef x φ).comp RealWeil.ofComplex.continuous
  -- Assembly from an embedded block, by the induction hypothesis on the complement.
  have assemble : ∀ (x : RealBlock)
      (T : x.representation.val.representation.IntertwiningMap ρ), Function.Injective T →
      Nonempty (RealPresentation V) := by
    intro x T hT
    obtain ⟨W, hW, hrank⟩ := exists_complement V hss T hT
    let W' := FiniteRepresentation.continuousSubrepresentation V W
    have hlt : W'.val.rank < n := by
      have h1 : x.representation.val.rank = x.rank := x.representation_rank
      have h2 : 0 < x.rank := by cases x <;> simp [RealBlock.rank]
      change W'.val.rank + x.representation.val.rank = V.val.rank at hrank
      omega
    have hW's : ∀ z, Module.End.IsSemisimple (W'.val.representation (RealWeil.ofComplex z)) := fun z =>
      (hs z).restrict (fun y hy => W.apply_mem_toSubmodule _ hy)
    obtain ⟨P⟩ := ih _ hlt W' rfl hW's
    exact ⟨⟨x :: P.blocks, sumEquivOfInjective T hT hW P.intertwiner⟩⟩
  obtain ⟨v, hv0, χ, hv⟩ := exists_joint_eigenvector (fun z => ρ (RealWeil.ofComplex z)) hc hs
  have hjinj : Function.Injective (ρ RealWeil.j) := by
    intro x y hxy
    have h := congrArg (ρ RealWeil.j⁻¹) hxy
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      at h
  set w := ρ RealWeil.j v with hwdef
  have hw0 : w ≠ 0 := fun h => hv0 (hjinj (h.trans (map_zero _).symm))
  have hw : ∀ z, ρ (RealWeil.ofComplex z) w = χ (star z) • w := by
    intro z
    have hcomm : RealWeil.ofComplex z * RealWeil.j = RealWeil.j * RealWeil.ofComplex (star z) := by
      rw [RealWeil.j_mul_ofComplex, star_star]
    rw [hwdef, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hv,
      map_smul]
  have hjw : ρ RealWeil.j w = χ (-1) • v := by
    rw [hwdef, ← Module.End.mul_apply, ← map_mul, RealWeil.j_sq, hv]
  by_cases hconj : ∀ z, χ (star z) = χ z
  · -- The `j` action preserves the joint eigenspace; an eigenvector of it spans a line.
    let E : Submodule ℂ V.val := ⨅ z, Module.End.eigenspace (ρ (RealWeil.ofComplex z)) (χ z)
    have hmemE : ∀ x, x ∈ E ↔ ∀ z, ρ (RealWeil.ofComplex z) x = χ z • x := by
      intro x
      simp only [E, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    have hvE : v ∈ E := (hmemE v).mpr hv
    have hjE : ∀ x ∈ E, ρ RealWeil.j x ∈ E := by
      intro x hx
      refine (hmemE _).mpr fun z => ?_
      have hcomm : RealWeil.ofComplex z * RealWeil.j =
          RealWeil.j * RealWeil.ofComplex (star z) := by
        rw [RealWeil.j_mul_ofComplex, star_star]
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply,
        (hmemE x).mp hx, map_smul, hconj]
    have : Nontrivial E := ⟨⟨⟨v, hvE⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((ρ RealWeil.j).restrict hjE)
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have hu0 : (u : V.val) ≠ 0 := fun h => hu.2 (Subtype.ext h)
    have hju : ρ RealWeil.j u = μ • (u : V.val) := congrArg Subtype.val hu.apply_eq_smul
    have huE := (hmemE u).mp u.property
    have key : ∀ g, ∃ c : ℂ, ρ g u = c • (u : V.val) := by
      intro g
      cases hb : g.parity
      · refine ⟨χ g.complexPart, ?_⟩
        rw [show ρ g = ρ (RealWeil.ofComplex g.complexPart) from
          congrArg ρ (eq_ofComplex_of_parity_false hb)]
        exact huE _
      · refine ⟨μ * χ g.complexPart, ?_⟩
        rw [show ρ g = ρ (RealWeil.ofComplex g.complexPart * RealWeil.j) from
          congrArg ρ (eq_ofComplex_mul_j_of_parity_true hb), map_mul, Module.End.mul_apply, hju,
          map_smul, huE, smul_smul]
    choose ψ hψ using key
    obtain ⟨ψ', hψ'⟩ := exists_eigencharacter ρ hcoef hu0 hψ
    obtain ⟨ξ, hξ, -⟩ := (RealWeil.abelianization.{0}).2.2 ψ'.toMonoidHom
    have hξc : Continuous ξ := (RealWeil.continuous_iff_abelianCoordinate ξ).mpr
      (ψ'.continuous.congr fun g => hξ g)
    let ξc : ℝˣ →ₜ* ℂˣ := ⟨ξ, hξc⟩
    let x := RealBlock.character (realCharacterData ξc)
    have hux : ∀ g, ρ g u = (show ℂ from x.representation.val.representation g (1 : ℂ)) • (u : V.val) := by
      intro g
      rw [hψ g]
      change ψ g • (u : V.val) = ((ξ (RealWeil.abelianCoordinate g) : ℂ) * 1) • (u : V.val)
      rw [mul_one, ← hξ g, ← hψ' g]
      rfl
    exact assemble x (lineIntertwiner _ ρ u hux) (lineIntertwiner_injective _ ρ hu0 hux)
  · -- Distinct conjugate characters: `w` and `v` span an induced plane.
    push Not at hconj
    obtain ⟨z₀, hz₀⟩ := hconj
    obtain ⟨η, hη⟩ := exists_eigencharacter (ρ.comp RealWeil.ofComplex.toMonoidHom) hcoefC hw0
      (χ := fun z => χ (star z)) hw
    have hw' : ∀ z, ρ (RealWeil.ofComplex z) w = (η z : ℂ) • w := fun z => by rw [hη, hw]
    have hv' : ∀ z, ρ (RealWeil.ofComplex z) v = (η (star z) : ℂ) • v := fun z => by
      rw [hη, star_star, hv]
    have hjw' : ρ RealWeil.j w = (η (-1) : ℂ) • v := by rw [hη, star_neg_one, hjw]
    let T := planeIntertwiner ρ η w v hw' hv' hwdef.symm hjw'
    have hT : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).mpr ?_
      rintro ⟨a, c⟩ hac
      change a • w + c • v = 0 at hac
      have h1 := congrArg (ρ (RealWeil.ofComplex z₀)) hac
      rw [map_add, map_smul, map_smul, hw, hv, map_zero, smul_smul, smul_smul] at h1
      have h2 : (a * (χ (star z₀) - χ z₀)) • w = 0 := by
        have h3 := congrArg (fun y => χ z₀ • y) hac
        simp only [smul_add, smul_smul, smul_zero] at h3
        rw [mul_sub, sub_smul]
        calc (a * χ (star z₀)) • w - (a * χ z₀) • w
            = ((a * χ (star z₀)) • w + (c * χ z₀) • v) -
                ((χ z₀ * a) • w + (χ z₀ * c) • v) := by
              rw [mul_comm (χ z₀) a, mul_comm (χ z₀) c]
              abel
          _ = 0 := by rw [h1, h3, sub_zero]
      have ha : a = 0 := by
        rcases smul_eq_zero.mp h2 with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd (sub_eq_zero.mp h) hz₀
        · exact absurd h hw0
      rw [ha, zero_smul, zero_add] at hac
      have hc : c = 0 := (smul_eq_zero.mp hac).resolve_right hv0
      rw [ha, hc]
      rfl
    exact assemble (RealBlock.induced (complexCharacterData η)) T hT

/-- **Existence of real presentations.** A continuous representation of the real
Weil group on which the complex Weil group acts by semisimple operators has a
presentation by real character blocks and real inductions of complex characters. -/
theorem RealPresentation.nonempty_of_isSemisimple
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation (RealWeil.ofComplex z))) :
    Nonempty (RealPresentation V) :=
  realPresentation_nonempty_of_rank _ V rfl hV

/-- A chosen real presentation of a continuous representation with semisimple
restriction to the complex Weil group. -/
def RealPresentation.ofIsSemisimple
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation (RealWeil.ofComplex z))) :
    RealPresentation V :=
  Classical.choice (RealPresentation.nonempty_of_isSemisimple V hV)

/-! ## Relatively compact images and their twists -/

/-- Presentations exist for continuous representations with relatively compact image. -/
theorem ComplexPresentation.nonempty_of_hasRelativelyCompactImage
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : V.val.HasRelativelyCompactImage) : Nonempty (ComplexPresentation V) :=
  ComplexPresentation.nonempty_of_isSemisimple V (isSemisimple_of_hasRelativelyCompactImage hV)

theorem RealPresentation.nonempty_of_hasRelativelyCompactImage
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : V.val.HasRelativelyCompactImage) : Nonempty (RealPresentation V) :=
  RealPresentation.nonempty_of_isSemisimple V fun z =>
    isSemisimple_of_hasRelativelyCompactImage hV (RealWeil.ofComplex z)

theorem ComplexPresentation.nonempty_twist
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation z)) (χ : ComplexWeil →ₜ* ℂˣ) :
    Nonempty (ComplexPresentation (Endoscopy.Parameter.twistContinuous χ V)) :=
  ComplexPresentation.nonempty_of_isSemisimple _ fun z => isSemisimple_twist χ.toMonoidHom (hV z)

theorem RealPresentation.nonempty_twist
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : ∀ z, Module.End.IsSemisimple (V.val.representation (RealWeil.ofComplex z)))
    (χ : RealWeil →ₜ* ℂˣ) : Nonempty (RealPresentation (Endoscopy.Parameter.twistContinuous χ V)) :=
  RealPresentation.nonempty_of_isSemisimple _ fun z => isSemisimple_twist χ.toMonoidHom (hV z)

/-- Twists of continuous representations with relatively compact image by
continuous scalar characters have complex presentations. -/
theorem ComplexPresentation.nonempty_twist_of_hasRelativelyCompactImage
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} ComplexWeil)
    (hV : V.val.HasRelativelyCompactImage) (χ : ComplexWeil →ₜ* ℂˣ) :
    Nonempty (ComplexPresentation (Endoscopy.Parameter.twistContinuous χ V)) :=
  ComplexPresentation.nonempty_twist V (isSemisimple_of_hasRelativelyCompactImage hV) χ

/-- Twists of continuous representations with relatively compact image by
continuous scalar characters have real presentations. -/
theorem RealPresentation.nonempty_twist_of_hasRelativelyCompactImage
    (V : FiniteRepresentation.ContinuousObjects.{0, uV} RealWeil)
    (hV : V.val.HasRelativelyCompactImage) (χ : RealWeil →ₜ* ℂˣ) :
    Nonempty (RealPresentation (Endoscopy.Parameter.twistContinuous χ V)) :=
  RealPresentation.nonempty_twist V
    (fun z => isSemisimple_of_hasRelativelyCompactImage hV (RealWeil.ofComplex z)) χ

end Langlands.LocalFactor.Archimedean
