import Langlands.BushnellKutzko.MaximalOrderBetaExtension.FixedVectors
import Langlands.BushnellKutzko.CoprimeRepresentationExtension
import Langlands.BushnellKutzko.ConjugateRepresentationTransport

/-! # Extending a Heisenberg-type representation with prescribed fixed vectors -/

noncomputable section

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

universe uG uW

variable {G : Type uG} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]

section NormalizingOperator

variable {J₁ : Subgroup G} (η : Representation ℂ J₁ W)

/-- `S` carries `η` to its conjugate by `g`: `S ∘ η(j) = η(g j g⁻¹) ∘ S` whenever `j` and
`g j g⁻¹` lie in `J₁`. If `κ` is a representation of a group containing `g` and extending `η`,
then `κ(g)` is such an operator. -/
def IsNormalizingOperator (g : G) (S : W →ₗ[ℂ] W) : Prop :=
  ∀ j j' : J₁, (j' : G) = g * j * g⁻¹ → ∀ w, S (η j w) = η j' (S w)

variable {η}

theorem isNormalizingOperator_one : IsNormalizingOperator η 1 LinearMap.id := by
  intro j j' h w
  have : j' = j := Subtype.ext (by rw [h]; group)
  rw [this]
  rfl

theorem isNormalizingOperator_self (j₀ : J₁) : IsNormalizingOperator η j₀ (η j₀) := by
  intro j j' h w
  have : j₀ * j = j' * j₀ := Subtype.ext (by
    show (j₀ : G) * j = j' * j₀
    rw [h]
    group)
  rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply]

theorem IsNormalizingOperator.smul {g : G} {S : W →ₗ[ℂ] W} (hS : IsNormalizingOperator η g S)
    (c : ℂ) : IsNormalizingOperator η g (c • S) := by
  intro j j' h w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hS j j' h, map_smul]

theorem IsNormalizingOperator.comp {g h : G} {S T : W →ₗ[ℂ] W}
    (hS : IsNormalizingOperator η g S) (hT : IsNormalizingOperator η h T)
    (hh : ∀ j : J₁, h * j * h⁻¹ ∈ J₁) : IsNormalizingOperator η (g * h) (S ∘ₗ T) := by
  intro j j' e w
  let k : J₁ := ⟨h * j * h⁻¹, hh j⟩
  have hk : (j' : G) = g * k * g⁻¹ := by
    rw [e]
    show g * h * j * (g * h)⁻¹ = g * (h * j * h⁻¹) * g⁻¹
    group
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hT j k rfl, hS k j' hk]

/-- A normalizing operator for `g` preserves the vectors fixed by `J₁ ∩ K` if `g⁻¹ K g ⊆ K`
and `g⁻¹ J₁ g ⊆ J₁`. -/
theorem IsNormalizingOperator.mem_fixedSubspace {K : Subgroup G} {g : G} {S : W →ₗ[ℂ] W}
    (hS : IsNormalizingOperator η g S) (hgK : ∀ k ∈ K, g⁻¹ * k * g ∈ K)
    (hg : ∀ j : J₁, g⁻¹ * j * g ∈ J₁) {y : W} (hy : y ∈ fixedSubspace η K) :
    S y ∈ fixedSubspace η K := by
  intro k hk
  let k₀ : J₁ := ⟨g⁻¹ * k * g, hg k⟩
  have hk₀ : (k₀ : G) ∈ K := hgK k hk
  rw [← hS k₀ k (by show (k : G) = g * (g⁻¹ * k * g) * g⁻¹; group) y, hy k₀ hk₀]

/-- A normalizing operator for `g` maps `η^{J₁ ∩ K}` into `η^{J₁ ∩ K'}` if `g⁻¹ K' g ⊆ K`
and `g⁻¹ J₁ g ⊆ J₁`. -/
theorem IsNormalizingOperator.mapsTo_fixedSubspace {K K' : Subgroup G} {g : G}
    {S : W →ₗ[ℂ] W} (hS : IsNormalizingOperator η g S) (hgK : ∀ k ∈ K', g⁻¹ * k * g ∈ K)
    (hg : ∀ j : J₁, g⁻¹ * j * g ∈ J₁) {y : W} (hy : y ∈ fixedSubspace η K) :
    S y ∈ fixedSubspace η K' := by
  intro k hk
  let k₀ : J₁ := ⟨g⁻¹ * k * g, hg k⟩
  have hk₀ : (k₀ : G) ∈ K := hgK k hk
  rw [← hS k₀ k (by show (k : G) = g * (g⁻¹ * k * g) * g⁻¹; group) y, hy k₀ hk₀]

/-- Let `S` be a normalizing operator for `x ∈ K` with `x J₁ x⁻¹ ⊆ J₁`, and let `m⁻¹ K m ⊆ K`
for every `m ∈ M`. If `y` is a vector whose image `S y` is fixed by `η(J₁ ∩ K)`, then
`S (η(m) y) = η(m) (S y)` for every `m ∈ J₁ ∩ M`. -/
theorem IsNormalizingOperator.commute_on_fixedSubspace {K M : Subgroup G} {x : G}
    {S : W →ₗ[ℂ] W} (hS : IsNormalizingOperator η x S) (hxK : x ∈ K)
    (hx : ∀ j : J₁, x * j * x⁻¹ ∈ J₁) (hMK : ∀ m ∈ M, ∀ k ∈ K, m⁻¹ * k * m ∈ K) (m : J₁)
    (hm : (m : G) ∈ M) {y : W} (hSy : S y ∈ fixedSubspace η K) :
    S (η m y) = η m (S y) := by
  let m' : J₁ := ⟨x * m * x⁻¹, hx m⟩
  let v : J₁ := m⁻¹ * m'
  have hv : (v : G) ∈ K := by
    have : (v : G) = m⁻¹ * x * m * x⁻¹ := by
      simp only [v, m', Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    rw [this]
    exact K.mul_mem (hMK _ hm _ hxK) (K.inv_mem hxK)
  have hmv : m' = m * v := by simp [v]
  rw [hS m m' rfl y, hmv, map_mul, Module.End.mul_apply, hSy v hv]

/-- A nonzero normalizing operator for `g` is injective when `η` is irreducible and
`g J₁ g⁻¹ ⊆ J₁`; then the kernel is a subrepresentation of `η`. -/
theorem IsNormalizingOperator.injective [η.IsIrreducible] {g : G} {S : W →ₗ[ℂ] W}
    (hS : IsNormalizingOperator η g S) (hg : ∀ j : J₁, g * j * g⁻¹ ∈ J₁) (hS0 : S ≠ 0) :
    Function.Injective S := by
  let K : Subrepresentation η := ⟨LinearMap.ker S, fun j w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hS j ⟨_, hg j⟩ rfl, hw, map_zero]⟩
  rcases eq_bot_or_eq_top K with h | h
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have hw' : w ∈ K := hw
    rw [h] at hw'
    exact hw'
  · exfalso
    apply hS0
    ext w
    have hw : w ∈ (⊤ : Subrepresentation η) := trivial
    rw [← h] at hw
    exact LinearMap.mem_ker.mp hw

theorem IsNormalizingOperator.bijective [FiniteDimensional ℂ W] [η.IsIrreducible] {g : G}
    {S : W →ₗ[ℂ] W} (hS : IsNormalizingOperator η g S) (hg : ∀ j : J₁, g * j * g⁻¹ ∈ J₁)
    (hS0 : S ≠ 0) : Function.Bijective S :=
  ⟨hS.injective hg hS0, LinearMap.surjective_of_injective (hS.injective hg hS0)⟩

/-- **Schur's lemma for normalizing operators.** Let `W` be finite-dimensional, `η` irreducible
and `g J₁ g⁻¹ ⊆ J₁`. Two normalizing operators for `g`, the first nonzero, are proportional. -/
theorem IsNormalizingOperator.exists_eq_smul [FiniteDimensional ℂ W] [η.IsIrreducible] {g : G}
    {S T : W →ₗ[ℂ] W} (hg : ∀ j : J₁, g * j * g⁻¹ ∈ J₁) (hT : IsNormalizingOperator η g T)
    (hT0 : T ≠ 0) (hS : IsNormalizingOperator η g S) : ∃ c : ℂ, S = c • T := by
  let e := LinearEquiv.ofBijective T (hT.bijective hg hT0)
  have he : ∀ w, T (e.symm w) = w := fun w => e.apply_symm_apply w
  have he' : ∀ w, e.symm (T w) = w := fun w => e.symm_apply_apply w
  let f : Representation.IntertwiningMap η η := ⟨e.symm.toLinearMap ∘ₗ S, fun j => by
    ext w
    change e.symm (S (η j w)) = η j (e.symm (S w))
    rw [hS j ⟨_, hg j⟩ rfl]
    have h := hT j ⟨_, hg j⟩ rfl (e.symm (S w))
    rw [he] at h
    rw [← h, he']⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := η)).surjective f
  have hc' : c • (1 : Module.End ℂ W) = e.symm.toLinearMap ∘ₗ S :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  refine ⟨c, LinearMap.ext fun w => ?_⟩
  have h := LinearMap.congr_fun hc' w
  change c • w = e.symm (S w) at h
  rw [LinearMap.smul_apply, ← he (S w), ← h, map_smul]

end NormalizingOperator

section Scalars

variable {Γ : Type*} [Group Γ]

theorem representation_apply_ne_zero [Nontrivial W] (ρ : Representation ℂ Γ W) (g : Γ) :
    ρ g ≠ 0 := by
  intro h0
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  apply hw
  rw [← Representation.inv_self_apply ρ g w, h0, LinearMap.zero_apply, map_zero]

theorem smul_left_cancel_of_ne_zero {T : W →ₗ[ℂ] W} (hT : T ≠ 0) {c c' : ℂ}
    (h : c • T = c' • T) : c = c' := by
  obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra! h0
    exact hT (LinearMap.ext h0)
  exact smul_left_injective ℂ hw (LinearMap.congr_fun h w)

end Scalars

section FixedScalar

variable [FiniteDimensional ℂ W] {J₁ H₁ L M U : Subgroup G} {η : Representation ℂ J₁ W}
  {θ : H₁ →* ℂˣ}

/-- **Scalars on the fixed vectors.** Let `W` be finite-dimensional, `η` a Heisenberg pair over
`θ`, and `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization with `θ` trivial on
`H₁ ∩ L` and `H₁ ∩ U`. An operator preserving `η^{J₁ ∩ U}` and commuting there with
`η(J₁ ∩ M)` acts on `η^{J₁ ∩ U}` by a scalar. -/
theorem IsHeisenbergPair.exists_eq_smul_on_fixedSubspace (hη : IsHeisenbergPair H₁ J₁ η θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) (S : W →ₗ[ℂ] W)
    (hSX : ∀ x ∈ fixedSubspace η U, S x ∈ fixedSubspace η U)
    (hSM : ∀ m : J₁, (m : G) ∈ M → ∀ x ∈ fixedSubspace η U, S (η m x) = η m (S x)) :
    ∃ c : ℂ, ∀ x ∈ fixedSubspace η U, S x = c • x := by
  set X := fixedSubspace η U
  have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr (hη.fixedSubspace_ne_bot U hθU)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (S.restrict hSX)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let Z : Submodule ℂ W := X ⊓ LinearMap.ker (S - c • LinearMap.id)
  have hmemZ : ∀ x, x ∈ Z ↔ x ∈ X ∧ S x = c • x := by
    intro x
    simp only [Z, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hZ : Z = X := by
    refine hη.eq_fixedSubspace_of_stable hI hθL hθU Z inf_le_left ?_ ?_
    · intro m hm z hz
      rw [hmemZ] at hz ⊢
      refine ⟨fixedSubspace_stable η hI.conj_upper m hm hz.1, ?_⟩
      rw [hSM m hm z hz.1, hz.2, map_smul]
    · intro h0
      have hvZ : (v : W) ∈ Z := (hmemZ v).mpr ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
      rw [h0, Submodule.mem_bot] at hvZ
      exact (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext hvZ)
  refine ⟨c, fun x hx => ?_⟩
  rw [← hZ] at hx
  exact ((hmemZ x).mp hx).2

end FixedScalar

section Product

variable {J₁ J U : Subgroup G}

/-- Elements of `(J ∩ U) ⊔ J₁` are products `u j` with `u ∈ J ∩ U` and `j ∈ J₁`, when `J`
normalizes `J₁`. -/
theorem mem_inf_sup_iff (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁) {g : G} :
    g ∈ (J ⊓ U) ⊔ J₁ ↔ ∃ u ∈ J ⊓ U, ∃ j ∈ J₁, u * j = g := by
  constructor
  · intro hg
    let S : Subgroup G :=
      { carrier := {g | ∃ u ∈ J ⊓ U, ∃ j ∈ J₁, u * j = g}
        one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
        mul_mem' := by
          rintro a b ⟨u, hu, j, hj, rfl⟩ ⟨u', hu', j', hj', rfl⟩
          refine ⟨u * u', mul_mem hu hu', u'⁻¹ * j * u' * j',
            mul_mem (by simpa using hnorm u'⁻¹ (inv_mem hu'.1) j hj) hj', by group⟩
        inv_mem' := by
          rintro a ⟨u, hu, j, hj, rfl⟩
          exact ⟨u⁻¹, inv_mem hu, u * j⁻¹ * u⁻¹, hnorm u hu.1 _ (inv_mem hj), by group⟩ }
    have hle : (J ⊓ U) ⊔ J₁ ≤ S :=
      sup_le (fun u hu => ⟨u, hu, 1, one_mem _, mul_one u⟩)
        (fun j hj => ⟨1, one_mem _, j, hj, one_mul j⟩)
    exact hle hg
  · rintro ⟨u, hu, j, hj, rfl⟩
    exact Subgroup.mul_mem_sup hu hj

end Product

/-- The setting of the extension problem: `J₁ ≤ J` and `J` normalizes `J₁`, the representation
`η` of `J₁` is of Heisenberg type over `θ` (`IsHeisenbergPair H₁ J₁ η θ`), every `g ∈ J` has a
nonzero normalizing operator (`stable`), and
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` is an Iwahori-type factorization with `θ` trivial on `H₁ ∩ L`
and `H₁ ∩ U`. -/
structure HeisenbergIwahoriSetting (J₁ J H₁ L M U : Subgroup G) (η : Representation ℂ J₁ W)
    (θ : H₁ →* ℂˣ) : Prop where
  le : J₁ ≤ J
  normal : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁
  heisenberg : IsHeisenbergPair H₁ J₁ η θ
  iwahori : IsIwahoriFactorization J₁ L M U
  trivial_lower : ∀ h : H₁, (h : G) ∈ L → θ h = 1
  trivial_upper : ∀ h : H₁, (h : G) ∈ U → θ h = 1
  stable : ∀ g ∈ J, ∃ T : W →ₗ[ℂ] W, T ≠ 0 ∧ IsNormalizingOperator η g T

open Classical in
/-- A chosen normalizing operator for `u` that is the identity on `η^{J₁ ∩ U}`, if one exists
(`Classical.choose`), and `0` otherwise. -/
def normalizedOperator {J₁ : Subgroup G} (η : Representation ℂ J₁ W) (U : Subgroup G) (u : G) :
    W →ₗ[ℂ] W :=
  if h : ∃ S : W →ₗ[ℂ] W, IsNormalizingOperator η u S ∧ ∀ x ∈ fixedSubspace η U, S x = x then
    h.choose
  else 0

namespace HeisenbergIwahoriSetting

variable {J₁ J H₁ L M U : Subgroup G} {η : Representation ℂ J₁ W} {θ : H₁ →* ℂˣ}
  (hS : HeisenbergIwahoriSetting J₁ J H₁ L M U η θ)

include hS

theorem conj_mem {g : G} (hg : g ∈ J) (j : J₁) : g * j * g⁻¹ ∈ J₁ :=
  hS.normal g hg j j.2

theorem conj_inv_mem {g : G} (hg : g ∈ J) (j : J₁) : g⁻¹ * j * g ∈ J₁ := by
  simpa using hS.normal g⁻¹ (J.inv_mem hg) j j.2

theorem sup_le_of_setting : (J ⊓ U) ⊔ J₁ ≤ J := sup_le inf_le_left hS.le

variable [FiniteDimensional ℂ W]

theorem exists_mem_fixedSubspace_ne_zero : ∃ x ∈ fixedSubspace η U, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (hS.heisenberg.fixedSubspace_ne_bot U hS.trivial_upper)

theorem exists_normalized {u : G} (hu : u ∈ J ⊓ U) :
    ∃ S : W →ₗ[ℂ] W, IsNormalizingOperator η u S ∧ ∀ x ∈ fixedSubspace η U, S x = x := by
  have := hS.heisenberg.irreducible
  obtain ⟨T, hT0, hT⟩ := hS.stable u hu.1
  have hTX : ∀ x ∈ fixedSubspace η U, T x ∈ fixedSubspace η U := fun x hx =>
    hT.mem_fixedSubspace (fun k hk => U.mul_mem (U.mul_mem (U.inv_mem hu.2) hk) hu.2)
      (hS.conj_inv_mem hu.1) hx
  obtain ⟨c, hc⟩ := hS.heisenberg.exists_eq_smul_on_fixedSubspace hS.iwahori hS.trivial_lower
    hS.trivial_upper T hTX (fun m hm x hx =>
      hT.commute_on_fixedSubspace hu.2 (hS.conj_mem hu.1) hS.iwahori.conj_upper m hm (hTX x hx))
  obtain ⟨x, hx, hx0⟩ := hS.exists_mem_fixedSubspace_ne_zero
  have hc0 : c ≠ 0 := by
    intro h0
    have h := hc x hx
    rw [h0, zero_smul] at h
    exact hx0 (hT.injective (hS.conj_mem hu.1) hT0 (h.trans (map_zero T).symm))
  refine ⟨c⁻¹ • T, hT.smul c⁻¹, fun y hy => ?_⟩
  rw [LinearMap.smul_apply, hc y hy, smul_smul, inv_mul_cancel₀ hc0, one_smul]

theorem normalized_unique {u : G} (hu : u ∈ J) {S S' : W →ₗ[ℂ] W}
    (h₁ : IsNormalizingOperator η u S) (h₁X : ∀ x ∈ fixedSubspace η U, S x = x)
    (h₂ : IsNormalizingOperator η u S') (h₂X : ∀ x ∈ fixedSubspace η U, S' x = x) : S = S' := by
  have := hS.heisenberg.irreducible
  obtain ⟨T, hT0, hT⟩ := hS.stable u hu
  obtain ⟨c, rfl⟩ := hT.exists_eq_smul (hS.conj_mem hu) hT0 h₁
  obtain ⟨c', rfl⟩ := hT.exists_eq_smul (hS.conj_mem hu) hT0 h₂
  obtain ⟨x, hx, hx0⟩ := hS.exists_mem_fixedSubspace_ne_zero
  have hTx : T x ≠ 0 := fun h =>
    hx0 (hT.injective (hS.conj_mem hu) hT0 (h.trans (map_zero T).symm))
  have hcc : c = c' := smul_left_injective ℂ hTx ((h₁X x hx).trans (h₂X x hx).symm)
  rw [hcc]

theorem normalizedOperator_spec {u : G} (hu : u ∈ J ⊓ U) :
    IsNormalizingOperator η u (normalizedOperator η U u) ∧
      ∀ x ∈ fixedSubspace η U, normalizedOperator η U u x = x := by
  have h := hS.exists_normalized hu
  unfold normalizedOperator
  split_ifs
  exact h.choose_spec

theorem eq_normalizedOperator {u : G} (hu : u ∈ J ⊓ U) {S : W →ₗ[ℂ] W}
    (h₁ : IsNormalizingOperator η u S) (h₁X : ∀ x ∈ fixedSubspace η U, S x = x) :
    S = normalizedOperator η U u :=
  hS.normalized_unique hu.1 h₁ h₁X (hS.normalizedOperator_spec hu).1
    (hS.normalizedOperator_spec hu).2

theorem normalizedOperator_mul {u v : G} (hu : u ∈ J ⊓ U) (hv : v ∈ J ⊓ U) :
    normalizedOperator η U (u * v) = normalizedOperator η U u ∘ₗ normalizedOperator η U v := by
  symm
  refine hS.eq_normalizedOperator (mul_mem hu hv)
    ((hS.normalizedOperator_spec hu).1.comp (hS.normalizedOperator_spec hv).1
      (hS.conj_mem hv.1)) fun x hx => ?_
  rw [LinearMap.comp_apply, (hS.normalizedOperator_spec hv).2 x hx,
    (hS.normalizedOperator_spec hu).2 x hx]

theorem normalizedOperator_of_mem {j : J₁} (hj : (j : G) ∈ U) :
    normalizedOperator η U j = η j :=
  (hS.eq_normalizedOperator ⟨hS.le j.2, hj⟩ (isNormalizingOperator_self j)
    fun _ hx => hx j hj).symm

theorem normalizedOperator_one : normalizedOperator η U 1 = LinearMap.id :=
  (hS.eq_normalizedOperator ⟨J.one_mem, U.one_mem⟩ isNormalizingOperator_one
    fun _ _ => rfl).symm

/-- **The canonical extension to `(J ∩ U) J₁`.** In a Heisenberg–Iwahori setting on a
finite-dimensional space, the operators `S_u` normalized to be the identity on `η^{J₁ ∩ U}` glue
with `η` to a representation `κP` of `(J ∩ U) ⊔ J₁`, `u j ↦ S_u η(j)`: `κP` extends `η`,
`κP(u) = S_u` for `u ∈ J ∩ U`, and every `κP(p)` is a normalizing operator for `p`. -/
theorem exists_upperExtension :
    ∃ κP : Representation ℂ ((J ⊓ U) ⊔ J₁ : Subgroup G) W,
      (∀ j : J₁, κP (Subgroup.inclusion le_sup_right j) = η j) ∧
      (∀ (u : G) (hu : u ∈ J ⊓ U),
        κP ⟨u, Subgroup.mem_sup_left hu⟩ = normalizedOperator η U u) ∧
      ∀ p : ((J ⊓ U) ⊔ J₁ : Subgroup G), IsNormalizingOperator η p (κP p) := by
  classical
  have hfac : ∀ p : ((J ⊓ U) ⊔ J₁ : Subgroup G), ∃ u : G, u ∈ J ⊓ U ∧ ∃ j : J₁,
      u * (j : G) = p := by
    intro p
    obtain ⟨u, hu, j, hj, he⟩ := (mem_inf_sup_iff hS.normal).mp p.2
    exact ⟨u, hu, ⟨j, hj⟩, he⟩
  choose uf huf jf hjf using hfac
  let f : ((J ⊓ U) ⊔ J₁ : Subgroup G) → W →ₗ[ℂ] W := fun p => (normalizedOperator η U) (uf p) ∘ₗ η (jf p)
  have hwd : ∀ (p : ((J ⊓ U) ⊔ J₁ : Subgroup G)) (u : G) (_ : u ∈ J ⊓ U) (j : J₁),
      u * (j : G) = p → f p = normalizedOperator η U u ∘ₗ η j := by
    intro p u hu j he
    have hk : u⁻¹ * uf p ∈ J ⊓ U := mul_mem (inv_mem hu) (huf p)
    have hkeq : u⁻¹ * uf p = j * (jf p : G)⁻¹ := by
      calc u⁻¹ * uf p = u⁻¹ * (uf p * jf p) * (jf p : G)⁻¹ := by group
        _ = u⁻¹ * (u * j) * (jf p : G)⁻¹ := by rw [hjf p, he]
        _ = j * (jf p : G)⁻¹ := by group
    have hkJ : u⁻¹ * uf p ∈ J₁ := by
      rw [hkeq]
      exact mul_mem j.2 (inv_mem (jf p).2)
    let k : J₁ := ⟨_, hkJ⟩
    have hkk : k * jf p = j := Subtype.ext (by
      show u⁻¹ * uf p * (jf p : G) = j
      rw [mul_assoc, hjf p, ← he]
      group)
    have hNk : (normalizedOperator η U) (u⁻¹ * uf p) = η k := hS.normalizedOperator_of_mem (j := k) hk.2
    have e1 : (normalizedOperator η U) (uf p) = normalizedOperator η U u ∘ₗ η k := by
      rw [← hNk, ← hS.normalizedOperator_mul hu hk, mul_inv_cancel_left]
    show (normalizedOperator η U) (uf p) ∘ₗ η (jf p) = normalizedOperator η U u ∘ₗ η j
    rw [e1, LinearMap.comp_assoc, ← hkk, map_mul]
    rfl
  have hmul : ∀ p q : ((J ⊓ U) ⊔ J₁ : Subgroup G), f (p * q) = f p ∘ₗ f q := by
    intro p q
    have hu := huf p
    have hu' := huf q
    let k : J₁ := ⟨(uf q)⁻¹ * jf p * uf q, hS.conj_inv_mem hu'.1 (jf p)⟩
    have he : uf p * uf q * ((k * jf q : J₁) : G) = ((p * q : ((J ⊓ U) ⊔ J₁ : Subgroup G)) : G) := by
      show uf p * uf q * ((uf q)⁻¹ * (jf p : G) * uf q * (jf q : G)) = (p : G) * (q : G)
      rw [← hjf p, ← hjf q]
      group
    rw [hwd (p * q) _ (mul_mem hu hu') (k * jf q) he, hS.normalizedOperator_mul hu hu', map_mul]
    have hnk := (hS.normalizedOperator_spec hu').1 k (jf p)
      (by show (jf p : G) = uf q * ((uf q)⁻¹ * jf p * uf q) * (uf q)⁻¹; group)
    ext w
    show (normalizedOperator η U) (uf p) ((normalizedOperator η U) (uf q) (η k (η (jf q) w))) = (normalizedOperator η U) (uf p) (η (jf p) ((normalizedOperator η U) (uf q) (η (jf q) w)))
    rw [hnk]
  have hone : f 1 = 1 := by
    rw [hwd 1 1 ⟨J.one_mem, U.one_mem⟩ 1 (by simp), hS.normalizedOperator_one, map_one]
    rfl
  let κP : Representation ℂ ((J ⊓ U) ⊔ J₁ : Subgroup G) W :=
    { toFun := f
      map_one' := hone
      map_mul' := fun p q => hmul p q }
  refine ⟨κP, fun j => ?_, fun u hu => ?_, fun p => ?_⟩
  · change f _ = η j
    rw [hwd _ 1 ⟨J.one_mem, U.one_mem⟩ j (by simp), hS.normalizedOperator_one,
      LinearMap.id_comp]
  · change f _ = normalizedOperator η U u
    rw [hwd _ u hu 1 (by simp), map_one]
    rfl
  · change IsNormalizingOperator η p ((normalizedOperator η U) (uf p) ∘ₗ η (jf p))
    have h := (hS.normalizedOperator_spec (huf p)).1.comp (isNormalizingOperator_self (jf p))
      (fun j => (Subgroup.mul_mem _ (Subgroup.mul_mem _ (jf p).2 j.2) (inv_mem (jf p).2)))
    rwa [hjf p] at h

end HeisenbergIwahoriSetting

section CoprimeExtension

variable [FiniteDimensional ℂ W] {J₁ J P : Subgroup G}

omit [FiniteDimensional ℂ W] in
/-- The operators `κ(g)` of a representation `κ` of `J` extending `η` normalize `η`. -/
theorem isNormalizingOperator_of_extension (hle : J₁ ≤ J) {η : Representation ℂ J₁ W}
    (κ : Representation ℂ J W) (hκ : κ.comp (Subgroup.inclusion hle) = η) (g : J) :
    IsNormalizingOperator η g (κ g) := by
  intro j j' h w
  have hrel : g * Subgroup.inclusion hle j = Subgroup.inclusion hle j' * g :=
    Subtype.ext (by
      show (g : G) * j = j' * g
      rw [h]
      group)
  rw [← hκ]
  change κ g (κ (Subgroup.inclusion hle j) w) = κ (Subgroup.inclusion hle j') (κ g w)
  rw [← Module.End.mul_apply, ← map_mul, hrel, map_mul, Module.End.mul_apply]

/-- **Coprime extension, ambient form.** Let `J₁ ≤ J` with `J` normalizing `J₁`, let `η` be an
irreducible representation of `J₁` on a finite-dimensional space such that every `g ∈ J` has a
nonzero normalizing operator, and let `η` extend to a subgroup `J₁ ≤ P ≤ J` whose index in `J` is
finite and prime to `dim η · a`, where `det η(j)^a = 1` for all `j ∈ J₁`. Then `η` extends to
`J`. -/
theorem exists_extension_of_coprime_index (hle : J₁ ≤ J)
    (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁) (hJ₁P : J₁ ≤ P) (hPJ : P ≤ J)
    (η : Representation ℂ J₁ W) [η.IsIrreducible]
    (hinv : ∀ g ∈ J, ∃ T : W →ₗ[ℂ] W, T ≠ 0 ∧ IsNormalizingOperator η g T)
    (κP : Representation ℂ P W) (hκP : κP.comp (Subgroup.inclusion hJ₁P) = η) (a : ℕ)
    (hdet : ∀ j : J₁, LinearMap.det (η j) ^ a = 1) (hfin : P.relIndex J ≠ 0)
    (hcop : (P.relIndex J).Coprime (Module.finrank ℂ W * a)) :
    ∃ κ : Representation ℂ J W, κ.comp (Subgroup.inclusion hle) = η := by
  classical
  let N : Subgroup J := J₁.subgroupOf J
  have : N.Normal := ⟨fun n hn g => hnorm g g.2 n hn⟩
  let P' : Subgroup J := P.subgroupOf J
  have : P'.FiniteIndex := ⟨hfin⟩
  have hNP : N ≤ P' := fun n hn => hJ₁P hn
  let eN : N ≃* J₁ := Subgroup.subgroupOfEquivOfLe hle
  let eP : P' ≃* P := Subgroup.subgroupOfEquivOfLe hPJ
  let ηN : Representation ℂ N W := η.comp eN.toMonoidHom
  have : ηN.IsIrreducible := isIrreducible_comp_mulEquiv η eN inferInstance
  have hinvN : ∀ g : J, Nonempty (ηN.Equiv (ηN.comp (MulAut.conjNormal g).toMonoidHom)) := by
    intro g
    obtain ⟨T, hT0, hT⟩ := hinv g g.2
    have hg : ∀ j : J₁, (g : G) * j * (g : G)⁻¹ ∈ J₁ := fun j => hnorm g g.2 j j.2
    let e := LinearEquiv.ofBijective T (hT.bijective hg hT0)
    refine ⟨Representation.Equiv.mk e (fun n => ?_)⟩
    ext w
    exact hT (eN n) (eN (MulAut.conjNormal g n)) rfl w
  let ηP : Representation ℂ P' W := κP.comp eP.toMonoidHom
  have hηP : ηP.comp (Subgroup.inclusion hNP) = ηN := by
    apply MonoidHom.ext
    intro n
    have : eP (Subgroup.inclusion hNP n) = Subgroup.inclusion hJ₁P (eN n) := Subtype.ext rfl
    change κP (eP (Subgroup.inclusion hNP n)) = η (eN n)
    rw [this, ← hκP]
    rfl
  obtain ⟨κ, hκ⟩ := coprimeRepresentationExtension J N P' hNP W ηN hinvN ⟨ηP, hηP⟩ a
    (fun n => hdet (eN n)) hcop
  refine ⟨κ, MonoidHom.ext fun j => ?_⟩
  have h := congrArg (fun r : Representation ℂ N W => r (eN.symm j)) hκ
  change κ (Subgroup.inclusion hle j) = η (eN (eN.symm j)) at h
  rw [MulEquiv.apply_symm_apply] at h
  exact h

/-- **The comparison character.** Let `W` be finite-dimensional, `J₁ ≤ P ≤ J` with `J`
normalizing `J₁`, and `η` irreducible. If `κ` extends `η` to `J` and `κP` extends `η` to `P` by
normalizing operators, then `κ(p) = φ(p) κP(p)` for a character `φ` of `P` trivial on `J₁`. -/
theorem exists_comparison_character (hle : J₁ ≤ J) (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁)
    (hJ₁P : J₁ ≤ P) (hPJ : P ≤ J) {η : Representation ℂ J₁ W} [η.IsIrreducible]
    (κ : Representation ℂ J W) (hκ : κ.comp (Subgroup.inclusion hle) = η)
    (κP : Representation ℂ P W) (hκP : κP.comp (Subgroup.inclusion hJ₁P) = η)
    (hκPn : ∀ p : P, IsNormalizingOperator η p (κP p)) :
    ∃ φ : P →* ℂˣ, (∀ p : P, κ (Subgroup.inclusion hPJ p) = (φ p : ℂ) • κP p) ∧
      ∀ j : J₁, φ (Subgroup.inclusion hJ₁P j) = 1 := by
  classical
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ J₁) η.asModule
  have hex : ∀ p : P, ∃ c : ℂ, κ (Subgroup.inclusion hPJ p) = c • κP p := fun p =>
    (hκPn p).exists_eq_smul (fun j => hnorm p (hPJ p.2) j j.2) (representation_apply_ne_zero _ p)
      (isNormalizingOperator_of_extension hle κ hκ (Subgroup.inclusion hPJ p))
  choose c hc using hex
  have hc0 : ∀ p, c p ≠ 0 := by
    intro p h0
    have h := hc p
    rw [h0, zero_smul] at h
    exact representation_apply_ne_zero κ _ h
  have hc1 : ∀ p q : P, c (p * q) = c p * c q := by
    intro p q
    apply smul_left_cancel_of_ne_zero (representation_apply_ne_zero κP (p * q))
    rw [← hc, map_mul κP, ← smul_mul_smul_comm, ← hc, ← hc, ← map_mul, ← map_mul]
  refine ⟨{ toFun := fun p => Units.mk0 (c p) (hc0 p), map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · apply Units.ext
    show c 1 = 1
    apply smul_left_cancel_of_ne_zero (representation_apply_ne_zero κP 1)
    rw [← hc]
    simp only [map_one, one_smul]
  · intro p q
    apply Units.ext
    exact hc1 p q
  · intro p
    exact hc p
  · intro j
    apply Units.ext
    show c _ = 1
    apply smul_left_cancel_of_ne_zero (representation_apply_ne_zero κP (Subgroup.inclusion hJ₁P j))
    rw [← hc, one_smul]
    have e1 : Subgroup.inclusion hPJ (Subgroup.inclusion hJ₁P j) = Subgroup.inclusion hle j :=
      Subtype.ext rfl
    rw [e1]
    change (κ.comp (Subgroup.inclusion hle)) j = (κP.comp (Subgroup.inclusion hJ₁P)) j
    rw [hκ, hκP]

end CoprimeExtension

section Twist

variable {Γ : Type*} [Group Γ]

/-- The twist `g ↦ χ(g) κ(g)` of a representation `κ` by a character `χ`. -/
def twistByCharacter (κ : Representation ℂ Γ W) (χ : Γ →* ℂˣ) : Representation ℂ Γ W where
  toFun g := (χ g : ℂ) • κ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul κ, map_mul χ, Units.val_mul, smul_mul_smul_comm]

theorem twistByCharacter_apply (κ : Representation ℂ Γ W) (χ : Γ →* ℂˣ) (g : Γ) :
    twistByCharacter κ χ g = (χ g : ℂ) • κ g :=
  rfl

end Twist

section IndexTwo

variable {J₁ J P : Subgroup G}

/-- Let `J` normalize `J₁ ≤ P`, with `[P : J₁] = 2`. A character `φ` of `P` trivial on `J₁`
satisfies `φ(q) = φ(p)` for `p, q ∈ P` with `q = g p g⁻¹` for some `g ∈ J`. -/
theorem character_conj_eq_of_index_two (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁)
    (hJ₁P : J₁ ≤ P) (φ : P →* ℂˣ) (hφ1 : ∀ j : J₁, φ (Subgroup.inclusion hJ₁P j) = 1)
    (h2 : J₁.relIndex P = 2) {g : G} (hg : g ∈ J) (p q : P) (hq : (q : G) = g * p * g⁻¹) :
    φ q = φ p := by
  have hφN : ∀ r : P, (r : G) ∈ J₁ → φ r = 1 := fun r hr => hφ1 ⟨r, hr⟩
  have hN2 : (J₁.subgroupOf P).index = 2 := h2
  by_cases hp : (p : G) ∈ J₁
  · have hq' : (q : G) ∈ J₁ := by
      rw [hq]
      exact hnorm g hg _ hp
    rw [hφN p hp, hφN q hq']
  · have hq' : (q : G) ∉ J₁ := by
      intro hqJ
      apply hp
      have h := hnorm g⁻¹ (J.inv_mem hg) _ hqJ
      rwa [hq, show g⁻¹ * (g * (p : G) * g⁻¹) * g⁻¹⁻¹ = p by group] at h
    have hmem : p⁻¹ * q ∈ J₁.subgroupOf P := by
      rw [Subgroup.mul_mem_iff_of_index_two hN2, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf]
      simp only [Subgroup.coe_inv, inv_mem_iff]
      exact iff_of_false hp hq'
    have h1 := hφN _ (Subgroup.mem_subgroupOf.mp hmem)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm

/-- **Extending a character from an index-two overgroup.** Let `J` normalize `J₁` and let
`J₁ ≤ P ≤ J` with `[P : J₁] = 2` and `[J : P]` odd. Then every character of `P` trivial on `J₁`
extends to a character of `J`. -/
theorem exists_character_extension_of_index_two (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁)
    (hJ₁P : J₁ ≤ P) (hPJ : P ≤ J) (φ : P →* ℂˣ)
    (hφ1 : ∀ j : J₁, φ (Subgroup.inclusion hJ₁P j) = 1) (h2 : J₁.relIndex P = 2)
    (hcop : (P.relIndex J).Coprime 2) :
    ∃ Φ : J →* ℂˣ, ∀ p : P, Φ (Subgroup.inclusion hPJ p) = φ p := by
  let H : Subgroup J := P.subgroupOf J
  have hHi : H.index = P.relIndex J := rfl
  have hfin : H.index ≠ 0 := by
    intro h0
    rw [hHi] at h0
    rw [h0] at hcop
    exact absurd hcop (by decide)
  have : H.FiniteIndex := ⟨hfin⟩
  let eP : H ≃* P := Subgroup.subgroupOfEquivOfLe hPJ
  let χ : H →* ℂˣ := φ.comp eP.toMonoidHom
  have hN2 : (J₁.subgroupOf P).index = 2 := h2
  have hχ : ∀ (y : J) (x : H) (h : y * x.val * y⁻¹ ∈ H), χ ⟨_, h⟩ = χ x := by
    intro y x h
    exact character_conj_eq_of_index_two hnorm hJ₁P φ hφ1 h2 y.2 (eP x) (eP ⟨_, h⟩) rfl
  have hm : ∀ x : H, χ x ^ 2 = 1 := by
    intro x
    rw [← map_pow]
    have hsq := Subgroup.sq_mem_of_index_two hN2 (eP x)
    exact hφ1 ⟨_, hsq⟩
  obtain ⟨ψ, hψ⟩ := exists_character_extension_of_coprime_index χ hχ 2 hm (hHi ▸ hcop)
  refine ⟨ψ, fun p => ?_⟩
  have h := congrArg (fun f : H →* ℂˣ => f ⟨Subgroup.inclusion hPJ p, p.2⟩) hψ
  exact h

end IndexTwo

section LowerFixed

variable {J₁ J L U : Subgroup G}

/-- **Fixed vectors of the lower part via a Weyl element.** Let `J₁ ≤ J` with `J` normalizing
`J₁`. If `κ` extends `η` to `J`, `κ(J ∩ U)` fixes `η^{J₁ ∩ U}`, and `w₀ ∈ J` satisfies
`w₀ U w₀⁻¹ ⊆ L` and `w₀⁻¹ L w₀ ⊆ U`, then `κ(J ∩ L)` fixes `η^{J₁ ∩ L}`. -/
theorem fixedSubspace_lower_le (hle : J₁ ≤ J) (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁)
    {η : Representation ℂ J₁ W} (κ : Representation ℂ J W)
    (hκ : κ.comp (Subgroup.inclusion hle) = η) (hU : fixedSubspace η U ≤ fixedSubspace κ U)
    {w₀ : G} (hw₀ : w₀ ∈ J) (hw₀U : ∀ u ∈ U, w₀ * u * w₀⁻¹ ∈ L)
    (hw₀L : ∀ l ∈ L, w₀⁻¹ * l * w₀ ∈ U) : fixedSubspace η L ≤ fixedSubspace κ L := by
  intro y hy k hk
  let a : J := ⟨w₀, hw₀⟩
  have hz : κ a⁻¹ y ∈ fixedSubspace η U := by
    refine (isNormalizingOperator_of_extension hle κ hκ a⁻¹).mapsTo_fixedSubspace
      (fun u hu => ?_) (fun j => ?_) hy
    · simpa using hw₀U u hu
    · simpa using hnorm w₀ hw₀ j j.2
  let k' : J := a⁻¹ * k * a
  have hk' : (k' : G) ∈ U := hw₀L k hk
  have hkk : k = a * k' * a⁻¹ := by
    simp only [k']
    group
  rw [hkk, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hU hz k' hk',
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end LowerFixed

/-- **Doubling data for the upper part.** `J ∩ U` lies in the subgroup generated by `J₁ ∩ U` and
a set `Sg` of elements `s ∈ J`, each lying in a subgroup `U' ≤ U` of a second Iwahori-type
factorization
`J₁ = (J₁ ∩ L')(J₁ ∩ M')(J₁ ∩ U')` with `θ` trivial on `H₁ ∩ L'` and `H₁ ∩ U'`, such that
`s = (ℓ₁ s ℓ₁⁻¹)(ℓ₂ s ℓ₂⁻¹) j` for some `ℓ₁, ℓ₂ ∈ J ∩ M'` and `j ∈ J₁`. -/
def IsUpperDoubling (J₁ J H₁ U : Subgroup G) (θ : H₁ →* ℂˣ) : Prop :=
  ∃ Sg : Set G, J ⊓ U ≤ Subgroup.closure (Sg ∪ ↑(J₁ ⊓ U)) ∧ ∀ s ∈ Sg, s ∈ J ∧
    ∃ L' M' U' : Subgroup G, IsIwahoriFactorization J₁ L' M' U' ∧
      (∀ h : H₁, (h : G) ∈ L' → θ h = 1) ∧ (∀ h : H₁, (h : G) ∈ U' → θ h = 1) ∧ U' ≤ U ∧
      s ∈ U' ∧ ∃ ℓ₁ ∈ J ⊓ M', ∃ ℓ₂ ∈ J ⊓ M', ∃ j ∈ J₁,
        s = ℓ₁ * s * ℓ₁⁻¹ * (ℓ₂ * s * ℓ₂⁻¹) * j

namespace HeisenbergIwahoriSetting

variable [FiniteDimensional ℂ W] {J₁ J H₁ L M U : Subgroup G} {η : Representation ℂ J₁ W}
  {θ : H₁ →* ℂˣ} (hS : HeisenbergIwahoriSetting J₁ J H₁ L M U η θ)

include hS

/-- In a Heisenberg–Iwahori setting, let `J₁ = (J₁ ∩ L')(J₁ ∩ M')(J₁ ∩ U')` be a second
Iwahori-type factorization with `θ` trivial on `H₁ ∩ L'` and `H₁ ∩ U'`, and with `U' ≤ U`. For
`x ∈ J ∩ U'` the normalized operator `S_x` is the identity on the larger space `η^{J₁ ∩ U'}`. -/
theorem normalizedOperator_apply_of_le {L' M' U' : Subgroup G}
    (hI' : IsIwahoriFactorization J₁ L' M' U') (hθL' : ∀ h : H₁, (h : G) ∈ L' → θ h = 1)
    (hθU' : ∀ h : H₁, (h : G) ∈ U' → θ h = 1) (hU' : U' ≤ U) {x : G} (hx : x ∈ J ⊓ U')
    {y : W} (hy : y ∈ fixedSubspace η U') : normalizedOperator η U x y = y := by
  have hxU : x ∈ J ⊓ U := ⟨hx.1, hU' hx.2⟩
  obtain ⟨hN, hNX⟩ := hS.normalizedOperator_spec hxU
  have hY : ∀ z ∈ fixedSubspace η U', normalizedOperator η U x z ∈ fixedSubspace η U' :=
    fun z hz => hN.mem_fixedSubspace
      (fun k hk => U'.mul_mem (U'.mul_mem (U'.inv_mem hx.2) hk) hx.2) (hS.conj_inv_mem hx.1) hz
  obtain ⟨c, hc⟩ := hS.heisenberg.exists_eq_smul_on_fixedSubspace hI' hθL' hθU' _ hY
    (fun m hm z hz =>
      hN.commute_on_fixedSubspace hx.2 (hS.conj_mem hx.1) hI'.conj_upper m hm (hY z hz))
  obtain ⟨z, hz, hz0⟩ := hS.exists_mem_fixedSubspace_ne_zero
  have hzY : z ∈ fixedSubspace η U' := fun j hj => hz j (hU' hj)
  have hc1 : c = 1 := by
    have h := hc z hzY
    rw [hNX z hz] at h
    have h' : (1 : ℂ) • z = c • z := by rw [one_smul]; exact h
    exact (smul_left_injective ℂ hz0 h').symm
  rw [hc y hy, hc1, one_smul]

variable {κP : Representation ℂ ((J ⊓ U) ⊔ J₁ : Subgroup G) W}
  (hκPu : ∀ (u : G) (hu : u ∈ J ⊓ U),
    κP ⟨u, Subgroup.mem_sup_left hu⟩ = normalizedOperator η U u)
  {κ₀ : Representation ℂ J W} (hκ₀ : κ₀.comp (Subgroup.inclusion hS.le) = η)
  {φ : ((J ⊓ U) ⊔ J₁ : Subgroup G) →* ℂˣ}
  (hφ : ∀ p, κ₀ (Subgroup.inclusion hS.sup_le_of_setting p) = (φ p : ℂ) • κP p)
  (hφ1 : ∀ j : J₁, φ (Subgroup.inclusion le_sup_right j) = 1)

include hκPu hφ in
/-- In a Heisenberg–Iwahori setting, let `κP` be a representation of `P = (J ∩ U) ⊔ J₁` with
`κP(u) = S_u` for `u ∈ J ∩ U`, and let `κ₀(p) = φ(p) κP(p)` for `p ∈ P`. For a second
factorization `(L', M', U')` as in `normalizedOperator_apply_of_le`, the operator `κ₀(x)`,
`x ∈ J ∩ U'`, acts on `η^{J₁ ∩ U'}` by the scalar `φ(x)`. -/
theorem comparison_apply {L' M' U' : Subgroup G} (hI' : IsIwahoriFactorization J₁ L' M' U')
    (hθL' : ∀ h : H₁, (h : G) ∈ L' → θ h = 1) (hθU' : ∀ h : H₁, (h : G) ∈ U' → θ h = 1)
    (hU' : U' ≤ U) {x : G} (hx : x ∈ J ⊓ U') (hxP : x ∈ (J ⊓ U) ⊔ J₁) {y : W}
    (hy : y ∈ fixedSubspace η U') : κ₀ ⟨x, hx.1⟩ y = (φ ⟨x, hxP⟩ : ℂ) • y := by
  have hxU : x ∈ J ⊓ U := ⟨hx.1, hU' hx.2⟩
  have h := hφ ⟨x, hxP⟩
  have e : Subgroup.inclusion hS.sup_le_of_setting ⟨x, hxP⟩ = ⟨x, hx.1⟩ := rfl
  rw [e] at h
  rw [h, LinearMap.smul_apply, hκPu x hxU,
    hS.normalizedOperator_apply_of_le hI' hθL' hθU' hU' hx hy]

include hκPu hκ₀ hφ in
/-- In the situation of `comparison_apply`, assume moreover that `κ₀` is a representation of `J`
extending `η`. Then `φ(ℓ x ℓ⁻¹) = φ(x)` for `ℓ ∈ J ∩ M'` and `x ∈ J ∩ U'`. -/
theorem comparison_conj {L' M' U' : Subgroup G} (hI' : IsIwahoriFactorization J₁ L' M' U')
    (hθL' : ∀ h : H₁, (h : G) ∈ L' → θ h = 1) (hθU' : ∀ h : H₁, (h : G) ∈ U' → θ h = 1)
    (hU' : U' ≤ U) {ℓ : G} (hℓ : ℓ ∈ J ⊓ M') {x : G} (hx : x ∈ J ⊓ U')
    (hxP : x ∈ (J ⊓ U) ⊔ J₁) (hcP : ℓ * x * ℓ⁻¹ ∈ (J ⊓ U) ⊔ J₁) :
    φ ⟨ℓ * x * ℓ⁻¹, hcP⟩ = φ ⟨x, hxP⟩ := by
  have hc : ℓ * x * ℓ⁻¹ ∈ J ⊓ U' :=
    ⟨J.mul_mem (J.mul_mem hℓ.1 hx.1) (J.inv_mem hℓ.1), by
      simpa using hI'.conj_upper ℓ⁻¹ (M'.inv_mem hℓ.2) x hx.2⟩
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hS.heisenberg.fixedSubspace_ne_bot U' hθU')
  let a : J := ⟨ℓ, hℓ.1⟩
  have hay : κ₀ a⁻¹ y ∈ fixedSubspace η U' := by
    refine (isNormalizingOperator_of_extension hS.le κ₀ hκ₀ a⁻¹).mem_fixedSubspace
      (fun k hk => ?_) (fun j => ?_) hy
    · simpa using hI'.conj_upper ℓ⁻¹ (M'.inv_mem hℓ.2) k hk
    · simpa using hS.conj_mem hℓ.1 j
  have e : (⟨ℓ * x * ℓ⁻¹, hc.1⟩ : J) = a * ⟨x, hx.1⟩ * a⁻¹ := rfl
  have h1 := hS.comparison_apply hκPu hφ hI' hθL' hθU' hU' hc hcP hy
  rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    hS.comparison_apply hκPu hφ hI' hθL' hθU' hU' hx hxP hay, map_smul,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
  exact Units.ext (smul_left_injective ℂ hy0 h1.symm)

include hκPu hκ₀ hφ hφ1 in
/-- **Doubling kills the comparison character.** In the situation of `comparison_conj`, let `φ`
be trivial on `J₁`. If `s ∈ J ∩ U'` satisfies `s = (ℓ₁ s ℓ₁⁻¹)(ℓ₂ s ℓ₂⁻¹) j` with
`ℓ₁, ℓ₂ ∈ J ∩ M'` and `j ∈ J₁`, then `φ(s) = φ(s)²`, so `φ(s) = 1`. -/
theorem comparison_eq_one_of_doubling {L' M' U' : Subgroup G}
    (hI' : IsIwahoriFactorization J₁ L' M' U') (hθL' : ∀ h : H₁, (h : G) ∈ L' → θ h = 1)
    (hθU' : ∀ h : H₁, (h : G) ∈ U' → θ h = 1) (hU' : U' ≤ U) {s : G} (hs : s ∈ J ⊓ U')
    {ℓ₁ ℓ₂ : G} (hℓ₁ : ℓ₁ ∈ J ⊓ M') (hℓ₂ : ℓ₂ ∈ J ⊓ M') {j : G} (hj : j ∈ J₁)
    (he : s = ℓ₁ * s * ℓ₁⁻¹ * (ℓ₂ * s * ℓ₂⁻¹) * j) (hsP : s ∈ (J ⊓ U) ⊔ J₁) :
    φ ⟨s, hsP⟩ = 1 := by
  have hcP : ∀ {ℓ : G}, ℓ ∈ J ⊓ M' → ℓ * s * ℓ⁻¹ ∈ (J ⊓ U) ⊔ J₁ := fun hℓ =>
    Subgroup.mem_sup_left ⟨J.mul_mem (J.mul_mem hℓ.1 hs.1) (J.inv_mem hℓ.1),
      hU' (by simpa using hI'.conj_upper _ (M'.inv_mem hℓ.2) s hs.2)⟩
  have hjP : j ∈ (J ⊓ U) ⊔ J₁ := Subgroup.mem_sup_right hj
  have hprod : (⟨s, hsP⟩ : ((J ⊓ U) ⊔ J₁ : Subgroup G)) =
      ⟨_, hcP hℓ₁⟩ * ⟨_, hcP hℓ₂⟩ * ⟨j, hjP⟩ := Subtype.ext he
  have hφj : φ ⟨j, hjP⟩ = 1 := hφ1 ⟨j, hj⟩
  have h := congrArg φ hprod
  rw [map_mul, map_mul, hφj, mul_one,
    hS.comparison_conj hκPu hκ₀ hφ hI' hθL' hθU' hU' hℓ₁ hs hsP (hcP hℓ₁),
    hS.comparison_conj hκPu hκ₀ hφ hI' hθL' hθU' hU' hℓ₂ hs hsP (hcP hℓ₂)] at h
  exact mul_left_cancel (a := φ ⟨s, hsP⟩) (by rw [mul_one]; exact h.symm)

include hκPu hκ₀ hφ hφ1 in
/-- In the situation of `comparison_conj`, let `φ` be trivial on `J₁`. If the upper part has
doubling data (`IsUpperDoubling`), then `φ` is trivial on all of `(J ∩ U) ⊔ J₁`. -/
theorem comparison_eq_one_of_isUpperDoubling (hD : IsUpperDoubling J₁ J H₁ U θ)
    (p : ((J ⊓ U) ⊔ J₁ : Subgroup G)) : φ p = 1 := by
  obtain ⟨Sg, hgen, hSg⟩ := hD
  let K : Subgroup G := φ.ker.map ((J ⊓ U) ⊔ J₁).subtype
  have hmemK : ∀ (g : G) (hg : g ∈ (J ⊓ U) ⊔ J₁), φ ⟨g, hg⟩ = 1 → g ∈ K :=
    fun g hg h1 => ⟨⟨g, hg⟩, h1, rfl⟩
  have hJ₁K : J₁ ≤ K := fun j hj => hmemK j (Subgroup.mem_sup_right hj) (hφ1 ⟨j, hj⟩)
  have hcl : Subgroup.closure (Sg ∪ ↑(J₁ ⊓ U)) ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · obtain ⟨hgJ, L', M', U', hI', hθL', hθU', hU', hgU', ℓ₁, hℓ₁, ℓ₂, hℓ₂, j, hj, he⟩ :=
        hSg g hg
      have hgP : g ∈ (J ⊓ U) ⊔ J₁ := Subgroup.mem_sup_left ⟨hgJ, hU' hgU'⟩
      exact hmemK g hgP (hS.comparison_eq_one_of_doubling hκPu hκ₀ hφ hφ1 hI' hθL' hθU' hU'
        ⟨hgJ, hgU'⟩ hℓ₁ hℓ₂ hj he hgP)
    · exact hJ₁K hg.1
  have hPK : (J ⊓ U) ⊔ J₁ ≤ K := sup_le (hgen.trans hcl) hJ₁K
  obtain ⟨q, hq, hqp⟩ := hPK p.2
  have : q = p := Subtype.ext hqp
  rw [← this]
  exact hq

/-- **Extension with prescribed fixed vectors.** In a Heisenberg–Iwahori setting on a
finite-dimensional space `W`, let `det η(j)^a = 1` for all `j ∈ J₁` and let `P = (J ∩ U) J₁` have
finite index in `J` prime to `dim η · a`. Let `w₀ ∈ J` satisfy `w₀ U w₀⁻¹ ⊆ L` and
`w₀⁻¹ L w₀ ⊆ U`, and assume either doubling data for the upper part (`IsUpperDoubling`) or
`[P : J₁] = 2` with `[J : P]` odd. Then
`η` extends to a representation `κ` of `J` such that `κ(J ∩ U)` fixes `η^{J₁ ∩ U}` and
`κ(J ∩ L)` fixes `η^{J₁ ∩ L}`. -/
theorem exists_extension (a : ℕ) (hdet : ∀ j : J₁, LinearMap.det (η j) ^ a = 1)
    (hfin : ((J ⊓ U) ⊔ J₁).relIndex J ≠ 0)
    (hcop : (((J ⊓ U) ⊔ J₁).relIndex J).Coprime (Module.finrank ℂ W * a)) {w₀ : G}
    (hw₀ : w₀ ∈ J) (hw₀U : ∀ u ∈ U, w₀ * u * w₀⁻¹ ∈ L) (hw₀L : ∀ l ∈ L, w₀⁻¹ * l * w₀ ∈ U)
    (hF : IsUpperDoubling J₁ J H₁ U θ ∨
      (J₁.relIndex ((J ⊓ U) ⊔ J₁) = 2 ∧ (((J ⊓ U) ⊔ J₁).relIndex J).Coprime 2)) :
    ∃ κ : Representation ℂ J W, κ.comp (Subgroup.inclusion hS.le) = η ∧
      fixedSubspace η U ≤ fixedSubspace κ U ∧ fixedSubspace η L ≤ fixedSubspace κ L := by
  have := hS.heisenberg.irreducible
  have hPJ := hS.sup_le_of_setting
  obtain ⟨κP, hκPη, hκPu, hκPn⟩ := hS.exists_upperExtension
  have hκP : κP.comp (Subgroup.inclusion le_sup_right) = η := MonoidHom.ext hκPη
  obtain ⟨κ₀, hκ₀⟩ := exists_extension_of_coprime_index hS.le hS.normal le_sup_right hPJ η
    hS.stable κP hκP a hdet hfin hcop
  obtain ⟨φ, hφ, hφ1⟩ := exists_comparison_character hS.le hS.normal le_sup_right hPJ κ₀ hκ₀ κP
    hκP hκPn
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : J →* ℂˣ, ∀ p, Φ (Subgroup.inclusion hPJ p) = φ p := by
    rcases hF with hD | ⟨h2, h2cop⟩
    · exact ⟨1, fun p =>
        (hS.comparison_eq_one_of_isUpperDoubling hκPu hκ₀ hφ hφ1 hD p).symm⟩
    · exact exists_character_extension_of_index_two hS.normal le_sup_right hPJ φ hφ1 h2 h2cop
  let κ : Representation ℂ J W := twistByCharacter κ₀ Φ⁻¹
  have hκPeq : ∀ p, κ (Subgroup.inclusion hPJ p) = κP p := by
    intro p
    rw [twistByCharacter_apply, MonoidHom.inv_apply, hΦ, hφ, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  have hκη : κ.comp (Subgroup.inclusion hS.le) = η := by
    refine MonoidHom.ext fun j => ?_
    have e : Subgroup.inclusion hS.le j = Subgroup.inclusion hPJ (Subgroup.inclusion le_sup_right j) :=
      rfl
    change κ (Subgroup.inclusion hS.le j) = η j
    rw [e, hκPeq, hκPη]
  have hU : fixedSubspace η U ≤ fixedSubspace κ U := by
    intro y hy k hk
    have hkU : (k : G) ∈ J ⊓ U := ⟨k.2, hk⟩
    have e : k = Subgroup.inclusion hPJ ⟨k, Subgroup.mem_sup_left hkU⟩ := rfl
    rw [e, hκPeq, hκPu k hkU]
    exact (hS.normalizedOperator_spec hkU).2 y hy
  exact ⟨κ, hκη, hU, fixedSubspace_lower_le hS.le hS.normal κ hκη hU hw₀ hw₀U hw₀L⟩

end HeisenbergIwahoriSetting

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
