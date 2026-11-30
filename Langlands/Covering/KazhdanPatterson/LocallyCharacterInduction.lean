import Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension
import Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian
import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Exponents.SplitComponentWeights

/-! # Induction of locally-`ψ` representations from the stabilizer of `ψ` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation Langlands.FiniteRepresentation.Induction

universe uG uV

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Parts

variable {K : Type*} [Group K] {Y : Type*} [Group Y] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ K V) (j : Y →* K) (χ : Y →* ℂˣ)

/-- The `χ`-part `V^(χ)` of `π` along `j`: the vectors killed by a common power of all the
operators `π (j y) - χ y`. This is the Library's generalized character space
`fixedGeneralizedCharacterSpace π j χ ⊥` for the trivial subgroup, which fixes every vector. -/
def characterPart : Submodule ℂ V :=
  fixedGeneralizedCharacterSpace π j χ ⊥

theorem mem_characterPart {v : V} : v ∈ characterPart π j χ ↔
    ∃ m : ℕ, ∀ y : Y, ((π (j y) - algebraMap ℂ (Module.End ℂ V) (χ y)) ^ m) v = 0 := by
  rw [characterPart, mem_fixedGeneralizedCharacterSpace]
  simp only [Algebra.algebraMap_eq_smul_one]
  refine and_iff_right_of_imp fun _ => ?_
  rw [fixedVectors, Representation.mem_invariants]
  rintro ⟨g, hg⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp

/-- `π` is locally-`χ` along `j` exactly when its `χ`-part is the whole space. -/
theorem isLocallyCharacter_iff_characterPart_eq_top :
    IsLocallyCharacter π j χ ↔ characterPart π j χ = ⊤ := by
  rw [eq_top_iff]
  exact ⟨fun h v _ => (mem_characterPart π j χ).mpr (h v),
    fun h v => (mem_characterPart π j χ).mp (h Submodule.mem_top)⟩

/-- The `χ`-part lies in the simultaneous maximal generalized eigenspace of the `π (j y)`. -/
theorem characterPart_le_iInf_maxGenEigenspace :
    characterPart π j χ ≤ ⨅ y, Module.End.maxGenEigenspace (π (j y)) (χ y : ℂ) := by
  intro v hv
  obtain ⟨m, hm⟩ := (mem_characterPart π j χ).mp hv
  rw [Submodule.mem_iInf]
  intro y
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨m, by rw [← Algebra.algebraMap_eq_smul_one]; exact hm y⟩

/-- Parts of distinct characters meet only in `0`. -/
theorem disjoint_characterPart {χ χ' : Y →* ℂˣ} (h : χ ≠ χ') :
    Disjoint (characterPart π j χ) (characterPart π j χ') := by
  have h' : (fun y => (χ y : ℂ)) ≠ fun y => (χ' y : ℂ) := fun he =>
    h (MonoidHom.ext fun y => Units.ext (congrFun he y))
  exact (Module.End.disjoint_iInf_maxGenEigenspace (fun y => π (j y)) h').mono
    (characterPart_le_iInf_maxGenEigenspace π j χ) (characterPart_le_iInf_maxGenEigenspace π j χ')

/-- If the operators `π (j y)` commute, the parts of all characters are independent. -/
theorem iSupIndep_characterPart (hY : ∀ y y' : Y, Commute (j y) (j y')) :
    iSupIndep fun χ : Y →* ℂˣ => characterPart π j χ := by
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun y => π (j y)) (fun y y' μ => Module.End.mapsTo_maxGenEigenspace_of_comm
      ((hY y' y).map π) μ)
  have hinj : Function.Injective fun χ : Y →* ℂˣ => fun y => (χ y : ℂ) := fun χ χ' he =>
    MonoidHom.ext fun y => Units.ext (congrFun he y)
  exact (hind.comp hinj).mono fun χ => characterPart_le_iInf_maxGenEigenspace π j χ

/-- An intertwining map sends the `χ`-part into the `χ`-part. -/
theorem map_mem_characterPart {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π' : Representation ℂ K W} (f : π.IntertwiningMap π') {v : V}
    (hv : v ∈ characterPart π j χ) : f v ∈ characterPart π' j χ := by
  obtain ⟨m, hm⟩ := (mem_characterPart π j χ).mp hv
  refine (mem_characterPart π' j χ).mpr ⟨m, fun y => ?_⟩
  have hc : (π' (j y) - algebraMap ℂ (Module.End ℂ W) (χ y)) ∘ₗ f.toLinearMap =
      f.toLinearMap ∘ₗ (π (j y) - algebraMap ℂ (Module.End ℂ V) (χ y)) := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp, f.isIntertwining' (j y)]
    congr 1
    ext w
    simp [Module.algebraMap_end_apply]
  have hcm := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hc m) v
  simp only [LinearMap.comp_apply, hm y, map_zero] at hcm
  exact hcm

end Parts

section Restriction

variable {G : Type uG} [Group G] (H L : Subgroup G)
  (hLZ : L ≤ Subgroup.centralizer (H : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ψ : L →* ℂˣ)

/-- For `L` centralizing `H`, the `ψ`-part of the restriction to `L` of a representation `π` of
`G` is a subrepresentation of its restriction to `H`. -/
def restrictCharacterPart (π : Representation ℂ G V) : Subrepresentation (π.comp H.subtype) where
  toSubmodule := characterPart π L.subtype ψ
  apply_mem_toSubmodule h v := by
    intro hv
    obtain ⟨m, hm⟩ := (mem_characterPart π L.subtype ψ).mp hv
    refine (mem_characterPart π L.subtype ψ).mpr ⟨m, fun y => ?_⟩
    have hc : Commute (π h) (π (L.subtype y) - algebraMap ℂ (Module.End ℂ V) (ψ y)) :=
      ((Commute.map (hLZ y.property h h.property) π)).sub_right (Algebra.commutes _ _).symm
    change ((π (L.subtype y) - algebraMap ℂ (Module.End ℂ V) (ψ y)) ^ m) (π h v) = 0
    rw [← Module.End.mul_apply, ← (hc.pow_right m).eq, Module.End.mul_apply, hm y, map_zero]

variable {H L ψ}

/-- Coercion of the action of `(π (j y) - c) ^ m` on a subrepresentation. -/
theorem coe_subrep_sub_pow_apply {K : Type*} [Group K] {ρ : Representation ℂ K V}
    (P : Subrepresentation ρ) (g : K) (c : ℂ) (m : ℕ) (w : P.toSubmodule) :
    ((((P.toRepresentation g) - algebraMap ℂ (Module.End ℂ P.toSubmodule) c) ^ m) w : V) =
      ((ρ g - algebraMap ℂ (Module.End ℂ V) c) ^ m) (w : V) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

variable (hLH : L ≤ H)

include hLH in
/-- The `ψ`-part, as a representation of `H`, is locally-`ψ` along `L ≤ H`. -/
theorem isLocallyCharacter_restrictCharacterPart (π : Representation ℂ G V) :
    IsLocallyCharacter (restrictCharacterPart H L hLZ ψ π).toRepresentation
      (Subgroup.inclusion hLH) ψ := fun w => by
  obtain ⟨m, hm⟩ := (mem_characterPart π L.subtype ψ).mp w.property
  refine ⟨m, fun y => Subtype.ext ?_⟩
  rw [coe_subrep_sub_pow_apply]
  exact hm y

end Restriction

section Conjugation

variable {G : Type uG} [Group G] {L : Subgroup G} [L.Normal]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (ψ : L →* ℂˣ)

/-- `π g` maps the `ψ`-part into the part of the conjugate character `y ↦ ψ (g⁻¹ y g)`. -/
theorem apply_mem_characterPart_conj (g : G) {v : V}
    (hv : v ∈ characterPart π L.subtype ψ) :
    π g v ∈ characterPart π L.subtype (conjCharacter ψ g⁻¹) := by
  obtain ⟨m, hm⟩ := (mem_characterPart π L.subtype ψ).mp hv
  refine (mem_characterPart π L.subtype _).mpr ⟨m, fun y => ?_⟩
  set y' : L := MulAut.conjNormal g⁻¹ y
  have hsemi : SemiconjBy (π g) (π (L.subtype y') - algebraMap ℂ (Module.End ℂ V) (ψ y'))
      (π (L.subtype y) - algebraMap ℂ (Module.End ℂ V) (conjCharacter ψ g⁻¹ y)) := by
    rw [conjCharacter_apply]
    refine SemiconjBy.sub_right ?_ (Algebra.commutes _ _).symm
    change π g * π (L.subtype y') = π (L.subtype y) * π g
    rw [← map_mul, ← map_mul]
    congr 1
    change g * (g⁻¹ * (y : G) * g⁻¹⁻¹) = (y : G) * g
    group
  rw [← Module.End.mul_apply, ← (hsemi.pow_right m).eq, Module.End.mul_apply, hm y', map_zero]

/-- The translates `π g (V^(ψ))` lie in the parts of the conjugates of `ψ`. -/
theorem map_characterPart_le (g : G) :
    (characterPart π L.subtype ψ).map (π g) ≤ characterPart π L.subtype (conjCharacter ψ g⁻¹) := by
  rintro _ ⟨v, hv, rfl⟩
  exact apply_mem_characterPart_conj π ψ g hv

/-- Kaplan–Lapid–Zou §2 (for an abelian normal subgroup `L`): a representation `π` of `G` is
locally-`ψ`, for a character `ψ` of the subgroup `L`, if `V` is spanned by the translates
`π g (V^(ψ))`, `g ∈ G`, of the `ψ`-part of its restriction to `L`. -/
def IsLocallyCharacterOrbit : Prop :=
  ⨆ g : G, (characterPart π L.subtype ψ).map (π g) = ⊤

end Conjugation

section Coinduction

variable {G : Type uG} [Group G] (H : Subgroup G) {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ H V)

/-- On a coinduced function `f`, an element `y` with `x y x⁻¹ ∈ H` acts at `x` through
`τ (x y x⁻¹)`. -/
theorem coind_apply_eval (x y : G) (hy : x * y * x⁻¹ ∈ H) (f : coindV H.subtype τ) :
    (τ.coind H.subtype y f).1 x = τ ⟨x * y * x⁻¹, hy⟩ (f.1 x) := by
  have h := f.2 ⟨x * y * x⁻¹, hy⟩ x
  simp only [Subgroup.coe_subtype, inv_mul_cancel_right] at h
  exact h

theorem coind_sub_pow_apply_eval (x y : G) (hy : x * y * x⁻¹ ∈ H) (c : ℂ) (m : ℕ)
    (f : coindV H.subtype τ) :
    (((τ.coind H.subtype y - algebraMap ℂ (Module.End ℂ (coindV H.subtype τ)) c) ^ m) f).1 x =
      ((τ ⟨x * y * x⁻¹, hy⟩ - algebraMap ℂ (Module.End ℂ V) c) ^ m) (f.1 x) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply,
      coind_apply_eval H τ x y hy, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      Submodule.coe_smul, Pi.smul_apply]

theorem coind_sub_pow_extendByZero (h : H) (c : ℂ) (m : ℕ) (v : V) :
    ((τ.coind H.subtype (h : G) - algebraMap ℂ (Module.End ℂ (coindV H.subtype τ)) c) ^ m)
        (Clifford.extendByZero H τ v) =
      Clifford.extendByZero H τ (((τ h - algebraMap ℂ (Module.End ℂ V) c) ^ m) v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    have h1 : (τ.coind H.subtype (h : G) - algebraMap ℂ (Module.End ℂ (coindV H.subtype τ)) c)
        (Clifford.extendByZero H τ v) =
        Clifford.extendByZero H τ ((τ h - algebraMap ℂ (Module.End ℂ V) c) v) := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, Clifford.coind_extendByZero, map_sub, map_smul]
    rw [pow_succ, Module.End.mul_apply, h1, ih, ← Module.End.mul_apply, ← pow_succ]

end Coinduction

section Induction

variable {G : Type uG} [Group G] (H L : Subgroup G) [L.Normal]
  (hLH : L ≤ H) (hLZ : L ≤ Subgroup.centralizer (H : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ψ : L →* ℂˣ)

variable {H L}

include hLZ in
/-- Conjugation by an element of `H` fixes every character of `L`. -/
theorem conjCharacter_of_mem {h : G} (hh : h ∈ H) : conjCharacter ψ h = ψ := by
  refine MonoidHom.ext fun y => ?_
  rw [conjCharacter_apply]
  congr 1
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, hLZ y.property h hh, mul_inv_cancel_right]

include hLZ in
/-- When `L` centralizes `H`, the stabilizer `G_ψ` contains `H`; so `G_ψ ≤ H` means
`G_ψ = H`. -/
theorem le_characterStabilizer : H ≤ characterStabilizer L ψ := fun _ hh =>
  (mem_characterStabilizer ψ _).mpr (conjCharacter_of_mem hLZ ψ hh)

/-- Outside the stabilizer, conjugation moves `ψ`. -/
theorem conjCharacter_ne_of_not_mem (hψ : characterStabilizer L ψ ≤ H) {g : G} (hg : g ∉ H) :
    conjCharacter ψ g ≠ ψ := fun he =>
  hg (hψ ((mem_characterStabilizer ψ g).mpr he))

omit [L.Normal] in
include hLH hLZ in
/-- The elements of `L` commute with each other. -/
theorem commute_of_le_centralizer (y y' : L) : Commute (L.subtype y) (L.subtype y') :=
  hLZ y'.property y (hLH y.property)

variable (H)

omit [L.Normal] in
/-- Extension by zero of a vector in the `ψ`-part of `τ` lies in the `ψ`-part of the
coinduced representation. -/
theorem extendByZero_mem_characterPart (τ : Representation ℂ H V) {v : V}
    (hv : v ∈ characterPart τ (Subgroup.inclusion hLH) ψ) :
    Clifford.extendByZero H τ v ∈ characterPart (τ.coind H.subtype) L.subtype ψ := by
  obtain ⟨m, hm⟩ := (mem_characterPart τ (Subgroup.inclusion hLH) ψ).mp hv
  refine (mem_characterPart (τ.coind H.subtype) L.subtype ψ).mpr ⟨m, fun y => ?_⟩
  have := coind_sub_pow_extendByZero H τ (Subgroup.inclusion hLH y) (ψ y) m v
  change ((τ.coind H.subtype ((Subgroup.inclusion hLH y : H) : G) -
    algebraMap ℂ (Module.End ℂ (coindV H.subtype τ)) (ψ y)) ^ m)
      (Clifford.extendByZero H τ v) = 0
  rw [this, hm y, map_zero]

omit [L.Normal] in
/-- Kaplan–Lapid–Zou Lemma 3.3, first step: for `L ≤ H` and `H` of finite index, the
coinduction to `G` of a representation of `H` that is locally-`ψ` on `L` is locally-`ψ`
in the sense of `IsLocallyCharacterOrbit`. -/
theorem isLocallyCharacterOrbit_coind [H.FiniteIndex] (τ : Representation ℂ H V)
    (hτ : IsLocallyCharacter τ (Subgroup.inclusion hLH) ψ) :
    IsLocallyCharacterOrbit (τ.coind H.subtype) ψ := by
  rw [IsLocallyCharacterOrbit, eq_top_iff]
  intro f _
  rw [← Clifford.sum_coind_extendByZero f]
  refine Submodule.sum_mem _ fun q _ => ?_
  exact Submodule.mem_iSup_of_mem (q.out)⁻¹
    (Submodule.mem_map_of_mem (extendByZero_mem_characterPart H hLH ψ τ
      ((mem_characterPart τ (Subgroup.inclusion hLH) ψ).mpr (hτ _))))

variable {ψ}

/-- A coinduced function in the `ψ`-part vanishes outside `H` when `G_ψ ≤ H` and `τ` is
locally-`ψ`. -/
theorem coind_apply_eq_zero_of_mem_characterPart (hψ : characterStabilizer L ψ ≤ H)
    (τ : Representation ℂ H V) (hτ : IsLocallyCharacter τ (Subgroup.inclusion hLH) ψ)
    {f : coindV H.subtype τ} (hf : f ∈ characterPart (τ.coind H.subtype) L.subtype ψ)
    {x : G} (hx : x ∉ H) : f.1 x = 0 := by
  obtain ⟨m, hm⟩ := (mem_characterPart (τ.coind H.subtype) L.subtype ψ).mp hf
  have hconj : f.1 x ∈ characterPart τ (Subgroup.inclusion hLH) (conjCharacter ψ x⁻¹) := by
    refine (mem_characterPart τ (Subgroup.inclusion hLH) _).mpr ⟨m, fun y => ?_⟩
    set y' : L := MulAut.conjNormal x⁻¹ y
    have hy' : x * (y' : G) * x⁻¹ ∈ H := by
      have : x * (y' : G) * x⁻¹ = y := by
        change x * (x⁻¹ * (y : G) * x⁻¹⁻¹) * x⁻¹ = y
        group
      rw [this]
      exact hLH y.property
    have he := coind_sub_pow_apply_eval H τ x y' hy' (ψ y') m f
    have h0 : ((τ.coind H.subtype (y' : G) -
        algebraMap ℂ (Module.End ℂ (coindV H.subtype τ)) (ψ y')) ^ m) f = 0 := hm y'
    rw [h0] at he
    have hτy : (⟨x * (y' : G) * x⁻¹, hy'⟩ : H) = Subgroup.inclusion hLH y := by
      apply Subtype.ext
      change x * (x⁻¹ * (y : G) * x⁻¹⁻¹) * x⁻¹ = y
      group
    rw [hτy] at he
    rw [conjCharacter_apply]
    exact he.symm
  have hne : conjCharacter ψ x⁻¹ ≠ ψ :=
    conjCharacter_ne_of_not_mem ψ hψ (fun h => hx (by simpa using H.inv_mem h))
  exact (Submodule.disjoint_def.mp (disjoint_characterPart τ _ hne)) _ hconj
    ((mem_characterPart τ (Subgroup.inclusion hLH) ψ).mpr (hτ _))

/-- The inclusion of the `ψ`-part of the restriction of `π` to `H` into that restriction. -/
def restrictCharacterPartInclusion (π : Representation ℂ G V) :
    (restrictCharacterPart H L hLZ ψ π).toRepresentation.IntertwiningMap (π.comp H.subtype) :=
  (characterPart π L.subtype ψ).subtype.intertwiningMap_of_isIntertwiningMap _ _
    fun _ _ => rfl

/-- Evaluation at `1` on the `ψ`-part of the restriction of `Ind_H^G τ` to `H`: the Library's
evaluation at one `Langlands.Weil.InductionSemisimplicity.evaluationOne` composed with the
inclusion of the `ψ`-part. -/
def characterPartCoindEval (τ : Representation ℂ H V) :
    (restrictCharacterPart H L hLZ ψ (τ.coind H.subtype)).toRepresentation.IntertwiningMap τ :=
  (Langlands.Weil.InductionSemisimplicity.evaluationOne H τ).comp
    (restrictCharacterPartInclusion H hLZ (τ.coind H.subtype))

omit [L.Normal] in
theorem characterPartCoindEval_apply (τ : Representation ℂ H V)
    (f : (restrictCharacterPart H L hLZ ψ (τ.coind H.subtype)).toSubmodule) :
    characterPartCoindEval H hLZ τ f = f.1.1 1 := rfl

/-- Kaplan–Lapid–Zou Lemma 3.3: for a normal subgroup `L ≤ H` centralizing `H` with
`G_ψ ≤ H`, and `τ` locally-`ψ` on `L`, evaluation at `1` is an isomorphism from the `ψ`-part of
the restriction to `H` of the coinduction of `τ` onto `τ`. -/
def characterPartCoindEquiv (hψ : characterStabilizer L ψ ≤ H) (τ : Representation ℂ H V)
    (hτ : IsLocallyCharacter τ (Subgroup.inclusion hLH) ψ) :
    (restrictCharacterPart H L hLZ ψ (τ.coind H.subtype)).toRepresentation.Equiv τ :=
  (characterPartCoindEval H hLZ τ).ofBijective ⟨by
    rw [injective_iff_map_eq_zero]
    intro f hf
    rw [characterPartCoindEval_apply] at hf
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ H
    · have h := f.1.2 ⟨x, hx⟩ 1
      simp only [Subgroup.coe_subtype, mul_one] at h
      rw [h, hf, map_zero]
      rfl
    · exact coind_apply_eq_zero_of_mem_characterPart H hLH hψ τ hτ f.2 hx,
    fun v => ⟨⟨Clifford.extendByZero H τ v, extendByZero_mem_characterPart H hLH ψ τ
      ((mem_characterPart τ (Subgroup.inclusion hLH) ψ).mpr (hτ v))⟩,
      Clifford.extendByZero_apply_one v⟩⟩

@[simp]
theorem characterPartCoindEquiv_apply (hψ : characterStabilizer L ψ ≤ H)
    (τ : Representation ℂ H V) (hτ : IsLocallyCharacter τ (Subgroup.inclusion hLH) ψ)
    (f : (restrictCharacterPart H L hLZ ψ (τ.coind H.subtype)).toSubmodule) :
    characterPartCoindEquiv H hLH hLZ hψ τ hτ f = f.1.1 1 := rfl

end Induction

section Frobenius

variable {G : Type uG} [Group G] (H L : Subgroup G) [L.Normal]
  (hLH : L ≤ H) (hLZ : L ≤ Subgroup.centralizer (H : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ψ : L →* ℂˣ}
  (hψ : characterStabilizer L ψ ≤ H) (π : Representation ℂ G V)

/-- The sum of the translates `π g (V^(ψ))` with `g ∉ H`. -/
def outerTranslates (ψ : L →* ℂˣ) : Submodule ℂ V :=
  ⨆ (g : G) (_ : g ∉ H), (characterPart π L.subtype ψ).map (π g)

variable {H L π}

omit [L.Normal] in
theorem apply_mem_outerTranslates {g : G} (hg : g ∉ H) {w : V}
    (hw : w ∈ characterPart π L.subtype ψ) : π g w ∈ outerTranslates H L π ψ :=
  Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg (Submodule.mem_map_of_mem hw))

omit [L.Normal] in
theorem outerTranslates_le_comap (h : H) :
    outerTranslates H L π ψ ≤ (outerTranslates H L π ψ).comap (π h) := by
  refine iSup₂_le fun g hg => ?_
  rintro _ ⟨w, hw, rfl⟩
  change π h (π g w) ∈ outerTranslates H L π ψ
  rw [← Module.End.mul_apply, ← map_mul]
  refine apply_mem_outerTranslates (fun hhg => hg ?_) hw
  simpa using H.mul_mem (H.inv_mem h.property) hhg

include hψ in
theorem outerTranslates_le_iSup_ne :
    outerTranslates H L π ψ ≤ ⨆ (χ : L →* ℂˣ) (_ : χ ≠ ψ), characterPart π L.subtype χ := by
  refine iSup₂_le fun g hg => (map_characterPart_le π ψ g).trans ?_
  refine le_iSup₂_of_le (conjCharacter ψ g⁻¹) ?_ le_rfl
  exact conjCharacter_ne_of_not_mem ψ hψ (fun h => hg (by simpa using H.inv_mem h))

variable (H)

include hLH hLZ hψ in
theorem isCompl_characterPart_outerTranslates (hπ : IsLocallyCharacterOrbit π ψ) :
    IsCompl (characterPart π L.subtype ψ) (outerTranslates H L π ψ) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · have hind := iSupIndep_characterPart π L.subtype (commute_of_le_centralizer hLH hLZ)
    exact ((iSupIndep_def.mp hind) ψ).mono_right
      (outerTranslates_le_iSup_ne hψ)
  · rw [eq_top_iff, ← hπ]
    refine iSup_le fun g => ?_
    by_cases hg : g ∈ H
    · refine le_sup_of_le_left ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (restrictCharacterPart H L hLZ ψ π).apply_mem_toSubmodule ⟨g, hg⟩ hw
    · refine le_sup_of_le_right ?_
      rintro _ ⟨w, hw, rfl⟩
      exact apply_mem_outerTranslates hg hw

variable (hπ : IsLocallyCharacterOrbit π ψ)

/-- The projection of `V` onto `V^(ψ)` along the translates `π g (V^(ψ))`, `g ∉ H`. -/
def characterPartProjection : V →ₗ[ℂ] characterPart π L.subtype ψ :=
  (characterPart π L.subtype ψ).projectionOnto (outerTranslates H L π ψ)
    (isCompl_characterPart_outerTranslates H hLH hLZ hψ hπ)

theorem characterPartProjection_apply_of_mem {v : V} (hv : v ∈ characterPart π L.subtype ψ) :
    characterPartProjection H hLH hLZ hψ hπ v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hv

theorem characterPartProjection_apply_of_not_mem {g : G} (hg : g ∉ H) {w : V}
    (hw : w ∈ characterPart π L.subtype ψ) : characterPartProjection H hLH hLZ hψ hπ (π g w) = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff _).mpr (apply_mem_outerTranslates hg hw)

theorem characterPartProjection_apply_of_mem_outer {b : V}
    (hb : b ∈ outerTranslates H L π ψ) : characterPartProjection H hLH hLZ hψ hπ b = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff _).mpr hb

/-- The projection is `H`-equivariant. -/
theorem characterPartProjection_apply_apply (h : H) (v : V) :
    characterPartProjection H hLH hLZ hψ hπ (π h v) =
      (restrictCharacterPart H L hLZ ψ π).toRepresentation h
        (characterPartProjection H hLH hLZ hψ hπ v) := by
  apply Subtype.ext
  change (characterPartProjection H hLH hLZ hψ hπ (π h v) : V) =
    π h (characterPartProjection H hLH hLZ hψ hπ v : V)
  have hc := isCompl_characterPart_outerTranslates H hLH hLZ hψ hπ
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (hc.codisjoint.eq_top ▸ Submodule.mem_top : v ∈ characterPart π L.subtype ψ ⊔ _)
  have hha : π h a ∈ characterPart π L.subtype ψ :=
    (restrictCharacterPart H L hLZ ψ π).apply_mem_toSubmodule h ha
  have hhb : π h b ∈ outerTranslates H L π ψ := outerTranslates_le_comap h hb
  rw [map_add (π h) a b, map_add (characterPartProjection H hLH hLZ hψ hπ),
    map_add (characterPartProjection H hLH hLZ hψ hπ),
    characterPartProjection_apply_of_mem H hLH hLZ hψ hπ hha,
    characterPartProjection_apply_of_mem H hLH hLZ hψ hπ ha,
    characterPartProjection_apply_of_mem_outer H hLH hLZ hψ hπ hhb,
    characterPartProjection_apply_of_mem_outer H hLH hLZ hψ hπ hb, add_zero, add_zero]

/-- The projection onto the `ψ`-part, as an intertwining map of representations of `H`. -/
def characterPartProjectionIntertwining :
    Representation.IntertwiningMap (π.comp H.subtype)
      (restrictCharacterPart H L hLZ ψ π).toRepresentation :=
  (characterPartProjection H hLH hLZ hψ hπ).intertwiningMap_of_isIntertwiningMap _ _
    fun h v => characterPartProjection_apply_apply H hLH hLZ hψ hπ h v

/-- The map `π → Ind_H^G (V^(ψ))`, `v ↦ (x ↦ p (π x v))`, attached by Frobenius reciprocity
(the Library's `Clifford.coindLift`) to the projection `p` onto the `ψ`-part. -/
def frobeniusCharacterPart :
    π.IntertwiningMap ((restrictCharacterPart H L hLZ ψ π).toRepresentation.coind H.subtype) :=
  Clifford.coindLift H π (characterPartProjectionIntertwining H hLH hLZ hψ hπ)

theorem frobeniusCharacterPart_apply (v : V) (x : G) :
    ((frobeniusCharacterPart H hLH hLZ hψ hπ v).1 x : V) =
      (characterPartProjection H hLH hLZ hψ hπ (π x v) : V) :=
  rfl

/-- The sum `f ↦ ∑ π (x_q⁻¹) f (x_q)` over representatives `x_q` of the right cosets of `H`. -/
def cosetSumCharacterPart [H.FiniteIndex] :
    coindV H.subtype (restrictCharacterPart H L hLZ ψ π).toRepresentation →ₗ[ℂ] V :=
  ∑ q : Cosets H, π (q.out)⁻¹ ∘ₗ (characterPart π L.subtype ψ).subtype ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : G => characterPart π L.subtype ψ) q.out ∘ₗ
      (coindV H.subtype (restrictCharacterPart H L hLZ ψ π).toRepresentation).subtype

omit [L.Normal] in
theorem cosetSumCharacterPart_apply [H.FiniteIndex]
    (f : coindV H.subtype (restrictCharacterPart H L hLZ ψ π).toRepresentation) :
    cosetSumCharacterPart H hLZ f = ∑ q : Cosets H, π (q.out)⁻¹ (f.1 q.out : V) := by
  simp only [cosetSumCharacterPart, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

theorem mem_iff_coset_eq {x : G} (q : Cosets H) : x * (q.out)⁻¹ ∈ H ↔ q = coset H x := by
  constructor
  · intro hx
    rw [← coset_out H q]
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hx)
  · rintro rfl
    exact (factor H x).property

/-- The coset sum followed by the Frobenius map is the identity. -/
theorem frobenius_cosetSum [H.FiniteIndex]
    (f : coindV H.subtype (restrictCharacterPart H L hLZ ψ π).toRepresentation) :
    frobeniusCharacterPart H hLH hLZ hψ hπ (cosetSumCharacterPart H hLZ f) = f := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  rw [frobeniusCharacterPart_apply, cosetSumCharacterPart_apply, map_sum, map_sum,
    Submodule.coe_sum, Finset.sum_eq_single (coset H x)]
  · rw [← Module.End.mul_apply, ← map_mul]
    have hfx : x * ((coset H x).out)⁻¹ ∈ H := (factor H x).property
    have hmem : π (x * ((coset H x).out)⁻¹) (f.1 (coset H x).out : V) ∈
        characterPart π L.subtype ψ :=
      (restrictCharacterPart H L hLZ ψ π).apply_mem_toSubmodule ⟨_, hfx⟩ (f.1 (coset H x).out).2
    rw [characterPartProjection_apply_of_mem H hLH hLZ hψ hπ hmem]
    have h := f.2 ⟨_, hfx⟩ (coset H x).out
    simp only [Subgroup.coe_subtype, inv_mul_cancel_right] at h
    rw [h]
    rfl
  · intro q _ hq
    rw [← Module.End.mul_apply, ← map_mul, characterPartProjection_apply_of_not_mem H hLH hLZ hψ hπ
      (fun hm => hq ((mem_iff_coset_eq H q).mp hm)) (f.1 q.out).2]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Frobenius map followed by the coset sum is the identity. -/
theorem cosetSum_frobenius [H.FiniteIndex] (v : V) :
    cosetSumCharacterPart H hLZ (frobeniusCharacterPart H hLH hLZ hψ hπ v) = v := by
  have key : ∀ g : G, ∀ w ∈ characterPart π L.subtype ψ,
      cosetSumCharacterPart H hLZ (frobeniusCharacterPart H hLH hLZ hψ hπ (π g w)) = π g w := by
    intro g w hw
    rw [cosetSumCharacterPart_apply, Finset.sum_eq_single (coset H g⁻¹)]
    · rw [frobeniusCharacterPart_apply, ← Module.End.mul_apply, ← map_mul]
      have hg : (coset H g⁻¹).out * g ∈ H := by
        have := (mem_iff_coset_eq H (coset H g⁻¹) (x := g⁻¹)).mpr rfl
        simpa using H.inv_mem this
      have hmem : π ((coset H g⁻¹).out * g) w ∈ characterPart π L.subtype ψ :=
        (restrictCharacterPart H L hLZ ψ π).apply_mem_toSubmodule ⟨_, hg⟩ hw
      rw [characterPartProjection_apply_of_mem H hLH hLZ hψ hπ hmem]
      change π ((coset H g⁻¹).out)⁻¹ (π ((coset H g⁻¹).out * g) w) = π g w
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
    · intro q _ hq
      rw [frobeniusCharacterPart_apply, ← Module.End.mul_apply, ← map_mul,
        characterPartProjection_apply_of_not_mem H hLH hLZ hψ hπ _ hw]
      · rw [ZeroMemClass.coe_zero, map_zero]
      · intro hm
        apply hq
        rw [← mem_iff_coset_eq H q]
        simpa using H.inv_mem hm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hall : (⊤ : Submodule ℂ V) ≤ LinearMap.ker
      (cosetSumCharacterPart H hLZ ∘ₗ (frobeniusCharacterPart H hLH hLZ hψ hπ).toLinearMap -
        LinearMap.id) := by
    rw [← hπ]
    refine iSup_le fun g => ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact key g w hw
  have := hall (Submodule.mem_top (x := v))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    sub_eq_zero] at this

/-- Kaplan–Lapid–Zou Lemma 3.3: for a normal subgroup `L ≤ H` centralizing `H` with
`G_ψ ≤ H` and `H` of finite index, a representation `π` of `G` that is locally-`ψ`
(`IsLocallyCharacterOrbit`) is isomorphic to the coinduction of the `ψ`-part of its restriction to
`H`, by the map attached by Frobenius reciprocity to the projection onto that part. -/
def coindCharacterPartEquiv [H.FiniteIndex] :
    π.Equiv ((restrictCharacterPart H L hLZ ψ π).toRepresentation.coind H.subtype) :=
  (frobeniusCharacterPart H hLH hLZ hψ hπ).ofBijective
    ⟨Function.LeftInverse.injective (g := cosetSumCharacterPart H hLZ)
      (cosetSum_frobenius H hLH hLZ hψ hπ),
    Function.RightInverse.surjective (g := cosetSumCharacterPart H hLZ)
      (frobenius_cosetSum H hLH hLZ hψ hπ)⟩

end Frobenius

section Decomposition

variable {G : Type uG} [Group G] (H L : Subgroup G) [L.Normal]
  (hLH : L ≤ H) (hLZ : L ≤ Subgroup.centralizer (H : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ψ : L →* ℂˣ}
  (hψ : characterStabilizer L ψ ≤ H) (π : Representation ℂ G V)

include hLZ hψ in
/-- The conjugates of `ψ` by representatives of distinct right cosets of `H` are distinct. -/
theorem conjCharacter_out_injective :
    Function.Injective fun q : Cosets H => conjCharacter ψ q.out := by
  intro q q' he
  have h : conjCharacter ψ (q.out * (q'.out)⁻¹) = ψ := by
    rw [← conjCharacter_conjCharacter]
    rw [show conjCharacter ψ q.out = conjCharacter ψ q'.out from he, conjCharacter_conjCharacter,
      mul_inv_cancel]
    exact conjCharacter_of_mem hLZ ψ H.one_mem
  have hm : q.out * (q'.out)⁻¹ ∈ H := hψ ((mem_characterStabilizer ψ _).mpr h)
  rw [mem_iff_coset_eq H q', coset_out] at hm
  exact hm.symm

include hLH hLZ hψ in
/-- Kaplan–Lapid–Zou (3.3): for a normal subgroup `L ≤ H` centralizing `H` with `G_ψ ≤ H`, the
translates `π (x_q⁻¹) (V^(ψ))` over the right cosets `H x_q` are independent. -/
theorem iSupIndep_translates :
    iSupIndep fun q : Cosets H => (characterPart π L.subtype ψ).map (π (q.out)⁻¹) := by
  have hind := (iSupIndep_characterPart π L.subtype (commute_of_le_centralizer hLH hLZ)).comp
    (conjCharacter_out_injective H L hLZ hψ)
  refine hind.mono fun q => ?_
  have := map_characterPart_le π ψ (q.out)⁻¹
  rwa [inv_inv] at this

omit [L.Normal] in
include hLZ in
/-- Kaplan–Lapid–Zou (3.3): for `L` centralizing `H` and `π` locally-`ψ`
(`IsLocallyCharacterOrbit`), the translates `π (x_q⁻¹) (V^(ψ))` over the right cosets `H x_q`
span `V`. -/
theorem iSup_translates_eq_top (hπ : IsLocallyCharacterOrbit π ψ) :
    ⨆ q : Cosets H, (characterPart π L.subtype ψ).map (π (q.out)⁻¹) = ⊤ := by
  rw [eq_top_iff, ← hπ]
  refine iSup_le fun g => ?_
  refine le_iSup_of_le (coset H g⁻¹) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hf : g⁻¹ * ((coset H g⁻¹).out)⁻¹ ∈ H := (factor H g⁻¹).property
  have hg' : (coset H g⁻¹).out * g ∈ H := by simpa using H.inv_mem hf
  refine ⟨π ((coset H g⁻¹).out * g) w,
    (restrictCharacterPart H L hLZ ψ π).apply_mem_toSubmodule ⟨_, hg'⟩ hw, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]

open scoped Classical in
include hLH hLZ hψ in
/-- Kaplan–Lapid–Zou (3.3): for a normal subgroup `L ≤ H` centralizing `H` with `G_ψ ≤ H`, a
locally-`ψ` `π` is the internal direct sum of the translates `π (x_q⁻¹) (V^(ψ))` over the right
cosets `H x_q`. -/
theorem isInternal_translates (hπ : IsLocallyCharacterOrbit π ψ) :
    DirectSum.IsInternal fun q : Cosets H => (characterPart π L.subtype ψ).map (π (q.out)⁻¹) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_translates H L hLH hLZ hψ π, iSup_translates_eq_top H L hLZ π hπ⟩

end Decomposition

end Langlands.KazhdanPatterson
