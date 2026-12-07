import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKPicture
import Langlands.Analysis.HolomorphicLinearContinuation
import Langlands.Representation.Archimedean.RelativeCohomologyMaps

/-!
# Meromorphic families from holomorphic continuation on a cone

For inductions of character blocks with flat weights, let `θ'` be coordinatewise holomorphic,
`C` a nonempty open set of parameters and `den` an entire function with `den(s) ≠ 0` for every
`s ∈ C`. If a family of `(𝔤, K)`-maps `A(s) : I(π, s) → I(π', θ'(s))` has the property that every
compact-picture coefficient `s ↦ den(s) (A(s) h_s f)(k)` of flat sections agrees on `C` with an
entire function, then `A` has a meromorphic presentation along `id` and `θ'` with denominator
`den` whose value at every `s ∈ C` is `A(s)`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

/-! ### Continuation and landing for linear families -/

section Generic

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- A family of functionals on a finite-dimensional space that is entire at every vector is
entire against every functional on the dual. -/
theorem differentiable_dual_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (lam : T → Module.Dual ℂ E)
    (hlam : ∀ e, Differentiable ℂ fun t => lam t e) (g : Module.Dual ℂ (Module.Dual ℂ E)) :
    Differentiable ℂ fun t => g (lam t) := by
  have e : (fun t => g (lam t)) = fun t => lam t ((Module.evalEquiv ℂ E).symm g) := by
    funext t
    rw [Module.apply_evalEquiv_symm_apply]
  rw [e]
  exact hlam _

/-- A family of functionals on a finite-dimensional space that is entire at every vector and
lies in a subspace on a nonempty open set lies in that subspace everywhere. -/
theorem dual_family_mem {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (lam : T → Module.Dual ℂ E) (hlam : ∀ e, Differentiable ℂ fun t => lam t e)
    (W : Submodule ℂ (Module.Dual ℂ E)) {C : Set T} (hC : IsOpen C) (hne : C.Nonempty)
    (hW : ∀ s ∈ C, lam s ∈ W) (t : T) : lam t ∈ W := by
  by_contra hmem
  obtain ⟨g, hg, hgt⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℂ] ℂ) hmem 1
  have hzero : (fun t => g (lam t)) = fun _ => 0 :=
    Langlands.Analysis.eq_of_differentiable_eqOn_open (differentiable_dual_apply lam hlam g)
      (differentiable_const 0) hC hne fun s hs => by
        have := LinearMap.congr_fun hg ⟨lam s, hW s hs⟩
        simpa using this
  have := congrFun hzero t
  simp [hgt] at this

/-- A family of functionals as in `dual_family_mem`, lying in a subspace `W`, is entire against
every functional on `W`. -/
theorem differentiable_dual_restrict {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (lam : T → Module.Dual ℂ E)
    (hlam : ∀ e, Differentiable ℂ fun t => lam t e) (W : Submodule ℂ (Module.Dual ℂ E))
    (hW : ∀ t, lam t ∈ W) (Λ : W →ₗ[ℂ] ℂ) :
    Differentiable ℂ fun t => Λ ⟨lam t, hW t⟩ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend Λ
  have e : (fun t => Λ ⟨lam t, hW t⟩) = fun t => g (lam t) := by
    funext t
    rw [← hg]
    rfl
  rw [e]
  exact differentiable_dual_apply lam hlam g

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Type*}

/-- Entire continuation of a linear family: if every coefficient `s ↦ a(s) v k` agrees on a
nonempty open set `C` with an entire function, the continuations form a linear family that is
entire at every vector and every point and equals `a` on `C`. -/
theorem exists_entire_extension (a : T → V →ₗ[ℂ] (K → ℂ)) {C : Set T} (hC : IsOpen C)
    (hne : C.Nonempty)
    (hG : ∀ v k, ∃ G : T → ℂ, Differentiable ℂ G ∧ ∀ s ∈ C, G s = a s v k) :
    ∃ Φ : T → V →ₗ[ℂ] (K → ℂ), (∀ v k, Differentiable ℂ fun t => Φ t v k) ∧
      ∀ s ∈ C, Φ s = a s := by
  choose G hGd hGC using hG
  have uniq : ∀ u w : T → ℂ, Differentiable ℂ u → Differentiable ℂ w →
      (∀ s ∈ C, u s = w s) → u = w := fun u w hu hw huw =>
    Langlands.Analysis.eq_of_differentiable_eqOn_open hu hw hC hne huw
  refine ⟨fun t => { toFun := fun v k => G v k t, map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro v w
    funext k
    exact congrFun (uniq _ (fun t => G v k t + G w k t) (hGd _ _) ((hGd v k).add (hGd w k))
      fun s hs => by simp only [hGC _ _ s hs, map_add, Pi.add_apply]) t
  · intro c v
    funext k
    exact congrFun (uniq _ (fun t => c * G v k t) (hGd _ _) ((hGd v k).const_mul c)
      fun s hs => by simp only [hGC _ _ s hs, map_smul, Pi.smul_apply, smul_eq_mul]) t
  · intro v k
    exact hGd v k
  · intro s hs
    exact LinearMap.ext fun v => funext fun k => hGC v k s hs

/-- Landing: let `Φ` be a linear family of functions on `K`, entire at every vector and every
point, such that `Φ(t) v (k) = Φ(t) (ρ k v) (1)` and every `v` has all its `ρ`-translates in a
finite-dimensional subspace. If `Φ(s) v` lies in a subspace `R` for `s` in a nonempty open set,
then `Φ(t) v ∈ R` for all `t`, and `t ↦ Λ (Φ(t) v)` is entire for every functional `Λ` on
`R`. -/
theorem exists_landing [One K] (Φ : T → V →ₗ[ℂ] (K → ℂ))
    (hΦ : ∀ v k, Differentiable ℂ fun t => Φ t v k) (ρ : K → V → V)
    (hequiv : ∀ t v k, Φ t v k = Φ t (ρ k v) 1)
    (hfin : ∀ v, ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ k, ρ k v ∈ E)
    (R : Submodule ℂ (K → ℂ)) {C : Set T} (hC : IsOpen C) (hne : C.Nonempty)
    (hCR : ∀ s ∈ C, ∀ v, Φ s v ∈ R) :
    ∃ hmem : ∀ t v, Φ t v ∈ R,
      ∀ (Λ : R →ₗ[ℂ] ℂ) v, Differentiable ℂ fun t => Λ ⟨Φ t v, hmem t v⟩ := by
  have key : ∀ v, (∀ t, Φ t v ∈ R) ∧ ∀ (Λ : R →ₗ[ℂ] ℂ) (hm : ∀ t, Φ t v ∈ R),
      Differentiable ℂ fun t => Λ ⟨Φ t v, hm t⟩ := by
    intro v
    obtain ⟨E, hEfin, hE⟩ := hfin v
    let lam : T → Module.Dual ℂ E := fun t => (LinearMap.proj (1 : K) ∘ₗ Φ t) ∘ₗ E.subtype
    let Θ : Module.Dual ℂ E →ₗ[ℂ] (K → ℂ) :=
      LinearMap.pi fun k => LinearMap.applyₗ (⟨ρ k v, hE k⟩ : E)
    have hΘ : ∀ t, Θ (lam t) = Φ t v := by
      intro t
      funext k
      exact (hequiv t v k).symm
    let W := R.comap Θ
    have hlam : ∀ e, Differentiable ℂ fun t => lam t e := fun e => hΦ e.1 1
    have hW : ∀ s ∈ C, lam s ∈ W := fun s hs => by
      change Θ (lam s) ∈ R
      rw [hΘ]
      exact hCR s hs v
    have hmem : ∀ t, lam t ∈ W := dual_family_mem lam hlam W hC hne hW
    refine ⟨fun t => ?_, fun Λ hm => ?_⟩
    · have := hmem t
      change Θ (lam t) ∈ R at this
      rwa [hΘ] at this
    · let Λ' : W →ₗ[ℂ] ℂ := Λ ∘ₗ Θ.restrict (p := W) (q := R) fun x hx => hx
      have e : (fun t => Λ ⟨Φ t v, hm t⟩) = fun t => Λ' ⟨lam t, hmem t⟩ := by
        funext t
        change Λ _ = Λ _
        congr 1
        exact Subtype.ext (hΘ t).symm
      rw [e]
      exact differentiable_dual_restrict lam hlam W hmem Λ'
  exact ⟨fun t v => (key v).1 t, fun Λ v => (key v).2 Λ _⟩

end Generic

/-! ### Right translations by `K` and maps of `(𝔤, K)`-modules -/

section Concrete

variable {F : Type} [RCLike F] {N : ℕ}

/-- An element of `K = unitaryCompact F N` as a unitary matrix. -/
def compactToUnitary (k : unitaryCompact F N) : Matrix.unitaryGroup (Fin N) F :=
  ⟨(k : Langlands.GeneralLinear N F).val, k.2⟩

theorem toUnits_compactToUnitary (k : unitaryCompact F N) :
    Unitary.toUnits (compactToUnitary k) = (k : Langlands.GeneralLinear N F) :=
  Units.ext rfl

/-- Right translation of functions on `K` by a unitary matrix. -/
def compactRight (k : Matrix.unitaryGroup (Fin N) F) :
    (unitaryCompact F N → ℂ) →ₗ[ℂ] (unitaryCompact F N → ℂ) where
  toFun φ k₂ := φ (k₂ * ⟨Unitary.toUnits k, show Unitary.toUnits k ∈ unitaryCompact F N from k.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compactRight_apply_one (k : unitaryCompact F N) (φ : unitaryCompact F N → ℂ) :
    compactRight (compactToUnitary k) φ 1 = φ k := by
  change φ (1 * _) = φ k
  rw [one_mul]
  congr 1
  exact Subtype.ext (toUnits_compactToUnitary k)

variable {B B' : BlockShape N}

theorem kRestriction_inducedRep {π : Blocks F B} (s : Fin B.length → ℂ)
    (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    kRestriction _ (inducedRep π s k f) = compactRight k (kRestriction _ f) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A linear map between `K`-finite functions of block inductions commuting with `K` and with
the right derivatives in the real directions is a map of `(𝔤, K)`-modules. -/
theorem mem_coefficientIntertwiners_of_real {π : Blocks F B} {π' : Blocks F B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    (T : inducedKFinite π s →ₗ[ℂ] inducedKFinite π' s')
    (hK : ∀ k f, T (inducedRep π s k f) = inducedRep π' s' k (T f))
    (hL : ∀ (X : Matrix (Fin N) (Fin N) F) f,
      T (inducedLie π s (1 ⊗ₜ X) f) = inducedLie π' s' (1 ⊗ₜ X) (T f)) :
    T ∈ HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
      (inducedRep π' s') (inducedLie π' s') := by
  refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hK, fun x f => ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hL]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx,
      hy]

/-! ### Meromorphic families from continuation -/

variable {π : Blocks F B} {π' : Blocks F B'}
  (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)
  (χ' : ∀ i : Fin B'.length, Langlands.GeneralLinear (B'.size i) F →* ℂˣ)
  (h : FlatWeight F B) (h' : FlatWeight F B')
  (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
  (hχmem : ∀ i, (fun x => (χ i x : ℂ)) ∈ (π i).space)
  (hχ' : ∀ i (v : (π' i).KFinite) g, v.val g = (χ' i g : ℂ) * v.val 1)
  (hχ'mem : ∀ i, (fun x => (χ' i x : ℂ)) ∈ (π' i).space)

include χ' h' hχ' hχ'mem in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Continuation of a family of `(𝔤, K)`-maps `A(s) : I(π, s) → I(π', θ'(s))`, given on a
nonempty open set `C`, between inductions of character blocks with flat weights `h`, `h'`: if
`den` is entire and nonzero on `C`, `θ'` is holomorphic, and for every `f₀ ∈ I(π, 0)_K` and
`k ∈ K` the coefficient `s ↦ den(s) (A(s) (h_s f₀))(k)` agrees on `C` with an entire function,
then `A` has a meromorphic presentation along `id`, `θ'` with denominator `den` whose value at
every `s ∈ C` is `A(s)`. -/
theorem exists_meromorphicFamily_of_continuation
    {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ} (hθ' : ∀ j, Differentiable ℂ fun t => θ' t j)
    {C : Set (Fin B.length → ℂ)} (hC : IsOpen C) (hne : C.Nonempty)
    (A : ∀ s, InducedMap π s π' (θ' s)) {den : (Fin B.length → ℂ) → ℂ}
    (hden : Differentiable ℂ den) (hden_ne : ∀ s ∈ C, den s ≠ 0)
    (hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact F N), ∃ G : (Fin B.length → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C,
        G s = den s * kRestriction _ ((A s).1 (h.shift χ hχ hχmem 0 s f)) k) :
    ∃ P : MeromorphicFamily π π' id θ', P.den = den ∧ ∀ s ∈ C, P.value s = A s := by
  classical
  -- The continued coefficients `Φ`.
  let a : (Fin B.length → ℂ) → inducedKFinite π 0 →ₗ[ℂ] (unitaryCompact F N → ℂ) := fun s =>
    den s • (kRestriction _ ∘ₗ (A s).1 ∘ₗ h.shift χ hχ hχmem 0 s)
  obtain ⟨Φ, hΦd, hΦC⟩ := exists_entire_extension a hC hne fun v k => by
    obtain ⟨G, hGd, hGC⟩ := hG v k
    exact ⟨G, hGd, fun s hs => hGC s hs⟩
  have hΦC' : ∀ s ∈ C, ∀ v k,
      Φ s v k = den s * kRestriction _ ((A s).1 (h.shift χ hχ hχmem 0 s v)) k := by
    intro s hs v k
    rw [hΦC s hs]
    rfl
  have hΦK : ∀ t (k : Matrix.unitaryGroup (Fin N) F) v,
      Φ t (inducedRep π 0 k v) = compactRight k (Φ t v) := by
    intro t k v
    funext k₂
    have := Langlands.Analysis.eq_of_differentiable_eqOn_open (hΦd (inducedRep π 0 k v) k₂)
      (hΦd v (k₂ * ⟨Unitary.toUnits k, show Unitary.toUnits k ∈ unitaryCompact F N from k.2⟩))
      hC hne fun s hs => by
        rw [hΦC' s hs, hΦC' s hs, FlatWeight.shift_inducedRep,
          (HarishChandraPair.mem_coefficientIntertwiners.mp (A s).2).1]
        rfl
    exact congrFun this t
  -- Landing in `I(π', 0)`.
  have hfin : ∀ v : inducedKFinite π 0, ∃ E : Submodule ℂ (inducedKFinite π 0),
      FiniteDimensional ℂ E ∧ ∀ k, inducedRep π 0 (compactToUnitary k) v ∈ E := by
    intro v
    let S := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (v : Langlands.GeneralLinear N F → ℂ))
    have hv : (v : Langlands.GeneralLinear N F → ℂ) ∈ inducedSpace π 0 ⊓
        kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
          (unitaryCompact F N) := v.2
    have hS : FiniteDimensional ℂ S := (Submodule.mem_inf.mp hv).2
    refine ⟨S.comap (inducedKFinite π 0).subtype, ?_, fun k => ?_⟩
    · refine FiniteDimensional.of_injective
        ((inducedKFinite π 0).subtype.restrict (p := S.comap (inducedKFinite π 0).subtype)
          (q := S) fun x hx => hx) ?_
      intro x y hxy
      have h2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h2)
    · change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (Unitary.toUnits (compactToUnitary k)) (v : Langlands.GeneralLinear N F → ℂ) ∈ S
      rw [toUnits_compactToUnitary]
      exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨hmem, hdiff⟩ := exists_landing Φ hΦd
    (fun k v => inducedRep π 0 (compactToUnitary k) v)
    (fun t v k => by
      show Φ t v k = Φ t (inducedRep π 0 (compactToUnitary k) v) 1
      rw [hΦK, compactRight_apply_one])
    hfin (LinearMap.range (kRestriction (inducedKFinite π' 0))) hC hne fun s hs v => by
      refine LinearMap.mem_range.mpr
        ⟨h'.shift χ' hχ' hχ'mem (θ' s) 0 (den s • (A s).1 (h.shift χ hχ hχmem 0 s v)), ?_⟩
      rw [FlatWeight.kRestriction_shift, map_smul, hΦC s hs]
      rfl
  have hinj' := kRestriction_injective χ' hχ' (0 : Fin B'.length → ℂ)
  let e := LinearEquiv.ofInjective (kRestriction (inducedKFinite π' 0)) hinj'
  let Num : (Fin B.length → ℂ) → inducedKFinite π 0 →ₗ[ℂ] inducedKFinite π' 0 := fun t =>
    e.symm.toLinearMap ∘ₗ (Φ t).codRestrict _ (fun v => hmem t v)
  have hNum : ∀ t v, kRestriction _ (Num t v) = Φ t v := by
    intro t v
    change kRestriction _ (e.symm ⟨Φ t v, hmem t v⟩) = Φ t v
    rw [← LinearEquiv.ofInjective_apply (h := hinj'), LinearEquiv.apply_symm_apply]
  have hNumd : ∀ (Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ) v, Differentiable ℂ fun t => Λ (Num t v) :=
    fun Λ v => hdiff (Λ ∘ₗ e.symm.toLinearMap) v
  have hNumC : ∀ s ∈ C, ∀ v, Num s v =
      h'.shift χ' hχ' hχ'mem (θ' s) 0 (den s • (A s).1 (h.shift χ hχ hχmem 0 s v)) := by
    intro s hs v
    apply kRestriction_injective χ' hχ' 0
    rw [hNum, FlatWeight.kRestriction_shift, map_smul, hΦC s hs]
    rfl
  have hNumK : ∀ t k v, Num t (inducedRep π 0 k v) = inducedRep π' 0 k (Num t v) := by
    intro t k v
    apply kRestriction_injective χ' hχ' 0
    rw [hNum, kRestriction_inducedRep, hNum, hΦK]
  -- The numerators.
  let num : ∀ t, inducedKFinite π t →ₗ[ℂ] inducedKFinite π' (θ' t) := fun t =>
    h'.shift χ' hχ' hχ'mem 0 (θ' t) ∘ₗ Num t ∘ₗ h.shift χ hχ hχmem t 0
  have hnum_apply : ∀ t f, num t f =
      h'.shift χ' hχ' hχ'mem 0 (θ' t) (Num t (h.shift χ hχ hχmem t 0 f)) := fun _ _ => rfl
  have hnumC : ∀ s ∈ C, num s = den s • (A s).1 := by
    intro s hs
    refine LinearMap.ext fun f => ?_
    rw [hnum_apply, hNumC s hs]
    simp only [FlatWeight.shift_shift, FlatWeight.shift_self, LinearMap.smul_apply]
  have hnumK : ∀ t k f, num t (inducedRep π t k f) = inducedRep π' (θ' t) k (num t f) := by
    intro t k f
    rw [hnum_apply, hnum_apply, FlatWeight.shift_inducedRep, hNumK, FlatWeight.shift_inducedRep]
  have hlie : ∀ t (X : Matrix (Fin N) (Fin N) F) f,
      num t (inducedLie π t (1 ⊗ₜ X) f) = inducedLie π' (θ' t) (1 ⊗ₜ X) (num t f) := by
    intro t X f
    obtain ⟨f₀, rfl⟩ : ∃ f₀, h.shift χ hχ hχmem 0 t f₀ = f :=
      ⟨h.shift χ hχ hχmem t 0 f, by rw [FlatWeight.shift_shift, FlatWeight.shift_self]⟩
    apply kRestriction_injective χ' hχ' (θ' t)
    funext k
    have hL : ∀ r, kRestriction _ (num r (inducedLie π r (1 ⊗ₜ X)
        (h.shift χ hχ hχmem 0 r f₀))) k =
        Φ r (inducedLie π 0 (1 ⊗ₜ X) f₀) k +
          ∑ l, r l * Φ r (h.correction χ hχ hχmem l X f₀) k := by
      intro r
      rw [hnum_apply, FlatWeight.kRestriction_shift, hNum, FlatWeight.shift_inducedLie_shift,
        map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have hR : ∀ r, kRestriction _ (inducedLie π' (θ' r) (1 ⊗ₜ X)
        (num r (h.shift χ hχ hχmem 0 r f₀))) k =
        kRestriction _ (inducedLie π' 0 (1 ⊗ₜ X) (Num r f₀)) k +
          (∑ l, θ' r l * rightDerivative (matrixModel F N) X (fun g => (h'.L l g : ℂ)) k) *
            Φ r f₀ k := by
      intro r
      rw [hnum_apply, FlatWeight.shift_shift, FlatWeight.shift_self,
        FlatWeight.kRestriction_inducedLie_shift, hNum, sub_zero]
    have hdiffL : Differentiable ℂ fun r => Φ r (inducedLie π 0 (1 ⊗ₜ X) f₀) k +
        ∑ l, r l * Φ r (h.correction χ hχ hχmem l X f₀) k :=
      (hΦd _ k).add (Differentiable.fun_sum fun l _ => (differentiable_apply l).mul (hΦd _ k))
    have hdiffR : Differentiable ℂ fun r =>
        kRestriction _ (inducedLie π' 0 (1 ⊗ₜ X) (Num r f₀)) k +
          (∑ l, θ' r l * rightDerivative (matrixModel F N) X (fun g => (h'.L l g : ℂ)) k) *
            Φ r f₀ k := by
      let Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ :=
        LinearMap.proj k ∘ₗ kRestriction (inducedKFinite π' 0) ∘ₗ inducedLie π' 0 (1 ⊗ₜ X)
      exact (hNumd Λ f₀).add
        ((Differentiable.fun_sum fun l _ => (hθ' l).mul_const _).mul (hΦd f₀ k))
    have heq := Langlands.Analysis.eq_of_differentiable_eqOn_open hdiffL hdiffR hC hne
      fun s hs => by
        beta_reduce
        rw [← hL s, ← hR s]
        simp only [hnumC s hs, LinearMap.smul_apply,
          (HarishChandraPair.mem_coefficientIntertwiners.mp (A s).2).2, map_smul]
    rw [hL t, hR t]
    exact congrFun heq t
  -- The compact charts.
  have hcinj := compactRestriction_injective (π := π) 0
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl
    (LinearMap.range (compactRestriction (π := π) (s := 0)))
  let pr : CompactChart F B →ₗ[ℂ] inducedKFinite π 0 :=
    LinearMap.linearProjOfIsCompl Q _ hcinj hQ
  have hpr : ∀ f, pr (compactRestriction f) = f := fun f =>
    LinearMap.linearProjOfIsCompl_apply_left Q _ hcinj hQ f
  have hchart : ∀ t (f : inducedKFinite π t),
      compactRestriction (num t f) = compactRestriction (Num t (pr (compactRestriction f))) := by
    intro t f
    have h1 : compactRestriction f = compactRestriction (h.shift χ hχ hχmem t 0 f) :=
      (FlatWeight.compactRestriction_shift χ h hχ hχmem t 0 f).symm
    rw [hnum_apply, FlatWeight.compactRestriction_shift, h1, hpr]
  obtain ⟨s₀, hs₀⟩ := hne
  let P : MeromorphicFamily π π' id θ' :=
    { den := den
      den_differentiable := hden
      den_ne_zero := ⟨s₀, hden_ne s₀ hs₀⟩
      chartNumerator := fun t => compactRestriction ∘ₗ Num t ∘ₗ pr
      chartNumerator_differentiable := fun φ k m => by
        let Λ : inducedKFinite π' 0 →ₗ[ℂ] ℂ :=
          LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction
        exact hNumd Λ (pr φ)
      num := fun t => ⟨num t, mem_coefficientIntertwiners_of_real (num t) (hnumK t) (hlie t)⟩
      chart := hchart }
  refine ⟨P, rfl, fun s hs => ?_⟩
  apply Subtype.ext
  change (den s)⁻¹ • num s = (A s).1
  rw [hnumC s hs, inv_smul_smul₀ (hden_ne s hs)]

end Concrete

end Langlands.NormalizedIntertwining.Archimedean
