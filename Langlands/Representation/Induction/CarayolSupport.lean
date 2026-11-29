import Langlands.Representation.Induction.OpenAdjunction
import Langlands.Representation.CompactCoefficient.FiniteQuotientAveraging
import Langlands.BushnellKutzko.RepresentationIntertwining

/-!
# Support of type-equivariant maps into compact induction

Let `H` be an open subgroup of a topological group `G`, let `J ≤ H` be a compact open
subgroup and let `ρ` be a finite-dimensional smooth representation of `J`. Assume that every
`h ∈ H` normalizes `J` and carries `ρ` to an equivalent representation, and that every element of
`G` intertwining `ρ` with itself lies in `H`. These hypotheses concern the type `(J, ρ)`, and
together with this file's support conclusion they give a sufficient criterion for the irreducibility
of `c-Ind_H^G Λ`, used in the Library in place of Carayol's criterion. Carayol 1984,
Proposition 1.5, instead assumes that `H` contains the centre with `H` compact modulo it, and tests
the disjointness of the restrictions of an irreducible inducing representation of `H` and of its
conjugates to `H ∩ gHg⁻¹`. The proof of Bushnell–Kutzko 1993, (6.2.2), applies Carayol's (1.5)
for irreducibility and supercuspidality, after computing the intertwining of `Λ`, and its (6.1.2)
for uniqueness.

For a representation `Λ` of `H` spanned by the images of the `J`-maps `ρ → Λ|_J`, that is,
with surjective `typeSum`, this file proves that every `J`-equivariant map
`Φ : ρ → c-Ind_H^G Λ` takes values in functions supported in `H` (`eval_eq_zero_of_notMem`).
If `Λ` is moreover smooth, `Φ w` is the unit function of its value at `1` (`eq_unitFunction`).
Under the normalization hypothesis, `typeSum` is surjective for every irreducible `Λ`
containing `ρ` (`typeSum_surjective`).

The proof follows the standard argument. The value `A w = (Φ w)(y)` at a point `y` defines a
map intertwining `ρ` with `Λ` on `y J y⁻¹ ∩ J`. Since `typeSum` is surjective, `Λ|_J` is a
quotient of a direct sum of copies of `ρ`. Lifting `A` to the
direct sum and averaging over the finite quotient of `y J y⁻¹ ∩ J` by an open subgroup acting
trivially gives a nonzero element of `I_{y⁻¹}(ρ, ρ)`, so `y ∈ H`.

## Main results

* `exists_openSubgroup_forall_apply_eq`: a finite-dimensional space of smooth vectors has a
  common open fixer; `isOpen_ker`: the kernel of a finite-dimensional smooth representation is
  open.
* `exists_average`: averaging over a compact group turns a map equivariant on an open subgroup
  into an intertwiner, preserving stable subspaces and compositions that are already equivariant.
* `typeSum_surjective`: if `H` normalizes `(J, ρ)` and `Λ` is irreducible and contains `ρ`,
  the sum map from finitely supported families indexed by the `J`-maps `ρ → Λ` is onto `Λ`.
* `eval_eq_zero_of_notMem`, `eq_unitFunction`: the support statement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Induction.Carayol

open Langlands.BushnellKutzko

universe uG uD uW uU uU' uV

section Fixers

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {U : Type uU} [AddCommGroup U] [Module ℂ U]

omit [IsTopologicalGroup G] in
/-- A finite set of smooth vectors has a common open fixer. -/
theorem exists_openSubgroup_forall_mem_fixed (σ : Representation ℂ G U) (hσ : IsSmooth σ)
    (s : Finset U) : ∃ K : OpenSubgroup G, ∀ k ∈ K, ∀ u ∈ s, σ k u = u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, fun _ _ _ hu => by simp at hu⟩
  | insert a s _ ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := hσ a
    refine ⟨K ⊓ K', fun k hk u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hK' ⟨k, (OpenSubgroup.mem_inf.mp hk).2⟩
    · exact hK k (OpenSubgroup.mem_inf.mp hk).1 u hu

omit [IsTopologicalGroup G] in
/-- The image of a finite-dimensional space in a smooth representation has a common open
fixer. -/
theorem exists_openSubgroup_forall_apply_eq [FiniteDimensional ℂ W] (σ : Representation ℂ G U)
    (hσ : IsSmooth σ) (L : W →ₗ[ℂ] U) :
    ∃ K : OpenSubgroup G, ∀ k ∈ K, ∀ w, σ k (L w) = L w := by
  classical
  let b := Module.finBasis ℂ W
  obtain ⟨K, hK⟩ :=
    exists_openSubgroup_forall_mem_fixed σ hσ (Finset.univ.image fun i => L (b i))
  refine ⟨K, fun k hk w => ?_⟩
  have hb : ∀ i, σ k (L (b i)) = L (b i) := fun i =>
    hK k hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← b.sum_repr w]
  simp only [map_sum, map_smul, hb]

/-- The kernel of a finite-dimensional smooth representation is open. -/
theorem isOpen_ker [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (hρ : IsSmooth ρ) :
    IsOpen (ρ.ker : Set G) := by
  obtain ⟨K, hK⟩ := exists_openSubgroup_forall_apply_eq ρ hρ LinearMap.id
  refine Subgroup.isOpen_mono (H₁ := K.toSubgroup) (fun k hk => ?_) K.isOpen
  exact MonoidHom.mem_ker.mpr (LinearMap.ext fun w => hK k hk w)

end Fixers

section Average

variable {D : Type uD} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {U : Type uU} [AddCommGroup U] [Module ℂ U]

/-- Averaging over a compact group a linear map that is equivariant on an open subgroup. The
average is an intertwiner; it maps into every stable subspace containing the image of the
original map, and it agrees with the original map after composition with an intertwiner `P`
whenever `P ∘ L` is already equivariant. -/
theorem exists_average (α : Representation ℂ D W) (β : Representation ℂ D U) (N : Subgroup D)
    (hN : IsOpen (N : Set D)) (L : W →ₗ[ℂ] U) (hL : ∀ n ∈ N, ∀ w, L (α n w) = β n (L w)) :
    ∃ A : α.IntertwiningMap β,
      (∀ X : Submodule ℂ U, (∀ g, ∀ u ∈ X, β g u ∈ X) → (∀ w, L w ∈ X) → ∀ w, A w ∈ X) ∧
      ∀ {U' : Type uU'} [AddCommGroup U'] [Module ℂ U'] (γ : Representation ℂ D U')
        (P : β.IntertwiningMap γ), (∀ g w, P (L (α g w)) = γ g (P (L w))) →
          ∀ w, P (A w) = P (L w) := by
  have : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  let := Fintype.ofFinite (D ⧸ N)
  refine ⟨FiniteQuotientAveraging.averageMap (ρ := α) (σ := β) (N := N) hL, ?_, ?_⟩
  · intro X hX hLX w
    rw [FiniteQuotientAveraging.averageMap_apply, FiniteQuotientAveraging.average_apply]
    exact X.smul_mem _ (X.sum_mem fun q _ => hX _ _ (hLX _))
  · intro U' _ _ γ P hP w
    rw [FiniteQuotientAveraging.averageMap_apply,
      ← FiniteQuotientAveraging.average_comp_left P L w]
    let PL : α.IntertwiningMap γ :=
      (P.toLinearMap ∘ₗ L).intertwiningMap_of_isIntertwiningMap α γ hP
    have h := FiniteQuotientAveraging.average_intertwiningMap (N := N) PL
    exact congrArg (fun T : W →ₗ[ℂ] U' => T w) h

end Average

section Finsupp

variable {K : Type uD} [Group K] {W : Type uW} [AddCommGroup W] [Module ℂ W]

theorem finsupp_apply_apply (σ : Representation ℂ K W) (ι : Type uU) (g : K) (f : ι →₀ W)
    (i : ι) : σ.finsupp ι g f i = σ g (f i) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, Finsupp.add_apply, hf, hf']
  | single j w =>
    rw [Representation.finsupp_single]
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem finsupp_eq_one (σ : Representation ℂ K W) (ι : Type uU) {g : K} (hg : σ g = 1) :
    σ.finsupp ι g = 1 := by
  refine Finsupp.lhom_ext fun i w => ?_
  rw [Representation.finsupp_single, hg]
  rfl

end Finsupp

section Generation

variable {G : Type uG} [Group G] {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ J W) (Λ : Representation ℂ H V)

/-- The `J`-equivariant maps from `ρ` to the restriction of `Λ`. -/
abbrev TypeMaps := ρ.IntertwiningMap (Λ.comp (Subgroup.inclusion hJH))

/-- The sum map `⊕_φ ρ → Λ`, `(w_φ) ↦ ∑ φ (w_φ)`, over all `J`-maps `φ : ρ → Λ`. -/
def typeSum : (TypeMaps hJH ρ Λ →₀ W) →ₗ[ℂ] V :=
  Finsupp.lsum ℂ fun φ => φ.toLinearMap

@[simp] theorem typeSum_single (φ : TypeMaps hJH ρ Λ) (w : W) :
    typeSum hJH ρ Λ (Finsupp.single φ w) = φ w := by
  simp [typeSum]

/-- The sum map is `J`-equivariant. -/
theorem typeSum_finsupp (j : J) (f : TypeMaps hJH ρ Λ →₀ W) :
    typeSum hJH ρ Λ (ρ.finsupp _ j f) = Λ (Subgroup.inclusion hJH j) (typeSum hJH ρ Λ f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single φ w =>
    rw [Representation.finsupp_single, typeSum_single, typeSum_single]
    exact LinearMap.congr_fun (φ.isIntertwining' j) w

variable {ρ Λ}

/-- If `h ∈ H` normalizes `(J, ρ)`, then `Λ h` maps the image of a `J`-map `ρ → Λ` into the
image of another one. -/
theorem apply_mem_range_typeSum
    (hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : W ≃ₗ[ℂ] W,
      ∀ (j : J) (w : W), T (ρ j w) = ρ ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (h : H) (φ : TypeMaps hJH ρ Λ) (w : W) :
    Λ h (φ w) ∈ LinearMap.range (typeSum hJH ρ Λ) := by
  obtain ⟨hn, T, hT⟩ := hnorm h h.2
  obtain ⟨hn', -, -⟩ := hnorm (h : G)⁻¹ (H.inv_mem h.2)
  have hmem : ∀ j : J, (h : G)⁻¹ * j * h ∈ J := fun j => by
    simpa using hn' j j.2
  have hTs : ∀ (j : J) (u : W), T.symm (ρ j u) = ρ ⟨(h : G)⁻¹ * j * h, hmem j⟩ (T.symm u) := by
    intro j u
    apply T.injective
    rw [LinearEquiv.apply_symm_apply, hT]
    have hj : (⟨(h : G) * ((h : G)⁻¹ * j * h) * (h : G)⁻¹, by
        rw [show (h : G) * ((h : G)⁻¹ * j * h) * (h : G)⁻¹ = j by group]; exact j.2⟩ : J) = j :=
      Subtype.ext (by group)
    rw [hj, LinearEquiv.apply_symm_apply]
  let φ' : TypeMaps hJH ρ Λ :=
    (Λ h ∘ₗ φ.toLinearMap ∘ₗ T.symm.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
      (by
        intro j u
        change Λ h (φ (T.symm (ρ j u))) = Λ (Subgroup.inclusion hJH j) (Λ h (φ (T.symm u)))
        rw [hTs, φ.isIntertwining]
        change Λ h (Λ (Subgroup.inclusion hJH ⟨(h : G)⁻¹ * j * h, hmem j⟩) (φ (T.symm u))) = _
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 2
        exact Subtype.ext (by simp [Subgroup.coe_inclusion, mul_assoc]))
  refine ⟨Finsupp.single φ' (T w), ?_⟩
  rw [typeSum_single]
  change Λ h (φ (T.symm (T w))) = Λ h (φ w)
  rw [LinearEquiv.symm_apply_apply]

/-- For an irreducible `Λ` containing `ρ`, and `H` normalizing `(J, ρ)`, the representation `Λ`
is the sum of the images of the `J`-maps `ρ → Λ`. -/
theorem typeSum_surjective
    (hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : W ≃ₗ[ℂ] W,
      ∀ (j : J) (w : W), T (ρ j w) = ρ ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (hΛ : Λ.IsIrreducible) (φ₀ : TypeMaps hJH ρ Λ) (hφ₀ : φ₀ ≠ 0) :
    Function.Surjective (typeSum hJH ρ Λ) := by
  let S : Subrepresentation Λ :=
    { toSubmodule := LinearMap.range (typeSum hJH ρ Λ)
      apply_mem_toSubmodule := by
        rintro h _ ⟨f, rfl⟩
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f f' hf hf' =>
          rw [map_add, map_add]
          exact Submodule.add_mem _ hf hf'
        | single φ w =>
          rw [typeSum_single]
          exact apply_mem_range_typeSum hJH hnorm h φ w }
  obtain ⟨w, hw⟩ : ∃ w, φ₀ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hφ₀ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
  have hS : S ≠ ⊥ := by
    intro hS
    apply hw
    have hmem : φ₀ w ∈ S.toSubmodule := ⟨Finsupp.single φ₀ w, typeSum_single hJH ρ Λ φ₀ w⟩
    rw [hS] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS
  intro v
  have hv : v ∈ S.toSubmodule := by
    rw [htop]
    exact Submodule.mem_top
  exact hv

end Generation

section Support

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_intertwiningDomainConj (K₁ K₂ : Subgroup G) (x : G) :
    Continuous (intertwiningDomainConj K₁ K₂ x) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

omit [IsTopologicalGroup G] in
theorem continuous_intertwiningDomainIncl (K₁ K₂ : Subgroup G) (x : G) :
    Continuous (intertwiningDomainIncl K₁ K₂ x) :=
  Continuous.subtype_mk continuous_subtype_val _

theorem isOpen_intertwiningDomain {K₁ K₂ : Subgroup G} (h₁ : IsOpen (K₁ : Set G))
    (h₂ : IsOpen (K₂ : Set G)) (x : G) : IsOpen (intertwiningDomain K₁ K₂ x : Set G) := by
  have hc : Continuous fun h : G => x * h * x⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (h₁.preimage hc).inter h₂

variable {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ J W} {Λ : Representation ℂ H V}

/-- **Support lemma.** If every element intertwining `ρ` with itself lies in `H` and `Λ` is a
quotient of a direct sum of copies of `ρ` via `typeSum`, then every `J`-map from `ρ` to
`c-Ind_H^G Λ` takes values vanishing off `H`. -/
theorem eval_eq_zero_of_notMem (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G))
    (hρ : IsSmooth ρ) (hint : ∀ x, Intertwines ρ ρ x → x ∈ H)
    (hsurj : Function.Surjective (typeSum hJH ρ Λ))
    (Φ : ρ.IntertwiningMap ((compactInduced H Λ).comp J.subtype)) (w : W) {y : G}
    (hy : y ∉ H) : eval H Λ (Φ w).1 y = 0 := by
  classical
  by_contra hne
  apply hy
  set x := y⁻¹ with hx
  let D := intertwiningDomain J J x
  have hDo : IsOpen (D : Set G) := isOpen_intertwiningDomain hJ hJ x
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (hJc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hDo) inf_le_right)
  let c := intertwiningDomainConj J J x
  let i := intertwiningDomainIncl J J x
  let α : Representation ℂ D W := ρ.comp c
  let β : Representation ℂ D (TypeMaps hJH ρ Λ →₀ W) := (ρ.finsupp (TypeMaps hJH ρ Λ)).comp i
  let γ : Representation ℂ D V := Λ.comp ((Subgroup.inclusion hJH).comp i)
  let A : W →ₗ[ℂ] V :=
    { toFun := fun u => eval H Λ (Φ u).1 y
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a b => by rw [map_smul]; rfl }
  have hA : ∀ (d : D) (u : W), A (α d u) = γ d (A u) := by
    intro d u
    change eval H Λ (Φ (ρ (c d) u)).1 y = Λ (Subgroup.inclusion hJH (i d)) (eval H Λ (Φ u).1 y)
    rw [Φ.isIntertwining]
    change eval H Λ (Φ u).1 (y * (x * (d : G) * x⁻¹)) = _
    have hyd : y * (x * (d : G) * x⁻¹) = (d : G) * y := by simp [hx, mul_assoc]
    rw [hyd]
    exact (Φ u).1.1.2 (Subgroup.inclusion hJH (i d)) y
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (typeSum hJH ρ Λ)
    (LinearMap.range_eq_top.mpr hsurj)
  have hsA : ∀ u, typeSum hJH ρ Λ (s (A u)) = A u := fun u => LinearMap.congr_fun hs (A u)
  let L : W →ₗ[ℂ] (TypeMaps hJH ρ Λ →₀ W) := s ∘ₗ A
  let N : Subgroup D := ρ.ker.comap c ⊓ ρ.ker.comap i
  have hNo : IsOpen (N : Set D) := by
    rw [Subgroup.coe_inf, Subgroup.coe_comap, Subgroup.coe_comap]
    exact ((isOpen_ker ρ hρ).preimage (continuous_intertwiningDomainConj J J x)).inter
      ((isOpen_ker ρ hρ).preimage (continuous_intertwiningDomainIncl J J x))
  have hL : ∀ n ∈ N, ∀ u, L (α n u) = β n (L u) := by
    intro n hn u
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hn
    have h1' : ρ (c n) = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp h1)
    have h2' : ρ (i n) = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_comap.mp h2)
    change L (ρ (c n) u) = ρ.finsupp _ (i n) (L u)
    rw [h1', finsupp_eq_one ρ _ h2']
    rfl
  obtain ⟨B, -, hB⟩ := exists_average α β N hNo L hL
  let P : β.IntertwiningMap γ :=
    (typeSum hJH ρ Λ).intertwiningMap_of_isIntertwiningMap β γ
      (fun d f => typeSum_finsupp hJH ρ Λ (i d) f)
  have hPL : ∀ g u, P (L (α g u)) = γ g (P (L u)) := by
    intro g u
    change typeSum hJH ρ Λ (s (A (α g u))) = γ g (typeSum hJH ρ Λ (s (A u)))
    rw [hsA, hsA, hA]
  have hPB : ∀ u, typeSum hJH ρ Λ (B u) = A u := fun u => (hB γ P hPL u).trans (hsA u)
  obtain ⟨φ, hφ⟩ : ∃ φ, B w φ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    change A w = 0
    rw [← hPB, show B w = 0 from Finsupp.ext hcon, map_zero]
  let C : intertwiningSpace ρ ρ x :=
    ((Finsupp.lapply φ) ∘ₗ B.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro d u
      change (B (α d u)) φ = ρ (i d) ((B u) φ)
      rw [B.isIntertwining]
      exact finsupp_apply_apply ρ _ (i d) (B u) φ)
  have hC : C ≠ 0 := fun h => hφ (DFunLike.congr_fun h w)
  simpa [hx] using H.inv_mem (hint x ⟨C, hC⟩)

/-- Under the hypotheses of the support lemma, a `J`-map `ρ → c-Ind_H^G Λ` takes values in
unit functions: `Φ w` is the function supported on `H` with value `Λ h (Φ w)(1)` at `h`. -/
theorem eq_unitFunction (hH : IsOpen (H : Set G)) (hΛ : IsSmooth Λ)
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G))
    (hρ : IsSmooth ρ) (hint : ∀ x, Intertwines ρ ρ x → x ∈ H)
    (hsurj : Function.Surjective (typeSum hJH ρ Λ))
    (Φ : ρ.IntertwiningMap ((compactInduced H Λ).comp J.subtype)) (w : W) :
    Φ w = unitFunction H hH Λ hΛ (eval H Λ (Φ w).1 1) := by
  classical
  refine compactFunctions_ext H Λ fun z => ?_
  rw [eval_unitFunction]
  split_ifs with hz
  · have h := (Φ w).1.1.2 ⟨z, hz⟩ 1
    rw [mul_one] at h
    exact h
  · exact eval_eq_zero_of_notMem hJH hJ hJc hρ hint hsurj Φ w hz

end Support

end Langlands.Induction.Carayol
