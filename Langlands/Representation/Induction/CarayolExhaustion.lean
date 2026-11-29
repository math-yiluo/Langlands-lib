import Langlands.Representation.Induction.CarayolIrreducible
import Langlands.Representation.Induction.OpenIrreducibleEmbedding
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-!
# Exhaustion and existence for compact induction from a type

Let `H` be an open subgroup of a topological group `G`, `J ≤ H` a compact open subgroup and
`ρ` a finite-dimensional smooth representation of `J`. Assume that `H` normalizes `(J, ρ)` and
that every element of `G` intertwining `ρ` with itself lies in `H`.

* `nonempty_compactInduced_equiv`: a nonzero `H`-map from an irreducible `Λ` containing `ρ` into
  an irreducible `π` gives `c-Ind_H^G Λ ≅ π`.
* `exists_inducing_subrepresentation`: an irreducible admissible `π` containing `ρ` has a
  finite-dimensional irreducible `H`-subrepresentation containing `ρ`
  (Bushnell–Kutzko 1993, (6.2.2)).
* `exists_irreducible_containing`: some irreducible smooth representation of `G` contains `ρ`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Induction.Carayol

open Langlands.BushnellKutzko

universe uG uD uW uY uU uV uV'

section Atom

variable {K : Type uG} [Group K] {U : Type uU} [AddCommGroup U] [Module ℂ U]
  {σ : Representation ℂ K U}

/-- A nonzero finite-dimensional subrepresentation contains an atom of the lattice of
subrepresentations. -/
theorem exists_isAtom_le (S : Subrepresentation σ) [FiniteDimensional ℂ S.toSubmodule]
    (hS : S ≠ ⊥) : ∃ X : Subrepresentation σ, X ≤ S ∧ IsAtom X := by
  suffices h : ∀ n, ∀ S : Subrepresentation σ, FiniteDimensional ℂ S.toSubmodule →
      Module.finrank ℂ S.toSubmodule = n → S ≠ ⊥ → ∃ X, X ≤ S ∧ IsAtom X from
    h _ S inferInstance rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hfin hn hS
    by_cases hat : IsAtom S
    · exact ⟨S, le_rfl, hat⟩
    · obtain ⟨Y, hYS, hY⟩ : ∃ Y, Y < S ∧ Y ≠ ⊥ := by
        by_contra hcon
        push Not at hcon
        exact hat ⟨hS, fun Y hY => hcon Y hY⟩
      have hlt : Y.toSubmodule < S.toSubmodule := hYS
      have : FiniteDimensional ℂ Y.toSubmodule := Submodule.finiteDimensional_of_le hlt.le
      obtain ⟨X, hXY, hX⟩ :=
        ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) Y inferInstance rfl hY
      exact ⟨X, hXY.trans hYS.le, hX⟩

/-- The inclusion of a subrepresentation, as an intertwiner. -/
def subrepInclusion (X : Subrepresentation σ) : X.toRepresentation.IntertwiningMap σ :=
  X.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl

theorem subrepInclusion_injective (X : Subrepresentation σ) :
    Function.Injective (subrepInclusion X) :=
  Subtype.val_injective

theorem ne_zero_of_ne_bot {X : Subrepresentation σ} (hX : X ≠ ⊥) :
    ∃ x : X.toSubmodule, x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hX
  refine eq_bot_iff.mpr fun u hu => ?_
  have h := hcon ⟨u, hu⟩
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val h)

end Atom

section Average

variable {D : Type uD} [Group D] (N : Subgroup D) [Fintype (D ⧸ N)]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]
  {U : Type uU} [AddCommGroup U] [Module ℂ U]

/-- Averaging a projection. Let `i : β → τ` be an intertwiner with a linear left inverse `q`, and
`P : α → τ` an intertwiner. If `P w = i y`, then the average of `q ∘ P` sends `w` to `y`. -/
theorem average_eq_of_apply_eq (α : Representation ℂ D W) (β : Representation ℂ D Y)
    (τ : Representation ℂ D U) (i : β.IntertwiningMap τ) (q : U →ₗ[ℂ] Y)
    (hq : ∀ y, q (i y) = y) (P : α.IntertwiningMap τ) {w : W} {y : Y} (hy : P w = i y) :
    FiniteQuotientAveraging.average α β N (q ∘ₗ P.toLinearMap) w = y := by
  have hcard : (Fintype.card (D ⧸ N) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := D ⧸ N)).ne'
  have hterm : ∀ g : D, β g ((q ∘ₗ P.toLinearMap) (α g⁻¹ w)) = y := by
    intro g
    change β g (q (P (α g⁻¹ w))) = y
    rw [P.isIntertwining, hy, ← i.isIntertwining, hq,
      FiniteQuotientAveraging.rep_mul_inv_apply]
  rw [FiniteQuotientAveraging.average_apply]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end Average

section Frobenius

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {U : Type uU} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ J W} {Λ : Representation ℂ H V} {π : Representation ℂ G U}

/-- A nonzero `H`-map from an irreducible `Λ` containing `ρ` into an irreducible `π` induces an
equivalence `c-Ind_H^G Λ ≅ π`. -/
theorem nonempty_compactInduced_equiv (hH : IsOpen (H : Set G)) (hJ : IsOpen (J : Set G))
    (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ) (hint : ∀ x, Intertwines ρ ρ x → x ∈ H)
    (hΛ : IsSmooth Λ) (hΛi : Λ.IsIrreducible)
    (hsurj : Function.Surjective (typeSum hJH ρ Λ)) (φ₀ : TypeMaps hJH ρ Λ) (hφ₀ : φ₀ ≠ 0)
    (hπi : π.IsIrreducible) (T : Λ.IntertwiningMap (π.comp H.subtype)) (hT : T ≠ 0) :
    Nonempty ((compactInduced H Λ).Equiv π) := by
  classical
  have := isIrreducible_compactInduced hJH hH hJ hJc hρ hint hΛ hΛi hsurj φ₀ hφ₀
  have := hπi
  let C := cosetSum H hH π Λ T
  have hC : C ≠ 0 := by
    intro hC
    apply hT
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change T v = 0
    rw [← cosetSum_comp_unitMap H hH π Λ hΛ T v]
    change C (unitMap H hH Λ hΛ v) = 0
    rw [hC]
    rfl
  obtain hb | h0 := Representation.IsIrreducible.bijective_or_eq_zero C
  · exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective C.toLinearMap hb)
      (fun g => LinearMap.ext fun v => LinearMap.congr_fun (C.isIntertwining' g) v)⟩
  · exact absurd h0 hC

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ W] in
/-- A nonzero `J`-map from `ρ` is transported along an equivalence. -/
theorem exists_typeMap_of_equiv {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    {Λ' : Representation ℂ H V'} (E : Λ.Equiv Λ') (h : ∃ φ₀ : TypeMaps hJH ρ Λ, φ₀ ≠ 0) :
    ∃ φ₀ : TypeMaps hJH ρ Λ', φ₀ ≠ 0 := by
  obtain ⟨φ₀, hφ₀⟩ := h
  obtain ⟨w, hw⟩ := exists_apply_ne_zero hJH hφ₀
  refine ⟨(E.toLinearMap ∘ₗ φ₀.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
    (fun j u => ?_), fun h0 => hw (E.injective ?_)⟩
  · change E (φ₀ (ρ j u)) = Λ' (Subgroup.inclusion hJH j) (E (φ₀ u))
    rw [φ₀.isIntertwining]
    exact LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' _) _
  · have h1 := DFunLike.congr_fun h0 w
    exact h1.trans (map_zero E.toIntertwiningMap).symm

omit [IsTopologicalGroup G] [FiniteDimensional ℂ W] in
/-- The properties of an inducing representation used here are invariant under equivalence. -/
theorem inducing_of_equiv {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    {Λ' : Representation ℂ H V'} (E : Λ.Equiv Λ')
    (h : IsSmooth Λ ∧ Λ.IsIrreducible ∧ (∃ φ₀ : TypeMaps hJH ρ Λ, φ₀ ≠ 0) ∧
      ∃ T : Λ.IntertwiningMap (π.comp H.subtype), T ≠ 0) :
    IsSmooth Λ' ∧ Λ'.IsIrreducible ∧ (∃ φ₀ : TypeMaps hJH ρ Λ', φ₀ ≠ 0) ∧
      ∃ T : Λ'.IntertwiningMap (π.comp H.subtype), T ≠ 0 := by
  obtain ⟨hΛ, hΛi, hφ, ⟨T, hT⟩⟩ := h
  refine ⟨isSmooth_of_injective E.symm.toIntertwiningMap E.symm.injective hΛ,
    (isIrreducible_iff_of_equiv E).mp hΛi, exists_typeMap_of_equiv hJH E hφ, ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hT (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
    refine ⟨T.comp E.symm.toIntertwiningMap, fun h0 => hv ?_⟩
    have h1 := DFunLike.congr_fun h0 (E v)
    change T (E.symm (E v)) = 0 at h1
    rwa [Representation.Equiv.symm_apply_apply] at h1

/-- Compact induction of an inducing representation is equivalent to the ambient
irreducible representation. -/
theorem nonempty_compactInduced_equiv_of_inducing (hH : IsOpen (H : Set G))
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ)
    (hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : W ≃ₗ[ℂ] W,
      ∀ (j : J) (w : W), T (ρ j w) = ρ ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (hint : ∀ x, Intertwines ρ ρ x → x ∈ H) (hπi : π.IsIrreducible)
    (h : IsSmooth Λ ∧ Λ.IsIrreducible ∧ (∃ φ₀ : TypeMaps hJH ρ Λ, φ₀ ≠ 0) ∧
      ∃ T : Λ.IntertwiningMap (π.comp H.subtype), T ≠ 0) :
    Nonempty ((compactInduced H Λ).Equiv π) := by
  obtain ⟨hΛ, hΛi, ⟨φ₀, hφ₀⟩, ⟨T, hT⟩⟩ := h
  exact nonempty_compactInduced_equiv hJH hH hJ hJc hρ hint hΛ hΛi
    (typeSum_surjective hJH hnorm hΛi φ₀ hφ₀) φ₀ hφ₀ hπi T hT

end Frobenius

section Exhaustion

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {U : Type uU} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ J W} {π : Representation ℂ G U}

/-- The images of the `J`-maps `ρ → π` span an `H`-subrepresentation of `π|_H`. -/
def typeSubrep
    (hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : W ≃ₗ[ℂ] W,
      ∀ (j : J) (w : W), T (ρ j w) = ρ ⟨h * j * h⁻¹, hn j j.2⟩ (T w)) :
    Subrepresentation (π.comp H.subtype) where
  toSubmodule := LinearMap.range (typeSum hJH ρ (π.comp H.subtype))
  apply_mem_toSubmodule := by
    rintro h _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hf hf'
    | single φ w =>
      rw [typeSum_single]
      exact apply_mem_range_typeSum hJH hnorm h φ w

/-- **Exhaustion** (Bushnell–Kutzko 1993, (6.2.2)). An irreducible admissible representation
`π` of `G` containing `ρ` has a finite-dimensional irreducible smooth `H`-subrepresentation that
contains `ρ`. -/
theorem exists_inducing_subrepresentation (hJ : IsOpen (J : Set G))
    (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ)
    (hnorm : ∀ h ∈ H, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : W ≃ₗ[ℂ] W,
      ∀ (j : J) (w : W), T (ρ j w) = ρ ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (hπ : IsAdmissible π) (φ : ρ.IntertwiningMap (π.comp J.subtype)) (hφ : φ ≠ 0) :
    ∃ X : Subrepresentation (π.comp H.subtype), FiniteDimensional ℂ X.toSubmodule ∧
      IsSmooth X.toRepresentation ∧ X.toRepresentation.IsIrreducible ∧
      (∃ φ₀ : TypeMaps hJH ρ X.toRepresentation, φ₀ ≠ 0) ∧
      ∃ T : X.toRepresentation.IntertwiningMap (π.comp H.subtype), T ≠ 0 := by
  classical
  let S := typeSubrep hJH (π := π) hnorm
  -- `S` consists of vectors fixed by the kernel of `ρ`.
  let K₀ : OpenSubgroup G :=
    { toSubgroup := ρ.ker.map J.subtype
      isOpen' := by
        change IsOpen ((ρ.ker.map J.subtype : Subgroup G) : Set G)
        rw [Subgroup.coe_map]
        exact hJ.isOpenMap_subtype_val _ (isOpen_ker ρ hρ) }
  have hSfix : S.toSubmodule ≤ fixedVectors π K₀.toSubgroup := by
    rintro _ ⟨f, rfl⟩
    refine (mem_fixedVectors_iff (ρ := π) K₀.toSubgroup _).mpr fun k => ?_
    obtain ⟨j, hj, hjk⟩ := Subgroup.mem_map.mp k.2
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [map_add, map_add, hf, hf']
    | single ψ w =>
      rw [typeSum_single]
      have h1 : ψ (ρ j w) = π j (ψ w) := LinearMap.congr_fun (ψ.isIntertwining' j) w
      rw [MonoidHom.mem_ker.mp hj, Module.End.one_apply] at h1
      rw [← hjk]
      exact h1.symm
  have : Module.Finite ℂ (fixedVectors π K₀.toSubgroup) := hπ.2 K₀
  have hSfin : FiniteDimensional ℂ S.toSubmodule := Submodule.finiteDimensional_of_le hSfix
  have hS : S ≠ ⊥ := by
    obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hφ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
    intro hS
    apply hw
    let φ' : TypeMaps hJH ρ (π.comp H.subtype) :=
      φ.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun j u =>
        LinearMap.congr_fun (φ.isIntertwining' j) u
    have hmem : φ w ∈ S.toSubmodule :=
      ⟨Finsupp.single φ' w, typeSum_single hJH ρ (π.comp H.subtype) φ' w⟩
    rw [hS] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  obtain ⟨X, hXS, hX⟩ := exists_isAtom_le S hS
  have hXfin : FiniteDimensional ℂ X.toSubmodule := Submodule.finiteDimensional_of_le hXS
  have hπH : IsSmooth (π.comp H.subtype) := isSmooth_comp H.subtype continuous_subtype_val hπ.1
  have hXs : IsSmooth X.toRepresentation :=
    isSmooth_of_injective (subrepInclusion X) (subrepInclusion_injective X) hπH
  have hXi : X.toRepresentation.IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom X hX
  obtain ⟨x, hx⟩ := ne_zero_of_ne_bot hX.1
  refine ⟨X, hXfin, hXs, hXi, ?_, subrepInclusion X, fun h0 => hx ?_⟩
  swap
  · apply subrepInclusion_injective X
    rw [h0, map_zero]
    rfl
  -- A `J`-equivariant projection onto `X` gives a nonzero `J`-map `ρ → X`.
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective X.toSubmodule.subtype
    (Submodule.ker_subtype _)
  have hq' : ∀ y, q (X.toSubmodule.subtype y) = y := fun y => LinearMap.congr_fun hq y
  obtain ⟨K, hK⟩ := exists_openSubgroup_forall_apply_eq π hπ.1 X.toSubmodule.subtype
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJc
  let ι := TypeMaps hJH ρ (π.comp H.subtype)
  let α : Representation ℂ J (ι →₀ W) := ρ.finsupp ι
  let β : Representation ℂ J X.toSubmodule := X.toRepresentation.comp (Subgroup.inclusion hJH)
  let τ : Representation ℂ J U := π.comp J.subtype
  let i : β.IntertwiningMap τ :=
    X.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
  let P : α.IntertwiningMap τ :=
    (typeSum hJH ρ (π.comp H.subtype)).intertwiningMap_of_isIntertwiningMap α τ
      (fun j f => typeSum_finsupp hJH ρ (π.comp H.subtype) j f)
  let L : (ι →₀ W) →ₗ[ℂ] X.toSubmodule := q ∘ₗ P.toLinearMap
  let N : Subgroup J := ρ.ker ⊓ K.toSubgroup.comap J.subtype
  have hNo : IsOpen (N : Set J) := by
    rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (isOpen_ker ρ hρ).inter (K.isOpen.preimage continuous_subtype_val)
  have : Finite (J ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let := Fintype.ofFinite (J ⧸ N)
  have hL : FiniteQuotientAveraging.IsEquivariantOn α β N L := by
    intro n hn f
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hn
    have h1' : ρ n = 1 := MonoidHom.mem_ker.mp h1
    change q (P (ρ.finsupp ι n f)) = β n (q (P f))
    rw [finsupp_eq_one ρ ι h1', Module.End.one_apply]
    refine (Subtype.ext ?_).symm
    exact hK n h2 _
  let A := FiniteQuotientAveraging.averageMap hL
  obtain ⟨f, hf⟩ : (x : U) ∈ LinearMap.range (typeSum hJH ρ (π.comp H.subtype)) := hXS x.2
  have hAf : A f = x := by
    rw [FiniteQuotientAveraging.averageMap_apply]
    exact average_eq_of_apply_eq N α β τ i q hq' P hf
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ f.support, A (Finsupp.single ψ (f ψ)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum]
    change A (f.sum Finsupp.single) ≠ 0
    rw [Finsupp.sum_single, hAf]
    exact hx
  refine ⟨(A.toLinearMap ∘ₗ Finsupp.lsingle ψ).intertwiningMap_of_isIntertwiningMap _ _
    (fun j w => ?_), fun h0 => hψ (DFunLike.congr_fun h0 (f ψ))⟩
  change A (Finsupp.single ψ (ρ j w)) = β j (A (Finsupp.single ψ w))
  rw [← A.isIntertwining]
  change A (Finsupp.single ψ (ρ j w)) = A (ρ.finsupp ι j (Finsupp.single ψ w))
  rw [Representation.finsupp_single]

end Exhaustion

section Existence

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Subgroup G}
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ J W}

/-- **Existence of an ambient irreducible.** A nonzero finite-dimensional smooth representation
of a compact open subgroup is contained in an irreducible smooth representation of `G`. -/
theorem exists_irreducible_containing [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hJc : IsCompact (J : Set G)) (hρ : IsSmooth ρ) :
    ∃ C : SmoothRep.{0, uG, max uG uW} ℂ G, C.IsIrreducible ∧
      ∃ φ : ρ.IntertwiningMap (C.representation.comp J.subtype), φ ≠ 0 := by
  classical
  have htop : (⊤ : Subrepresentation ρ) ≠ ⊥ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro h
    apply hw
    have hmem : w ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have : FiniteDimensional ℂ (⊤ : Subrepresentation ρ).toSubmodule :=
    FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨X, -, hX⟩ := exists_isAtom_le (⊤ : Subrepresentation ρ) htop
  have hXs : IsSmooth X.toRepresentation :=
    isSmooth_of_injective (subrepInclusion X) (subrepInclusion_injective X) hρ
  have hXi : X.toRepresentation.IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom X hX
  let J' : OpenSubgroup G := ⟨J, hJ⟩
  obtain ⟨C, hC, e, he⟩ :=
    exists_irreducible_ambient_of_open_subgroup J' (V := X.toSubmodule) X.toRepresentation hXs
  -- A `J`-equivariant projection `ρ → X`.
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective X.toSubmodule.subtype
    (Submodule.ker_subtype _)
  have hq' : ∀ y, q (X.toSubmodule.subtype y) = y := fun y => LinearMap.congr_fun hq y
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJc
  have : Finite (J ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ (isOpen_ker ρ hρ)
  let := Fintype.ofFinite (J ⧸ ρ.ker)
  let i : X.toRepresentation.IntertwiningMap ρ := subrepInclusion X
  let P : ρ.IntertwiningMap ρ := Representation.IntertwiningMap.id ρ
  have hL : FiniteQuotientAveraging.IsEquivariantOn ρ X.toRepresentation ρ.ker
      (q ∘ₗ P.toLinearMap) := by
    intro n hn w
    have h1 : ρ n = 1 := MonoidHom.mem_ker.mp hn
    change q (ρ n w) = X.toRepresentation n (q w)
    rw [h1, Module.End.one_apply]
    refine (Subtype.ext ?_).symm
    change ρ n (q w : W) = q w
    rw [h1, Module.End.one_apply]
  let A := FiniteQuotientAveraging.averageMap hL
  obtain ⟨x, hx⟩ := ne_zero_of_ne_bot hX.1
  have hAx : A (x : W) = x := by
    rw [FiniteQuotientAveraging.averageMap_apply]
    exact average_eq_of_apply_eq ρ.ker ρ X.toRepresentation ρ i q hq' P rfl
  refine ⟨C, hC, (e.comp A), fun h0 => hx ?_⟩
  apply he
  have h1 := DFunLike.congr_fun h0 (x : W)
  change e (A (x : W)) = 0 at h1
  rw [hAx] at h1
  rw [h1, map_zero]

end Existence

end Langlands.Induction.Carayol
