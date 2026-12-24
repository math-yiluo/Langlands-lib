import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Reindexing the root pairing of χ-data embeddings and of `Δ_III₂`

Two root pairings `P`, `P'` on the same characters `X` and cocharacters `Y`, with the same
pairing and with roots and coroots matched by a bijection `π` of their index sets, describe the
same root datum. The predicates of `ChiEmbedding` and `DeltaIIITwo` (Γ-splittings, dual Tits
elements, χ-data embeddings, the cocycle and the value of `Δ_III₂`) only see the roots, the
coroots, the pairing and the simple indices, so they are unchanged when `P` is replaced by `P'`,
a base `b` by a base `b'` whose simple indices correspond under `π`, and the simple root
homomorphisms are reindexed along `π`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

universe u v v' w x y y' z

section Reindex

variable {ι : Type v} {ι' : Type v'} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {P' : RootPairing ι' ℤ X Y} {π : ι ≃ ι'}

theorem reflection_reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (i : ι) : P'.reflection (π i) = P.reflection i := by
  ext v
  simp [RootPairing.reflection_apply, hroot, hcoroot, hpair]

theorem coreflection_reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (i : ι) : P'.coreflection (π i) = P.coreflection i := by
  ext v
  simp only [RootPairing.coreflection_apply, RootPairing.root', hroot, hcoroot, hpair]

theorem range_coroot_reindex (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) :
    Set.range P'.coroot = Set.range P.coroot := by
  ext y
  constructor
  · rintro ⟨i', rfl⟩
    exact ⟨π.symm i', by rw [← hcoroot, π.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨π i, hcoroot i⟩

theorem pairingRootFinset_reindex [Fintype ι] [Fintype ι']
    (hroot : ∀ i, P'.root (π i) = P.root i) :
    pairingRootFinset P' = pairingRootFinset P := by
  ext α
  simp only [pairingRootFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', rfl⟩
    exact ⟨π.symm i', by rw [← hroot, π.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨π i, hroot i⟩

/-- The image under the weight representation of a word in the simple reflections. -/
theorem weightHom_list_prod_ofIdx (P : RootPairing ι ℤ X Y) (l : List ι) :
    RootPairing.Equiv.weightHom P
        (((l.map (RootPairing.weylGroup.ofIdx P)).prod : P.weylGroup) : RootPairing.Aut P) =
      (l.map P.reflection).prod := by
  induction l with
  | nil => exact map_one (RootPairing.Equiv.weightHom P)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul, ih]
    congr 1
    exact RootPairing.Equiv.reflection_weightEquiv P i

/-- The coercion of a list of elements of a subtype is the list of their values. -/
theorem list_coe_subtype_eq_map {α : Type*} {p : α → Prop} (l : List (Subtype p)) :
    (l : List α) = l.map Subtype.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg (List.cons (a : α)) ih

theorem weylGroup_eq_iff_weightHom (P : RootPairing ι ℤ X Y) (g g' : P.weylGroup) :
    g = g' ↔ RootPairing.Equiv.weightHom P (g : RootPairing.Aut P) =
      RootPairing.Equiv.weightHom P (g' : RootPairing.Aut P) :=
  ⟨fun h => h ▸ rfl, fun h => Subtype.ext (RootPairing.Equiv.weightHom_injective P h)⟩

/-- A word in the reflections of `P`, reindexed along `π`, has the same image in the
automorphisms of `X` as a word in the reflections of `P'`. -/
theorem weightHom_list_prod_reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (l : List ι) :
    RootPairing.Equiv.weightHom P'
        ((((l.map π).map (RootPairing.weylGroup.ofIdx P')).prod : P'.weylGroup) :
          RootPairing.Aut P') =
      RootPairing.Equiv.weightHom P
        (((l.map (RootPairing.weylGroup.ofIdx P)).prod : P.weylGroup) : RootPairing.Aut P) := by
  rw [weightHom_list_prod_ofIdx, weightHom_list_prod_ofIdx, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => reflection_reindex hpair hroot hcoroot i

theorem basePositive_reindex {b : P.Base} {b' : P'.Base}
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support) :
    basePositive P' b' = basePositive P b := by
  have himg : P'.coroot '' (b'.support : Set ι') = P.coroot '' (b.support : Set ι) := by
    ext y
    constructor
    · rintro ⟨i', hi', rfl⟩
      exact ⟨π.symm i', (hb _).2 (by simpa using hi'), by rw [← hcoroot, π.apply_symm_apply]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨π i, (hb i).1 hi, hcoroot i⟩
  funext α
  apply propext
  simp only [basePositive, himg]
  constructor
  · rintro ⟨i', rfl, h⟩
    refine ⟨π.symm i', by rw [← hroot, π.apply_symm_apply], ?_⟩
    rw [← hcoroot, π.apply_symm_apply]
    exact h
  · rintro ⟨i, rfl, h⟩
    exact ⟨π i, hroot i, by rw [hcoroot]; exact h⟩

/-- A base of `P'` gives a base of `P` whose simple indices correspond under `π`. -/
theorem exists_base_reindex (hroot : ∀ i, P'.root (π i) = P.root i)
    (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) (b' : P'.Base) :
    ∃ b : P.Base, ∀ i, i ∈ b.support ↔ π i ∈ b'.support := by
  classical
  have hr : (P.root : ι → X) ∘ π.symm = P'.root := funext fun i' => by
    simp only [Function.comp_apply]
    rw [← hroot, π.apply_symm_apply]
  have hc : (P.coroot : ι → Y) ∘ π.symm = P'.coroot := funext fun i' => by
    simp only [Function.comp_apply]
    rw [← hcoroot, π.apply_symm_apply]
  have hs : ((b'.support.image π.symm : Finset ι) : Set ι) = π.symm '' (b'.support : Set ι') :=
    Finset.coe_image
  have hri : P.root '' (π.symm '' (b'.support : Set ι')) = P'.root '' b'.support := by
    rw [← Set.image_comp, hr]
  have hci : P.coroot '' (π.symm '' (b'.support : Set ι')) = P'.coroot '' b'.support := by
    rw [← Set.image_comp, hc]
  refine ⟨{ support := b'.support.image π.symm
            linearIndepOn_root := ?_
            linearIndepOn_coroot := ?_
            root_mem_or_neg_mem := fun i => ?_
            coroot_mem_or_neg_mem := fun i => ?_ }, fun i => ?_⟩
  · rw [hs, ← linearIndepOn_equiv, hr]
    exact b'.linearIndepOn_root
  · rw [hs, ← linearIndepOn_equiv, hc]
    exact b'.linearIndepOn_coroot
  · rw [hs, hri, ← hroot]
    exact b'.root_mem_or_neg_mem (π i)
  · rw [hs, hci, ← hcoroot]
    exact b'.coroot_mem_or_neg_mem (π i)
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨i', hi', rfl⟩
      simpa using hi'
    · intro hi
      exact ⟨π i, hi, π.symm_apply_apply i⟩

end Reindex

section DualSplitting

variable {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι : Type v} {ι' : Type v'} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {P' : RootPairing ι' ℤ X Y} {π : ι ≃ ι'}
  {b : P.Base} {b' : P'.Base}

theorem IsDualSimpleTitsElement.reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {x' : ι' → Multiplicative ℂ →* ComplexGL n} {i : ι} (hx : x' (π i) = x i)
    {m : ComplexGL n} (h : IsDualSimpleTitsElement grp P j x i m) :
    IsDualSimpleTitsElement grp P' j x' (π i) m := by
  obtain ⟨u, hu, hm, ht⟩ := h
  refine ⟨u, by rw [hcoroot]; exact hu, by rw [hx]; exact hm, ?_⟩
  rw [coreflection_reindex hpair hroot hcoroot]
  exact ht

theorem IsDualTitsElement.reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {x' : ι' → Multiplicative ℂ →* ComplexGL n} (hx : ∀ i ∈ b.support, x' (π i) = x i)
    {ω : P.weylGroup} {m : ComplexGL n} (h : IsDualTitsElement grp P b j x ω m) :
    ∃ ω' : P'.weylGroup, IsDualTitsElement grp P' b' j x' ω' m := by
  obtain ⟨l, ms, hl, hmin, hF, rfl⟩ := h
  simp only [list_coe_subtype_eq_map] at hl hmin hF
  let f : b.support → b'.support := fun i => ⟨π i, (hb i).1 i.2⟩
  let g : b'.support → b.support := fun i' => ⟨π.symm i', (hb _).2 (by simp)⟩
  have hf : ∀ l₀ : List b.support, (l₀.map f).map Subtype.val = (l₀.map Subtype.val).map π :=
    fun l₀ => by
      simp only [List.map_map]
      rfl
  have hg : ∀ l₀ : List b'.support, ((l₀.map g).map Subtype.val).map π = l₀.map Subtype.val :=
    fun l₀ => by
      simp only [List.map_map]
      exact List.map_congr_left fun i' _ => by simp [g]
  refine ⟨((((l.map f).map Subtype.val).map (RootPairing.weylGroup.ofIdx P')).prod),
    l.map f, ms, ?_, fun l' hl' => ?_, ?_, rfl⟩
  · rw [list_coe_subtype_eq_map]
  · rw [list_coe_subtype_eq_map] at hl'
    rw [List.length_map]
    refine (hmin (l'.map g) ?_).trans (List.length_map _).le
    rw [← hl, weylGroup_eq_iff_weightHom]
    have e1 := weightHom_list_prod_reindex hpair hroot hcoroot ((l'.map g).map Subtype.val)
    have e2 := weightHom_list_prod_reindex hpair hroot hcoroot (l.map Subtype.val)
    rw [hg] at e1
    rw [← hf] at e2
    refine e1.symm.trans (Eq.trans ?_ e2)
    exact congrArg (fun g : P'.weylGroup => RootPairing.Equiv.weightHom P' (g : RootPairing.Aut P'))
      hl'
  · rw [list_coe_subtype_eq_map, hf, List.forall₂_map_left_iff, List.forall₂_map_left_iff]
    rw [List.forall₂_map_left_iff] at hF
    exact List.Forall₂.imp (fun (i : b.support) m' h =>
      IsDualSimpleTitsElement.reindex grp hpair hroot hcoroot (hx i i.2) h) hF

theorem IsDualSplitting.reindex (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {x' : ι' → Multiplicative ℂ →* ComplexGL n} (hx : ∀ i ∈ b.support, x' (π i) = x i)
    {s₀ : W → ComplexGL n} (h : IsDualSplitting grp P b j x s₀) :
    IsDualSplitting grp P' b' j x' s₀ := by
  have hsupp : ∀ i' ∈ b'.support, ∃ i ∈ b.support, π i = i' := fun i' hi' =>
    ⟨π.symm i', (hb _).2 (by simpa using hi'), π.apply_symm_apply i'⟩
  refine ⟨h.torus_mem, h.injective, h.centralizer_le, fun y' hy' => ?_, fun i' hi' => ?_,
    fun i' hi' => ?_, h.section_mem, h.section_mul, h.section_torus, fun w i' hi' => ?_⟩
  · rw [range_coroot_reindex hcoroot]
    exact h.roots_eq y' hy'
  · obtain ⟨i, hi, rfl⟩ := hsupp i' hi'
    rw [hcoroot, hx i hi]
    exact h.root_hom i hi
  · obtain ⟨i, hi, rfl⟩ := hsupp i' hi'
    rw [hx i hi]
    exact h.root_injective i hi
  · obtain ⟨i, hi, rfl⟩ := hsupp i' hi'
    obtain ⟨i₂, hi₂, h₂⟩ := h.section_root w i hi
    exact ⟨π i₂, (hb i₂).1 hi₂, fun c => by rw [hx i hi, hx i₂ hi₂]; exact h₂ c⟩

variable {Γ : Type y} [Group Γ]

theorem IsGaloisWeylTwist.reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support) {ρY : Representation ℤ Γ Y} {q : W →* Γ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {x' : ι' → Multiplicative ℂ →* ComplexGL n} (hx : ∀ i ∈ b.support, x' (π i) = x i)
    {s₀ : W → ComplexGL n} {w : W} {ω : P.weylGroup} {m : ComplexGL n}
    (h : IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m) :
    ∃ ω' : P'.weylGroup, IsGaloisWeylTwist grp P' b' ρY q j x' s₀ w ω' m := by
  obtain ⟨ω', h'⟩ := IsDualTitsElement.reindex grp hpair hroot hcoroot hb hx h.1
  exact ⟨ω', h', h.2⟩

theorem IsChiEmbedding.reindex [Fintype ι] [Fintype ι'] (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support) {ρX : Representation ℤ Γ X}
    {ρY : Representation ℤ Γ Y} {q : W →* Γ} {χ : X → W → ℂˣ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {x' : ι' → Multiplicative ℂ →* ComplexGL n} (hx : ∀ i ∈ b.support, x' (π i) = x i)
    {s₀ c : W → ComplexGL n} (h : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c) :
    IsChiEmbedding grp P' b' ρX ρY q χ j x' s₀ c := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, hw⟩ := h
  have hR := pairingRootFinset_reindex hroot (P := P) (P' := P')
  have hB := basePositive_reindex hroot hcoroot hb
  refine ⟨by rw [hR]; exact hχ, Λ, S, v₀, v₁, by rw [hR]; exact hch, fun w => ?_⟩
  obtain ⟨ω, m, htw, hcw⟩ := hw w
  obtain ⟨ω', ht'⟩ := IsGaloisWeylTwist.reindex grp hpair hroot hcoroot hb hx htw
  refine ⟨ω', m, ht', ?_⟩
  rw [hpair, hR, hB]
  exact hcw

end DualSplitting

section Galois

variable {Γ : Type y} [Group Γ] {ι : Type v} {ι' : Type v'} {X : Type w} [AddCommGroup X]
  {Y : Type x} [AddCommGroup Y] {P : RootPairing ι ℤ X Y} {P' : RootPairing ι' ℤ X Y}
  {π : ι ≃ ι'}

theorem IsGaloisRootPairing.reindex (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
    (h : IsGaloisRootPairing ρX ρY P) : IsGaloisRootPairing ρX ρY P' := by
  refine ⟨fun σ x' y' => by rw [hpair]; exact h.pairing σ x' y', fun σ i' => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective i'
  obtain ⟨i₂, h₁, h₂⟩ := h.root σ i
  exact ⟨π i₂, by rw [hroot, hroot]; exact h₁, by rw [hcoroot, hcoroot]; exact h₂⟩

theorem IsRootSubpairing.reindex {ιH : Type y} {ιH' : Type y'} {PH : RootPairing ιH ℤ X Y}
    {PH' : RootPairing ιH' ℤ X Y} {πH : ιH ≃ ιH'} (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hpairH : PH'.toLinearMap = PH.toLinearMap) (hrootH : ∀ i, PH'.root (πH i) = PH.root i)
    (hcorootH : ∀ i, PH'.coroot (πH i) = PH.coroot i) (h : IsRootSubpairing P PH) :
    IsRootSubpairing P' PH' := by
  refine ⟨by rw [hpairH, hpair]; exact h.pairing, fun iH' => ?_⟩
  obtain ⟨iH, rfl⟩ := πH.surjective iH'
  obtain ⟨i, h₁, h₂⟩ := h.root iH
  exact ⟨π i, by rw [hrootH, hroot]; exact h₁, by rw [hcorootH, hcoroot]; exact h₂⟩

/-- Two root subpairings `PH ⊆ P` and `PH' ⊆ P'` with the same set of roots, where `P'` is `P`
reindexed along `π`, differ by a reindexing `πH` matching pairings, roots and coroots. -/
theorem exists_subpairing_reindex {ιH : Type y} {ιH' : Type y'} {PH : RootPairing ιH ℤ X Y}
    {PH' : RootPairing ιH' ℤ X Y} (hpair : P'.toLinearMap = P.toLinearMap)
    (hroot : ∀ i, P'.root (π i) = P.root i) (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i)
    (hsub : IsRootSubpairing P PH) (hsub' : IsRootSubpairing P' PH')
    (hrange : Set.range PH'.root = Set.range PH.root) :
    ∃ πH : ιH ≃ ιH', PH'.toLinearMap = PH.toLinearMap ∧ (∀ i, PH'.root (πH i) = PH.root i) ∧
      ∀ i, PH'.coroot (πH i) = PH.coroot i := by
  let πH : ιH ≃ ιH' := (Equiv.ofInjective PH.root PH.root.injective).trans
    ((Set.equivOfEq hrange.symm).trans (Equiv.ofInjective PH'.root PH'.root.injective).symm)
  have hrootH : ∀ i, PH'.root (πH i) = PH.root i := fun i => by
    change PH'.root ((Equiv.ofInjective PH'.root PH'.root.injective).symm _) = _
    exact congrArg Subtype.val ((Equiv.ofInjective PH'.root PH'.root.injective).apply_symm_apply _)
  refine ⟨πH, by rw [hsub'.pairing, hsub.pairing, hpair], hrootH, fun i => ?_⟩
  obtain ⟨i₁, h₁, h₁'⟩ := hsub.root i
  obtain ⟨i₂, h₂, h₂'⟩ := hsub'.root (πH i)
  have hi : i₂ = π i₁ := P'.root.injective (by rw [← h₂, hrootH, h₁, hroot])
  rw [h₂', h₁', hi, hcoroot]

end Galois

section DeltaIIITwo

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {ι : Type v} {ι' : Type v'} {ιH : Type y} {ιH' : Type y'} [Fintype ι] [Fintype ι']
  [Fintype ιH] [Fintype ιH'] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {P' : RootPairing ι' ℤ X Y} {π : ι ≃ ι'}
  {PH : RootPairing ιH ℤ X Y} {PH' : RootPairing ιH' ℤ X Y} {πH : ιH ≃ ιH'}
  {b : P.Base} {b' : P'.Base} {bH : PH.Base} {bH' : PH'.Base}
  {Γ : Type z} [Group Γ] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)

theorem IsDeltaIIITwoCocycle.reindex
    (hpair : P'.toLinearMap = P.toLinearMap) (hroot : ∀ i, P'.root (π i) = P.root i)
    (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    (hpairH : PH'.toLinearMap = PH.toLinearMap) (hrootH : ∀ i, PH'.root (πH i) = PH.root i)
    (hcorootH : ∀ i, PH'.coroot (πH i) = PH.coroot i)
    (hbH : ∀ i, i ∈ bH.support ↔ πH i ∈ bH'.support)
    {χ : X → W → ℂˣ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i ∈ b.support, x' (π i) = x i) (hxH : ∀ i ∈ bH.support, xH' (πH i) = xH i)
    {s₀ sH : W → ComplexGL L.n} {c : W → Multiplicative Y →* ℂˣ}
    (h : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c) :
    IsDeltaIIITwoCocycle D P' b' PH' bH' ρX ρY q χ j x' xH' s₀ sH c := by
  obtain ⟨hG, hH, cG, cH, hcG, hcH, hc⟩ := h
  exact ⟨IsDualSplitting.reindex L.group hcoroot hb hx hG,
    IsDualSplitting.reindex D.group hcorootH hbH hxH hH, cG, cH,
    IsChiEmbedding.reindex L.group hpair hroot hcoroot hb hx hcG,
    IsChiEmbedding.reindex D.group hpairH hrootH hcorootH hbH hxH hcH, hc⟩

theorem IsDeltaIIITwoValue.reindex
    (hpair : P'.toLinearMap = P.toLinearMap) (hroot : ∀ i, P'.root (π i) = P.root i)
    (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    (hpairH : PH'.toLinearMap = PH.toLinearMap) (hrootH : ∀ i, PH'.root (πH i) = PH.root i)
    (hcorootH : ∀ i, PH'.coroot (πH i) = PH.coroot i)
    (hbH : ∀ i, i ∈ bH.support ↔ πH i ∈ bH'.support)
    {T : Type*} [CommGroup T] {pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ} {γT : T}
    {χ : X → W → ℂˣ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i ∈ b.support, x' (π i) = x i) (hxH : ∀ i ∈ bH.support, xH' (πH i) = xH i)
    {s₀ sH : W → ComplexGL L.n} {v : ℂˣ}
    (h : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v) :
    IsDeltaIIITwoValue D P' b' PH' bH' ρX ρY q pair γT χ j x' xH' s₀ sH v := by
  obtain ⟨hgal, hgalH, hsub, hpr, c, hc, hv⟩ := h
  exact ⟨hgal.reindex hpair hroot hcoroot, hgalH.reindex hpairH hrootH hcorootH,
    hsub.reindex hpair hroot hcoroot hpairH hrootH hcorootH, hpr, c,
    hc.reindex D ρX ρY q hpair hroot hcoroot hb hpairH hrootH hcorootH hbH hx hxH, hv⟩

theorem isDeltaIIITwoValue_reindex_iff
    (hpair : P'.toLinearMap = P.toLinearMap) (hroot : ∀ i, P'.root (π i) = P.root i)
    (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    (hpairH : PH'.toLinearMap = PH.toLinearMap) (hrootH : ∀ i, PH'.root (πH i) = PH.root i)
    (hcorootH : ∀ i, PH'.coroot (πH i) = PH.coroot i)
    (hbH : ∀ i, i ∈ bH.support ↔ πH i ∈ bH'.support)
    {T : Type*} [CommGroup T] (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i ∈ b.support, x' (π i) = x i) (hxH : ∀ i ∈ bH.support, xH' (πH i) = xH i)
    (s₀ sH : W → ComplexGL L.n) (v : ℂˣ) :
    IsDeltaIIITwoValue D P' b' PH' bH' ρX ρY q pair γT χ j x' xH' s₀ sH v ↔
      IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v := by
  have hroot' : ∀ i', P.root (π.symm i') = P'.root i' := fun i' => by
    rw [← hroot, π.apply_symm_apply]
  have hcoroot' : ∀ i', P.coroot (π.symm i') = P'.coroot i' := fun i' => by
    rw [← hcoroot, π.apply_symm_apply]
  have hb' : ∀ i', i' ∈ b'.support ↔ π.symm i' ∈ b.support := fun i' => by
    rw [hb, π.apply_symm_apply]
  have hx' : ∀ i' ∈ b'.support, x (π.symm i') = x' i' := fun i' hi' => by
    rw [← hx _ ((hb' i').1 hi'), π.apply_symm_apply]
  have hrootH' : ∀ i', PH.root (πH.symm i') = PH'.root i' := fun i' => by
    rw [← hrootH, πH.apply_symm_apply]
  have hcorootH' : ∀ i', PH.coroot (πH.symm i') = PH'.coroot i' := fun i' => by
    rw [← hcorootH, πH.apply_symm_apply]
  have hbH' : ∀ i', i' ∈ bH'.support ↔ πH.symm i' ∈ bH.support := fun i' => by
    rw [hbH, πH.apply_symm_apply]
  have hxH' : ∀ i' ∈ bH'.support, xH (πH.symm i') = xH' i' := fun i' hi' => by
    rw [← hxH _ ((hbH' i').1 hi'), πH.apply_symm_apply]
  exact ⟨fun h => h.reindex D ρX ρY q hpair.symm hroot' hcoroot' hb' hpairH.symm hrootH'
      hcorootH' hbH' hx' hxH',
    fun h => h.reindex D ρX ρY q hpair hroot hcoroot hb hpairH hrootH hcorootH hbH hx hxH⟩

/-- `Δ_III₂` is unchanged by reindexing the root pairings of `G` and `H` along bijections matching
the pairings, roots, coroots, simple indices and simple root homomorphisms. -/
theorem deltaIIITwo_reindex
    (hpair : P'.toLinearMap = P.toLinearMap) (hroot : ∀ i, P'.root (π i) = P.root i)
    (hcoroot : ∀ i, P'.coroot (π i) = P.coroot i) (hb : ∀ i, i ∈ b.support ↔ π i ∈ b'.support)
    (hpairH : PH'.toLinearMap = PH.toLinearMap) (hrootH : ∀ i, PH'.root (πH i) = PH.root i)
    (hcorootH : ∀ i, PH'.coroot (πH i) = PH.coroot i)
    (hbH : ∀ i, i ∈ bH.support ↔ πH i ∈ bH'.support)
    {T : Type*} [CommGroup T] (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i ∈ b.support, x' (π i) = x i) (hxH : ∀ i ∈ bH.support, xH' (πH i) = xH i)
    (s₀ sH : W → ComplexGL L.n) :
    deltaIIITwo D P' b' PH' bH' ρX ρY q pair γT χ j x' xH' s₀ sH =
      deltaIIITwo D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH := by
  have hQ : IsDeltaIIITwoValue D P' b' PH' bH' ρX ρY q pair γT χ j x' xH' s₀ sH =
      IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH :=
    funext fun v => propext (isDeltaIIITwoValue_reindex_iff D ρX ρY q hpair hroot hcoroot hb
      hpairH hrootH hcorootH hbH pair γT χ j hx hxH s₀ sH v)
  unfold deltaIIITwo
  rw [hQ]

end DeltaIIITwo

end Langlands.Endoscopy.TransferFactor
