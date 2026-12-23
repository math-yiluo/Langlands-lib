import Langlands.Endoscopy.Cover.FiniteDescent

/-! # Transport of χ-data embeddings along an isomorphism of lattices

Proof of `Langlands.Endoscopy.Cover.ChiEmbeddingTransportStatement`: Γ-splittings
(`IsDualSplitting`) and χ-data embeddings (`IsChiEmbedding`, Langlands–Shelstad §2.6) are
invariant under transport of the lattice data along isomorphisms `eX : X ≃ X'`, `eY : Y ≃ Y'`
satisfying `IsPairingTransport`, with the same matrix part.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open TransferFactor Langlands.Endoscopy.Parameter Multiplicative

universe u v v' w x y

section DualTransport

variable {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']

@[simp] theorem dualTransport_apply_ofAdd (eY : Y ≃+ Y') (t : Multiplicative Y →* ℂˣ) (y : Y') :
    dualTransport eY t (ofAdd y) = t (ofAdd (eY.symm y)) := rfl

@[simp] theorem dualTransport_symm_dualTransport (eY : Y ≃+ Y') (t : Multiplicative Y →* ℂˣ) :
    dualTransport eY.symm (dualTransport eY t) = t := by
  refine MonoidHom.ext fun y => ?_
  change t (ofAdd (eY.symm (eY.symm.symm (toAdd y)))) = t (ofAdd (toAdd y))
  rw [AddEquiv.symm_symm, AddEquiv.symm_apply_apply]

@[simp] theorem dualTransport_dualTransport_symm (eY : Y ≃+ Y') (t : Multiplicative Y' →* ℂˣ) :
    dualTransport eY (dualTransport eY.symm t) = t := by
  refine MonoidHom.ext fun y => ?_
  change t (ofAdd (eY.symm.symm (eY.symm (toAdd y)))) = t (ofAdd (toAdd y))
  rw [AddEquiv.symm_symm, AddEquiv.apply_symm_apply]

theorem dualTransport_surjective (eY : Y ≃+ Y') : Function.Surjective (dualTransport eY) :=
  fun t => ⟨dualTransport eY.symm t, dualTransport_dualTransport_symm eY t⟩

/-- `dualTransport eY` carries the dual `t ↦ t ∘ f` of an endomorphism `f` of `Y` to the dual of
an endomorphism `f'` of `Y'` with `eY ∘ f = f' ∘ eY`. -/
theorem dualTransport_comp (eY : Y ≃+ Y') (f : Y →+ Y) (f' : Y' →+ Y')
    (hf : ∀ y, eY (f y) = f' (eY y)) (t : Multiplicative Y →* ℂˣ) :
    dualTransport eY (t.comp f.toMultiplicative) =
      (dualTransport eY t).comp f'.toMultiplicative := by
  refine MonoidHom.ext fun y => ?_
  have key : f (eY.symm (toAdd y)) = eY.symm (f' (toAdd y)) := by
    apply eY.injective
    rw [hf, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change t (ofAdd (f (eY.symm (toAdd y)))) = t (ofAdd (eY.symm (f' (toAdd y))))
  rw [key]

end DualTransport

section Stabilizers

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type x} [AddCommGroup X] {ρ : Representation ℤ Γ X}

theorem plusStabilizer_le_pmStabilizer (α : X) :
    plusStabilizer q ρ α ≤ pmStabilizer q ρ α :=
  fun _ hw => Or.inl hw

theorem neg_mem_plusStabilizer {α : X} {v : W} (hv : v ∈ plusStabilizer q ρ α) :
    v ∈ plusStabilizer q ρ (-α) := by
  have hv' : ρ (q v) α = α := hv
  change ρ (q v) (-α) = -α
  rw [map_neg, hv']

theorem conj_mem_plusStabilizer {α : X} {v : W} (hv : v ∈ plusStabilizer q ρ α) (w : W) :
    w * v * w⁻¹ ∈ plusStabilizer q ρ (ρ (q w) α) := by
  have hv' : ρ (q v) α = α := hv
  change ρ (q (w * v * w⁻¹)) (ρ (q w) α) = ρ (q w) α
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Representation.inv_self_apply, hv']

theorem mul_self_mem_plusStabilizer {α : X} {v : W} (hv : ρ (q v) α = -α) :
    v * v ∈ plusStabilizer q ρ α := by
  change ρ (q (v * v)) α = α
  rw [map_mul, map_mul, Module.End.mul_apply, hv, map_neg, hv, neg_neg]

/-- For a right transversal `S` of `H` in `A`, the element `a (t_a)⁻¹` lies in `H`, where `t_a`
is the representative of `H a` in `S`. -/
theorem mul_inv_cosetRep_mem {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S)
    {a : W} (ha : a ∈ A) : a * (cosetRep H S a)⁻¹ ∈ H := by
  have hex : ∃ t, t ∈ S ∧ a * t⁻¹ ∈ H := (hS.2 a ha).exists
  rw [cosetRep, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

theorem cosetCocycle_mem {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S)
    {t w : W} (ha : t * w ∈ A) : cosetCocycle H S t w ∈ H :=
  mul_inv_cosetRep_mem hS ha

end Stabilizers

/-- A list of elements of a subtype, coerced to a list of the ambient type, is its image under
`Subtype.val`. -/
theorem coe_subtype_list_eq {ι : Type w} {p : ι → Prop} (l : List (Subtype p)) :
    (l : List ι) = l.map Subtype.val := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a.val :: ·) ih

theorem mem_map_addEquiv_iff {A : Type x} {B : Type y} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (R : Finset A) (a : A) : e a ∈ R.map e.toEquiv.toEmbedding ↔ a ∈ R :=
  Finset.mem_map' e.toEquiv.toEmbedding

section RootHom

variable {W : Type u} [Group W] {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']
  {eY : Y ≃+ Y'} {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL n}

/-- Root homomorphisms for `j` and the character `y` are root homomorphisms for `j'` and `eY y`,
when `j' ∘ dualTransport eY = j`. -/
theorem isDualRootHom_transport (hj : ∀ t, j' (dualTransport eY t) = j t) (y : Y)
    (u : Multiplicative ℂ →* ComplexGL n) :
    IsDualRootHom grp j' (eY y) u ↔ IsDualRootHom grp j y u := by
  unfold IsDualRootHom
  refine and_congr Iff.rfl ⟨fun H t c => ?_, fun H t' c => ?_⟩
  · have := H (dualTransport eY t) c
    rwa [hj, dualTransport_apply_ofAdd, AddEquiv.symm_apply_apply] at this
  · obtain ⟨t, rfl⟩ := dualTransport_surjective eY t'
    rw [hj, dualTransport_apply_ofAdd, AddEquiv.symm_apply_apply]
    exact H t c

theorem dualTransport_symm_spec (hj : ∀ t, j' (dualTransport eY t) = j t) (t : Multiplicative Y' →* ℂˣ) :
    j (dualTransport eY.symm t) = j' t := by
  rw [← hj, dualTransport_dualTransport_symm]

end RootHom

namespace IsPairingTransport

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {Γ' : Type v'} [Group Γ']
  {q : W →* Γ} {q' : W →* Γ'}
  {ι : Type w} {X X' : Type x} [AddCommGroup X] [AddCommGroup X']
  {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {ρX' : Representation ℤ Γ' X'} {ρY' : Representation ℤ Γ' Y'}
  {P : RootPairing ι ℤ X Y} {P' : RootPairing ι ℤ X' Y'} {eX : X ≃+ X'} {eY : Y ≃+ Y'}
  (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY)

include h

/-- The inverse isomorphisms transport the second data back to the first. -/
theorem symm : IsPairingTransport q' q ρX' ρY' ρX ρY P' P eX.symm eY.symm where
  actX w a := by
    apply eX.injective
    rw [h.actX, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  actY w a := by
    apply eY.injective
    rw [h.actY, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  pairing a b := by
    rw [← h.pairing, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  root i := by rw [h.root, AddEquiv.symm_apply_apply]
  coroot i := by rw [h.coroot, AddEquiv.symm_apply_apply]

theorem actX_inv (w : W) (a : X) : eX (ρX (q w)⁻¹ a) = ρX' (q' w)⁻¹ (eX a) := by
  rw [← map_inv, ← map_inv, h.actX]

theorem actY_inv (w : W) (a : Y) : eY (ρY (q w)⁻¹ a) = ρY' (q' w)⁻¹ (eY a) := by
  rw [← map_inv, ← map_inv, h.actY]

theorem plusStabilizer_eq (α : X) : plusStabilizer q' ρX' (eX α) = plusStabilizer q ρX α := by
  ext w
  change ρX' (q' w) (eX α) = eX α ↔ ρX (q w) α = α
  rw [← h.actX, eX.injective.eq_iff]

theorem pmStabilizer_eq (α : X) : pmStabilizer q' ρX' (eX α) = pmStabilizer q ρX α := by
  ext w
  change ρX' (q' w) (eX α) = eX α ∨ ρX' (q' w) (eX α) = -eX α ↔
    ρX (q w) α = α ∨ ρX (q w) α = -α
  rw [← h.actX, ← map_neg eX, eX.injective.eq_iff, eX.injective.eq_iff]

/-! ### Reflections and Weyl groups -/

theorem reflection_apply (i : ι) (a : X) : eX (P.reflection i a) = P'.reflection i (eX a) := by
  have hp : P'.toLinearMap.flip (P'.coroot i) (eX a) = P.toLinearMap.flip (P.coroot i) a := by
    rw [LinearMap.flip_apply, LinearMap.flip_apply, h.coroot, h.pairing]
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_zsmul, ← h.root,
    RootPairing.coroot', RootPairing.coroot', hp]

theorem coreflection_apply (i : ι) (a : Y) :
    eY (P.coreflection i a) = P'.coreflection i (eY a) := by
  have hp : P'.toLinearMap (P'.root i) (eY a) = P.toLinearMap (P.root i) a := by
    rw [h.root, h.pairing]
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_zsmul,
    ← h.coroot, RootPairing.root', RootPairing.root', hp]

theorem weylWord_smul (l : List ι) (a : X) :
    eX ((l.map (RootPairing.weylGroup.ofIdx P)).prod • a) =
      (l.map (RootPairing.weylGroup.ofIdx P')).prod • eX a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, h.reflection_apply, ih]

omit h in
theorem weylGroup_ext {Q : RootPairing ι ℤ X Y} {g g' : Q.weylGroup}
    (H : ∀ a : X, g • a = g' • a) : g = g' :=
  Subtype.ext (RootPairing.Equiv.weightHom_injective Q (LinearEquiv.ext H))

/-- Two words in the simple reflections with the same product in the Weyl group of `P` have the
same product in the Weyl group of `P'`. -/
theorem weylWord_eq {l₁ l₂ : List ι}
    (hw : (l₁.map (RootPairing.weylGroup.ofIdx P)).prod =
      (l₂.map (RootPairing.weylGroup.ofIdx P)).prod) :
    (l₁.map (RootPairing.weylGroup.ofIdx P')).prod =
      (l₂.map (RootPairing.weylGroup.ofIdx P')).prod := by
  refine weylGroup_ext fun a' => ?_
  obtain ⟨a, rfl⟩ := eX.surjective a'
  rw [← h.weylWord_smul, ← h.weylWord_smul, hw]

/-! ### Dual tori -/

theorem dualTransport_coreflection (i : ι) (t : Multiplicative Y →* ℂˣ) :
    dualTransport eY (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) =
      (dualTransport eY t).comp (P'.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative :=
  dualTransport_comp eY _ _ (h.coreflection_apply i) t

theorem dualTransport_galois (w : W) (t : Multiplicative Y →* ℂˣ) :
    dualTransport eY (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative) =
      (dualTransport eY t).comp (ρY' (q' w)⁻¹).toAddMonoidHom.toMultiplicative :=
  dualTransport_comp eY _ _ (h.actY_inv w) t

theorem dualTransport_tensorPoint (z : ℂˣ) (α : X) :
    dualTransport eY (tensorPoint P.toLinearMap z α) = tensorPoint P'.toLinearMap z (eX α) := by
  refine MonoidHom.ext fun y => ?_
  have hy : P.toLinearMap α (eY.symm (toAdd y)) = P'.toLinearMap (eX α) (toAdd y) := by
    rw [← h.pairing, AddEquiv.apply_symm_apply]
  change zpowersHom ℂˣ z (ofAdd (P.toLinearMap α (eY.symm (toAdd y)))) =
    zpowersHom ℂˣ z (ofAdd (P'.toLinearMap (eX α) (toAdd y)))
  rw [hy]

/-! ### Γ-splittings -/

section Splitting

variable {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL n}

theorem isDualSplitting {b : P.Base} {b' : P'.Base} (hb : b'.support = b.support)
    (hj : ∀ t, j' (dualTransport eY t) = j t) (xs : ι → Multiplicative ℂ →* ComplexGL n)
    (s₀ : W → ComplexGL n) (hs : IsDualSplitting grp P b j xs s₀) :
    IsDualSplitting grp P' b' j' xs s₀ where
  torus_mem t' := by
    obtain ⟨t, rfl⟩ := dualTransport_surjective eY t'
    rw [hj]
    exact hs.torus_mem t
  injective t₁ t₂ heq := by
    obtain ⟨t₁, rfl⟩ := dualTransport_surjective eY t₁
    obtain ⟨t₂, rfl⟩ := dualTransport_surjective eY t₂
    rw [hj, hj] at heq
    rw [hs.injective heq]
  centralizer_le g hg hcomm := by
    obtain ⟨t, ht⟩ := hs.centralizer_le g hg fun t => by
      rw [← hj]
      exact hcomm _
    exact ⟨dualTransport eY t, by rw [hj, ht]⟩
  roots_eq y' hy' := by
    obtain ⟨y, rfl⟩ := eY.surjective y'
    have hy : y ≠ 0 := by
      rintro rfl
      exact hy' (map_zero eY)
    simp only [isDualRootHom_transport grp hj]
    rw [hs.roots_eq y hy]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, h.coroot i⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, eY.injective (by rw [← hi, h.coroot])⟩
  root_hom i hi := by
    rw [h.coroot]
    exact (isDualRootHom_transport grp hj _ _).2 (hs.root_hom i (hb ▸ hi))
  root_injective i hi := hs.root_injective i (hb ▸ hi)
  section_mem := hs.section_mem
  section_mul := hs.section_mul
  section_torus w t' := by
    obtain ⟨t, rfl⟩ := dualTransport_surjective eY t'
    obtain ⟨t₂, ht₂⟩ := hs.section_torus w t
    exact ⟨dualTransport eY t₂, by rw [hj, hj, ht₂]⟩
  section_root w i hi := by
    obtain ⟨i', hi', h'⟩ := hs.section_root w i (hb ▸ hi)
    exact ⟨i', hb.symm ▸ hi', h'⟩

/-! ### Tits elements and Galois twists -/

theorem isDualSimpleTitsElement (hj : ∀ t, j' (dualTransport eY t) = j t)
    (xs : ι → Multiplicative ℂ →* ComplexGL n) (i : ι) (m : ComplexGL n)
    (hm : IsDualSimpleTitsElement grp P j xs i m) : IsDualSimpleTitsElement grp P' j' xs i m := by
  obtain ⟨u, hu, hmu, hconj⟩ := hm
  refine ⟨u, ?_, hmu, fun t' => ?_⟩
  · rw [h.coroot, ← map_neg eY]
    exact (isDualRootHom_transport grp hj _ u).2 hu
  · obtain ⟨t, rfl⟩ := dualTransport_surjective eY t'
    rw [hj, ← h.dualTransport_coreflection, hj]
    exact hconj t

theorem isDualTitsElement {b : P.Base} {b' : P'.Base} (hb : b'.support = b.support)
    (hj : ∀ t, j' (dualTransport eY t) = j t) (xs : ι → Multiplicative ℂ →* ComplexGL n)
    (ω : P.weylGroup) (m : ComplexGL n) (hm : IsDualTitsElement grp P b j xs ω m) :
    ∃ ω' : P'.weylGroup, IsDualTitsElement grp P' b' j' xs ω' m := by
  obtain ⟨l, ms, hl, hmin, hfor, rfl⟩ := hm
  let e : b.support → b'.support := fun i => ⟨i.1, hb.symm ▸ i.2⟩
  let e' : b'.support → b.support := fun i => ⟨i.1, hb ▸ i.2⟩
  have he : ((l.map e : List b'.support) : List ι) = (l : List ι) := by
    rw [coe_subtype_list_eq, coe_subtype_list_eq, List.map_map]
    rfl
  have he' : ∀ l' : List b'.support, ((l'.map e' : List b.support) : List ι) = (l' : List ι) := by
    intro l'
    rw [coe_subtype_list_eq, coe_subtype_list_eq, List.map_map]
    rfl
  refine ⟨((l : List ι).map fun i => RootPairing.weylGroup.ofIdx P' i).prod, l.map e, ms,
    by rw [he], fun l' hl' => ?_, ?_, rfl⟩
  swap
  · rw [he]
    exact hfor.imp (fun i m' hm' => h.isDualSimpleTitsElement grp hj xs i m' hm')
  have key : (((l'.map e' : List b.support) : List ι).map fun i =>
      RootPairing.weylGroup.ofIdx P i).prod = ω := by
    rw [he', ← hl]
    exact h.symm.weylWord_eq hl'
  simpa using hmin (l'.map e') key

theorem isGaloisWeylTwist {b : P.Base} {b' : P'.Base} (hb : b'.support = b.support)
    (hj : ∀ t, j' (dualTransport eY t) = j t) (xs : ι → Multiplicative ℂ →* ComplexGL n)
    (s₀ : W → ComplexGL n) (w : W) (ω : P.weylGroup) (m : ComplexGL n)
    (hm : IsGaloisWeylTwist grp P b ρY q j xs s₀ w ω m) :
    ∃ ω' : P'.weylGroup, IsGaloisWeylTwist grp P' b' ρY' q' j' xs s₀ w ω' m := by
  obtain ⟨hT, hconj⟩ := hm
  obtain ⟨ω', hω'⟩ := h.isDualTitsElement grp hb hj xs ω m hT
  refine ⟨ω', hω', fun t' => ?_⟩
  obtain ⟨t, rfl⟩ := dualTransport_surjective eY t'
  rw [hj, ← h.dualTransport_galois, hj]
  exact hconj t

end Splitting

/-! ### χ-data and the cochain `r_p` -/

section Chi

variable {χ : X → W → ℂˣ} {χ' : X' → W → ℂˣ}

theorem chi_symm (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w) :
    ∀ α', ∀ w ∈ plusStabilizer q' ρX' α', χ (eX.symm α') w = χ' α' w := by
  intro α' w hw
  obtain ⟨α, rfl⟩ := eX.surjective α'
  rw [h.plusStabilizer_eq] at hw
  rw [AddEquiv.symm_apply_apply, hχ α w hw]

theorem pairingRootFinset_eq [Fintype ι] :
    pairingRootFinset P' = (pairingRootFinset P).map eX.toEquiv.toEmbedding := by
  ext a
  simp [pairingRootFinset, h.root, AddEquiv.eq_symm_apply]

theorem isWeilChiDatum (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w)
    {R : Finset X} (hR : IsWeilChiDatum q ρX R χ) :
    IsWeilChiDatum q' ρX' (R.map eX.toEquiv.toEmbedding) χ' where
  map_mul α' hα' v hv v' hv' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    rw [h.plusStabilizer_eq] at hv hv'
    rw [hχ α _ (mul_mem hv hv'), hχ α v hv, hχ α v' hv']
    exact hR.map_mul α hα' v hv v' hv'
  neg α' hα' v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    rw [h.plusStabilizer_eq] at hv
    rw [← map_neg eX, hχ (-α) v (neg_mem_plusStabilizer hv), hχ α v hv]
    exact hR.neg α hα' v hv
  galois α' hα' w v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    rw [h.plusStabilizer_eq] at hv
    rw [← h.actX, hχ _ _ (conj_mem_plusStabilizer hv w), hχ α v hv]
    exact hR.galois α hα' w v hv
  symmetric α' hα' v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    rw [← h.actX, ← map_neg eX, eX.injective.eq_iff] at hv
    rw [hχ α _ (mul_self_mem_plusStabilizer hv)]
    exact hR.symmetric α hα' v hv

theorem isChiChoice {R Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}
    (hc : IsChiChoice q ρX R Λ S v₀ v₁) :
    IsChiChoice q' ρX' (R.map eX.toEquiv.toEmbedding) (Λ.map eX.toEquiv.toEmbedding)
      (fun α' => S (eX.symm α')) (fun α' => v₀ (eX.symm α')) (fun α' => v₁ (eX.symm α')) where
  subset := Finset.map_subset_map.2 hc.subset
  orbit β' hβ' := by
    obtain ⟨β, rfl⟩ := eX.surjective β'
    rw [mem_map_addEquiv_iff] at hβ'
    obtain ⟨α, ⟨hα, w, hw⟩, huniq⟩ := hc.orbit β hβ'
    refine ExistsUnique.intro (eX α) ⟨(mem_map_addEquiv_iff eX Λ α).2 hα, w, ?_⟩ ?_
    · rw [← h.actX, ← map_neg eX, eX.injective.eq_iff, eX.injective.eq_iff]
      exact hw
    · rintro α₂' ⟨hα₂', w₂, hw₂⟩
      obtain ⟨α₂, rfl⟩ := eX.surjective α₂'
      rw [mem_map_addEquiv_iff] at hα₂'
      rw [← h.actX, ← map_neg eX, eX.injective.eq_iff, eX.injective.eq_iff] at hw₂
      rw [huniq α₂ ⟨hα₂', w₂, hw₂⟩]
  transversal α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    simp only [h.pmStabilizer_eq, AddEquiv.symm_apply_apply]
    exact hc.transversal α hα'
  v₀_mem α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    simp only [h.plusStabilizer_eq, AddEquiv.symm_apply_apply]
    exact hc.v₀_mem α hα'
  pm_transversal α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    simp only [h.plusStabilizer_eq, h.pmStabilizer_eq, AddEquiv.symm_apply_apply]
    exact hc.pm_transversal α hα'

theorem basePositive_iff {b : P.Base} {b' : P'.Base} (hb : b'.support = b.support) (α : X) :
    basePositive P' b' (eX α) ↔ basePositive P b α := by
  have himage : P'.coroot '' (b'.support : Set ι) = eY '' (P.coroot '' (b.support : Set ι)) := by
    rw [hb, Set.image_image]
    exact Set.image_congr fun i _ => h.coroot i
  have hcl : ∀ a : Y, eY a ∈ AddSubmonoid.closure (P'.coroot '' (b'.support : Set ι)) ↔
      a ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) := by
    intro a
    rw [himage, ← AddMonoidHom.map_mclosure, AddSubmonoid.mem_map_iff_mem eY.injective]
  unfold basePositive
  refine exists_congr fun i => ?_
  rw [h.root, eX.injective.eq_iff, h.coroot, hcl]

theorem choiceGauge_iff (Λ : Finset X) (S : X → Finset W) (a : X) :
    choiceGauge q' ρX' (Λ.map eX.toEquiv.toEmbedding) (fun α' => S (eX.symm α')) (eX a) ↔
      choiceGauge q ρX Λ S a := by
  unfold choiceGauge
  constructor
  · rintro ⟨α', hα', t, ht, heq⟩
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv_iff] at hα'
    simp only [AddEquiv.symm_apply_apply] at ht
    rw [← h.actX_inv, eX.injective.eq_iff] at heq
    exact ⟨α, hα', t, ht, heq⟩
  · rintro ⟨α, hα, t, ht, heq⟩
    refine ⟨eX α, (mem_map_addEquiv_iff eX Λ α).2 hα, t, by simpa using ht, ?_⟩
    rw [← h.actX_inv, heq]

theorem gaugeSign_transport (R : Finset X) {p₁ p₂ : X → Prop} {p₁' p₂' : X' → Prop}
    (hp₁ : ∀ a, p₁' (eX a) ↔ p₁ a) (hp₂ : ∀ a, p₂' (eX a) ↔ p₂ a) (w : W) :
    dualTransport eY (gaugeSign ρX P.toLinearMap R p₁ p₂ (q w)) =
      gaugeSign ρX' P'.toLinearMap (R.map eX.toEquiv.toEmbedding) p₁' p₂' (q' w) := by
  classical
  unfold gaugeSign
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_map, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  have e1 : eX.toEquiv.toEmbedding β = eX β := rfl
  simp only [e1, ← h.actX_inv, hp₁, hp₂]
  split_ifs
  · exact h.dualTransport_tensorPoint _ _
  · exact map_one (dualTransport eY)

theorem chiSection_transport (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w)
    {α : X} {v₀ v₁ u : W}
    (hmem : cosetCocycle (plusStabilizer q ρX α) {v₀, v₁} v₀ u ∈ plusStabilizer q ρX α) :
    chiSection q' ρX' χ' (eX α) v₀ v₁ u = chiSection q ρX χ α v₀ v₁ u := by
  unfold chiSection
  rw [h.plusStabilizer_eq]
  exact hχ α _ hmem

theorem orbitCochain_transport (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w)
    {α : X} {S : Finset W} {v₀ v₁ : W}
    (hS : IsRightTransversalIn (pmStabilizer q ρX α) Set.univ (S : Set W))
    (hv₀ : v₀ ∈ plusStabilizer q ρX α)
    (hv : IsRightTransversalIn (plusStabilizer q ρX α) (pmStabilizer q ρX α) {v₀, v₁}) (w : W) :
    dualTransport eY (orbitCochain q ρX P.toLinearMap χ α S v₀ v₁ w) =
      orbitCochain q' ρX' P'.toLinearMap χ' (eX α) S v₀ v₁ w := by
  unfold orbitCochain
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [h.dualTransport_tensorPoint, h.actX_inv, h.pmStabilizer_eq, h.chiSection_transport hχ]
  apply cosetCocycle_mem hv
  exact mul_mem (plusStabilizer_le_pmStabilizer α hv₀)
    (cosetCocycle_mem hS (Set.mem_univ _))

theorem chiCochain_transport [Fintype ι] {b : P.Base} {b' : P'.Base}
    (hb : b'.support = b.support)
    (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w)
    {Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}
    (hc : IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁) (w : W) :
    dualTransport eY (chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b)
        Λ S v₀ v₁ w) =
      chiCochain q' ρX' P'.toLinearMap (pairingRootFinset P') χ' (basePositive P' b')
        (Λ.map eX.toEquiv.toEmbedding) (fun α' => S (eX.symm α')) (fun α' => v₀ (eX.symm α'))
        (fun α' => v₁ (eX.symm α')) w := by
  unfold chiCochain
  rw [map_mul, map_prod, Finset.prod_map, h.pairingRootFinset_eq,
    h.gaugeSign_transport _ (h.basePositive_iff hb) (h.choiceGauge_iff Λ S) w]
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  have e1 : eX.toEquiv.toEmbedding α = eX α := rfl
  simp only [e1, AddEquiv.symm_apply_apply]
  exact h.orbitCochain_transport hχ (hc.transversal α hα) (hc.v₀_mem α hα)
    (hc.pm_transversal α hα) w

/-! ### χ-data embeddings -/

variable {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL n}

theorem isChiEmbedding [Fintype ι] {b : P.Base} {b' : P'.Base} (hb : b'.support = b.support)
    (hχ : ∀ α, ∀ w ∈ plusStabilizer q ρX α, χ' (eX α) w = χ α w)
    (hj : ∀ t, j' (dualTransport eY t) = j t) (xs : ι → Multiplicative ℂ →* ComplexGL n)
    (s₀ : W → ComplexGL n) (c : W → ComplexGL n)
    (hc : IsChiEmbedding grp P b ρX ρY q χ j xs s₀ c) :
    IsChiEmbedding grp P' b' ρX' ρY' q' χ' j' xs s₀ c := by
  obtain ⟨hW, Λ, S, v₀, v₁, hC, hw⟩ := hc
  refine ⟨?_, Λ.map eX.toEquiv.toEmbedding, fun α' => S (eX.symm α'),
    fun α' => v₀ (eX.symm α'), fun α' => v₁ (eX.symm α'), ?_, fun w => ?_⟩
  · rw [h.pairingRootFinset_eq]
    exact h.isWeilChiDatum hχ hW
  · rw [h.pairingRootFinset_eq]
    exact h.isChiChoice hC
  · obtain ⟨ω, m, hT, hcw⟩ := hw w
    obtain ⟨ω', hω'⟩ := h.isGaloisWeylTwist grp hb hj xs s₀ w ω m hT
    refine ⟨ω', m, hω', ?_⟩
    rw [hcw, ← h.chiCochain_transport hb hχ hC w, hj]

end Chi

end IsPairingTransport

/-- Proof of `ChiEmbeddingTransportStatement`: each direction is the one-sided transport
`IsPairingTransport.isDualSplitting` / `IsPairingTransport.isChiEmbedding`, for `(eX, eY)` and
for the inverse transport `(eX⁻¹, eY⁻¹)`. -/
theorem chiEmbeddingTransport : ChiEmbeddingTransportStatement.{u, v, v', w, x, y} := by
  intro W _ Γ _ Γ' _ q q' ι _ X X' _ _ Y Y' _ _ ρX ρY ρX' ρY' P P' eX eY h b b' hb n grp χ χ'
    hχ j j' hj xs s₀
  have hj' : ∀ t, j (dualTransport eY.symm t) = j' t := dualTransport_symm_spec hj
  refine ⟨⟨h.isDualSplitting grp hb hj xs s₀, h.symm.isDualSplitting grp hb.symm hj' xs s₀⟩,
    fun c => ⟨h.isChiEmbedding grp hb hχ hj xs s₀ c,
      h.symm.isChiEmbedding grp hb.symm (h.chi_symm hχ) hj' xs s₀ c⟩⟩

end Langlands.Endoscopy.Cover
