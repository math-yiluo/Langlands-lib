import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # The data of `Δ_III₂` along isomorphisms of lattices

Isomorphisms `eι : ι ≃ ι'`, `eX : X ≃+ X'` and `eY : Y ≃+ Y'` carry a root pairing `P` on
`(X, Y)` indexed by `ι` to the root pairing `P.map eι eX eY` on `(X', Y')`, a base of `P` to a
base of the new pairing, and `T̂ = Hom(Y, ℂ^×)` to `Hom(Y', ℂ^×)` by `t ↦ t ∘ eY⁻¹`. This file
shows that Γ-splittings, χ-data embeddings and the cocycles and values of `Δ_III₂`
(Langlands–Shelstad §§2.5, 2.6, 3.5) are carried along: the matrix parts are unchanged, the
embedding `j` of `T̂` is replaced by `j ∘ (t ↦ t ∘ eY)`, and the root homomorphisms are reindexed.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

universe u v v' w w' x x' y z

section Pairing

variable {ι : Type v} {ι' : Type v'} {X : Type w} {X' : Type w'} {Y : Type x} {Y' : Type x'}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  (P : RootPairing ι ℤ X Y) (eι : ι ≃ ι') (eX : X ≃+ X') (eY : Y ≃+ Y')

/-- The root pairing `P` carried along `eι`, `eX` and `eY`. -/
abbrev pairingTransport : RootPairing ι' ℤ X' Y' :=
  P.map eι eX.toIntLinearEquiv eY.toIntLinearEquiv

@[simp] theorem pairingTransport_root (i : ι) :
    (pairingTransport P eι eX eY).root (eι i) = eX (P.root i) := by
  change eX (P.root (eι.symm (eι i))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem pairingTransport_coroot (i : ι) :
    (pairingTransport P eι eX eY).coroot (eι i) = eY (P.coroot i) := by
  change eY (P.coroot (eι.symm (eι i))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem pairingTransport_toLinearMap (a : X) (b : Y) :
    (pairingTransport P eι eX eY).toLinearMap (eX a) (eY b) = P.toLinearMap a b := by
  change P.toLinearMap (eX.symm (eX a)) (eY.symm (eY b)) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem pairingTransport_reflection (i : ι) (a : X) :
    (pairingTransport P eι eX eY).reflection (eι i) (eX a) = eX (P.reflection i a) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, RootPairing.coroot',
    RootPairing.coroot', LinearMap.flip_apply, LinearMap.flip_apply, pairingTransport_root,
    pairingTransport_coroot, pairingTransport_toLinearMap, map_sub, map_zsmul]

theorem pairingTransport_coreflection (i : ι) (b : Y) :
    (pairingTransport P eι eX eY).coreflection (eι i) (eY b) = eY (P.coreflection i b) := by
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, RootPairing.root',
    RootPairing.root', pairingTransport_root, pairingTransport_coroot,
    pairingTransport_toLinearMap, map_sub, map_zsmul]

/-- The equivalence of root pairings from `P` to its transport. -/
def pairingTransportEquiv : P.Equiv (pairingTransport P eι eX eY) where
  weightMap := eX.toIntLinearEquiv.toLinearMap
  coweightMap := eY.symm.toIntLinearEquiv.toLinearMap
  indexEquiv := eι
  weight_coweight_transpose := by
    ext b a
    obtain ⟨b, rfl⟩ := eY.surjective b
    change (pairingTransport P eι eX eY).toLinearMap (eX a) (eY b) =
      P.toLinearMap a (eY.symm (eY b))
    rw [pairingTransport_toLinearMap, AddEquiv.symm_apply_apply]
  root_weightMap := by
    ext i
    change eX (P.root i) = (pairingTransport P eι eX eY).root (eι i)
    rw [pairingTransport_root]
  coroot_coweightMap := by
    ext i
    change eY.symm ((pairingTransport P eι eX eY).coroot i) = P.coroot (eι.symm i)
    conv_lhs => rw [← eι.apply_symm_apply i]
    rw [pairingTransport_coroot, AddEquiv.symm_apply_apply]
  bijective_weightMap := eX.bijective
  bijective_coweightMap := eY.symm.bijective

/-- The base `b` of `P` carried to the transport of `P`. -/
abbrev baseTransport (b : P.Base) : (pairingTransport P eι eX eY).Base :=
  b.map (pairingTransportEquiv P eι eX eY)

theorem mem_baseTransport_support (b : P.Base) (i : ι) :
    eι i ∈ (baseTransport P eι eX eY b).support ↔ i ∈ b.support := by
  classical
  rw [RootPairing.Base.support_map_eq, Finset.mem_image]
  exact ⟨fun ⟨i', hi', he⟩ => by
    have he' : eι i' = eι i := he
    exact (eι.injective he') ▸ hi', fun h => ⟨i, h, rfl⟩⟩

theorem mem_baseTransport_support_iff (b : P.Base) (i' : ι') :
    i' ∈ (baseTransport P eι eX eY b).support ↔ eι.symm i' ∈ b.support := by
  rw [← mem_baseTransport_support P eι eX eY b, Equiv.apply_symm_apply]

theorem mem_closure_image_transport {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    (e : M ≃+ M') (f : ι → M) (f' : ι' → M') (hf : ∀ i, f' (eι i) = e (f i)) (s : Set ι)
    (s' : Set ι') (hs : ∀ i, eι i ∈ s' ↔ i ∈ s) (m : M) :
    e m ∈ AddSubmonoid.closure (f' '' s') ↔ m ∈ AddSubmonoid.closure (f '' s) := by
  have himage : f' '' s' = e '' (f '' s) := by
    ext m'
    constructor
    · rintro ⟨i', hi', rfl⟩
      refine ⟨f (eι.symm i'), ⟨eι.symm i', (hs _).1 (by rwa [Equiv.apply_symm_apply]), rfl⟩, ?_⟩
      rw [← hf, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨eι i, (hs i).2 hi, hf i⟩
  rw [himage, show (⇑e) '' (f '' s) = e.toAddMonoidHom '' (f '' s) from rfl,
    ← AddMonoidHom.map_mclosure, AddSubmonoid.mem_map]
  exact ⟨fun ⟨m', hm', he⟩ => e.injective he ▸ hm', fun h => ⟨m, h, rfl⟩⟩

theorem basePositive_transport (b : P.Base) (a : X) :
    basePositive (pairingTransport P eι eX eY) (baseTransport P eι eX eY b) (eX a) ↔
      basePositive P b a := by
  unfold basePositive
  constructor
  · rintro ⟨i', hi', hc⟩
    obtain ⟨i, rfl⟩ := eι.surjective i'
    refine ⟨i, eX.injective (by rw [← hi', pairingTransport_root]), ?_⟩
    rw [pairingTransport_coroot] at hc
    exact (mem_closure_image_transport eι eY P.coroot _ (pairingTransport_coroot P eι eX eY) _ _
      (mem_baseTransport_support P eι eX eY b) _).1 hc
  · rintro ⟨i, rfl, hc⟩
    refine ⟨eι i, pairingTransport_root P eι eX eY i, ?_⟩
    rw [pairingTransport_coroot]
    exact (mem_closure_image_transport eι eY P.coroot _ (pairingTransport_coroot P eι eX eY) _ _
      (mem_baseTransport_support P eι eX eY b) _).2 hc

theorem mem_pairingRootFinset_transport [Fintype ι] [Fintype ι'] (a : X) :
    eX a ∈ pairingRootFinset (pairingTransport P eι eX eY) ↔ a ∈ pairingRootFinset P := by
  simp only [pairingRootFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', hi'⟩
    obtain ⟨i, rfl⟩ := eι.surjective i'
    exact ⟨i, eX.injective (by rw [← hi']; exact (pairingTransport_root P eι eX eY i).symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨eι i, pairingTransport_root P eι eX eY i⟩

variable {Γ : Type y} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {ρX' : Representation ℤ Γ X'} {ρY' : Representation ℤ Γ Y'}

theorem IsGaloisRootPairing.transport (hX : ∀ σ a, ρX' σ (eX a) = eX (ρX σ a))
    (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b)) (h : IsGaloisRootPairing ρX ρY P) :
    IsGaloisRootPairing ρX' ρY' (pairingTransport P eι eX eY) where
  pairing σ a' b' := by
    obtain ⟨a, rfl⟩ := eX.surjective a'
    obtain ⟨b, rfl⟩ := eY.surjective b'
    rw [hX, hY, pairingTransport_toLinearMap, pairingTransport_toLinearMap, h.pairing]
  root σ i' := by
    obtain ⟨i, rfl⟩ := eι.surjective i'
    obtain ⟨k, hk, hk'⟩ := h.root σ i
    refine ⟨eι k, ?_, ?_⟩
    · rw [pairingTransport_root, pairingTransport_root, hX, hk]
    · rw [pairingTransport_coroot, pairingTransport_coroot, hY, hk']

theorem IsRootSubpairing.transport {ιH : Type z} {ιH' : Type*} (PH : RootPairing ιH ℤ X Y)
    (eιH : ιH ≃ ιH') (h : IsRootSubpairing P PH) :
    IsRootSubpairing (pairingTransport P eι eX eY) (pairingTransport PH eιH eX eY) where
  pairing := by
    ext a' b'
    obtain ⟨a, rfl⟩ := eX.surjective a'
    obtain ⟨b, rfl⟩ := eY.surjective b'
    rw [pairingTransport_toLinearMap, pairingTransport_toLinearMap, h.pairing]
  root i' := by
    obtain ⟨i, rfl⟩ := eιH.surjective i'
    obtain ⟨k, hk, hk'⟩ := h.root i
    exact ⟨eι k, by rw [pairingTransport_root, pairingTransport_root, hk], by
      rw [pairingTransport_coroot, pairingTransport_coroot, hk']⟩

end Pairing

section Dual

variable {Y : Type x} {Y' : Type x'} [AddCommGroup Y] [AddCommGroup Y'] (eY : Y ≃+ Y')

/-- `Hom(Y, ℂ^×) ≃ Hom(Y', ℂ^×)`, `t ↦ t ∘ eY⁻¹`. -/
def dualCongr : (Multiplicative Y →* ℂˣ) ≃* (Multiplicative Y' →* ℂˣ) where
  toFun t := t.comp (AddEquiv.toMultiplicative eY.symm).toMonoidHom
  invFun t := t.comp (AddEquiv.toMultiplicative eY).toMonoidHom
  left_inv t := by
    refine MonoidHom.ext fun b => ?_
    change t (ofAdd (eY.symm (eY (toAdd b)))) = t b
    rw [AddEquiv.symm_apply_apply]
    rfl
  right_inv t := by
    refine MonoidHom.ext fun b => ?_
    change t (ofAdd (eY (eY.symm (toAdd b)))) = t b
    rw [AddEquiv.apply_symm_apply]
    rfl
  map_mul' _ _ := rfl

@[simp] theorem dualCongr_apply_ofAdd (t : Multiplicative Y →* ℂˣ) (b : Y) :
    dualCongr eY t (ofAdd (eY b)) = t (ofAdd b) := by
  change t (ofAdd (eY.symm (eY b))) = t (ofAdd b)
  rw [AddEquiv.symm_apply_apply]

theorem dualCongr_symm_apply_ofAdd (t : Multiplicative Y' →* ℂˣ) (b : Y) :
    (dualCongr eY).symm t (ofAdd b) = t (ofAdd (eY b)) := rfl

/-- The embedding `j` of `T̂` carried to `Hom(Y', ℂ^×)`: `t' ↦ j(t' ∘ eY)`. -/
abbrev dualEmbeddingTransport {n : ℕ} (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) :
    (Multiplicative Y' →* ℂˣ) →* ComplexGL n :=
  j.comp (dualCongr eY).symm.toMonoidHom

@[simp] theorem dualEmbeddingTransport_dualCongr {n : ℕ}
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (t : Multiplicative Y →* ℂˣ) :
    dualEmbeddingTransport eY j (dualCongr eY t) = j t := by
  simp [dualEmbeddingTransport]

theorem dualCongr_comp {Y₁ : Type*} {Y₁' : Type*} [AddCommGroup Y₁] [AddCommGroup Y₁']
    (e₁ : Y₁ ≃+ Y₁') (f : Y₁ →+ Y) (f' : Y₁' →+ Y') (hf : ∀ b, f' (e₁ b) = eY (f b))
    (t : Multiplicative Y →* ℂˣ) :
    (dualCongr eY t).comp f'.toMultiplicative = dualCongr e₁ (t.comp f.toMultiplicative) := by
  refine MonoidHom.ext fun b' => ?_
  obtain ⟨b, hb⟩ := e₁.surjective (toAdd b')
  rw [show b' = ofAdd (e₁ b) by rw [hb]; rfl]
  change dualCongr eY t (ofAdd (f' (e₁ b))) = dualCongr e₁ (t.comp f.toMultiplicative) (ofAdd (e₁ b))
  rw [hf, dualCongr_apply_ofAdd, dualCongr_apply_ofAdd]
  rfl

end Dual


section Splitting

variable {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι : Type v} {ι' : Type v'} {X : Type w} {X' : Type w'} {Y : Type x} {Y' : Type x'}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  (P : RootPairing ι ℤ X Y) (eι : ι ≃ ι') (eX : X ≃+ X') (eY : Y ≃+ Y')

theorem isDualRootHom_transport (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (b : Y)
    (u : Multiplicative ℂ →* ComplexGL n) :
    IsDualRootHom grp (dualEmbeddingTransport eY j) (eY b) u ↔ IsDualRootHom grp j b u := by
  unfold IsDualRootHom
  refine and_congr_right fun _ => ⟨fun h t c => ?_, fun h t' c => ?_⟩
  · have := h (dualCongr eY t) c
    rwa [dualEmbeddingTransport_dualCongr, dualCongr_apply_ofAdd] at this
  · obtain ⟨t, rfl⟩ := (dualCongr eY).surjective t'
    rw [dualEmbeddingTransport_dualCongr, dualCongr_apply_ofAdd]
    exact h t c

theorem IsDualSplitting.transport (b : P.Base) {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {xr : ι → Multiplicative ℂ →* ComplexGL n} {xr' : ι' → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ i, xr' (eι i) = xr i) {s₀ : W → ComplexGL n} (h : IsDualSplitting grp P b j xr s₀) :
    IsDualSplitting grp (pairingTransport P eι eX eY) (baseTransport P eι eX eY b)
      (dualEmbeddingTransport eY j) xr' s₀ where
  torus_mem _ := h.torus_mem _
  injective := h.injective.comp (dualCongr eY).symm.injective
  centralizer_le g hg hc := by
    obtain ⟨t, rfl⟩ := h.centralizer_le g hg (fun t => by
      simpa using hc (dualCongr eY t))
    exact ⟨dualCongr eY t, by simp⟩
  roots_eq y' hy' := by
    obtain ⟨y, rfl⟩ := eY.surjective y'
    have hy : y ≠ 0 := fun h0 => hy' (by rw [h0, map_zero])
    simp only [isDualRootHom_transport]
    rw [h.roots_eq y hy]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨eι i, by rw [pairingTransport_coroot, hi]⟩
    · rintro ⟨i', hi'⟩
      obtain ⟨i, rfl⟩ := eι.surjective i'
      exact ⟨i, eY.injective (by rw [← hi', pairingTransport_coroot])⟩
  root_hom i' hi' := by
    obtain ⟨i, rfl⟩ := eι.surjective i'
    rw [mem_baseTransport_support] at hi'
    rw [pairingTransport_coroot, isDualRootHom_transport, hx]
    exact h.root_hom i hi'
  root_injective i' hi' := by
    obtain ⟨i, rfl⟩ := eι.surjective i'
    rw [mem_baseTransport_support] at hi'
    rw [hx]
    exact h.root_injective i hi'
  section_mem := h.section_mem
  section_mul := h.section_mul
  section_torus w t' := by
    obtain ⟨t, rfl⟩ := (dualCongr eY).surjective t'
    obtain ⟨t'', h''⟩ := h.section_torus w t
    exact ⟨dualCongr eY t'', by simpa using h''⟩
  section_root w i' hi' := by
    obtain ⟨i, rfl⟩ := eι.surjective i'
    rw [mem_baseTransport_support] at hi'
    obtain ⟨k, hk, hk'⟩ := h.section_root w i hi'
    exact ⟨eι k, (mem_baseTransport_support P eι eX eY b k).2 hk, fun c => by
      rw [hx, hx]
      exact hk' c⟩

theorem coreflection_comp_transport (i : ι) (t : Multiplicative Y →* ℂˣ) :
    (dualCongr eY t).comp
        ((pairingTransport P eι eX eY).coreflection (eι i)).toLinearMap.toAddMonoidHom.toMultiplicative =
      dualCongr eY (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) :=
  dualCongr_comp eY eY _ _ (pairingTransport_coreflection P eι eX eY i) t

theorem isDualSimpleTitsElement_transport {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {xr : ι → Multiplicative ℂ →* ComplexGL n} {xr' : ι' → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ i, xr' (eι i) = xr i) (i : ι) (m : ComplexGL n) :
    IsDualSimpleTitsElement grp (pairingTransport P eι eX eY) (dualEmbeddingTransport eY j) xr'
        (eι i) m ↔ IsDualSimpleTitsElement grp P j xr i m := by
  unfold IsDualSimpleTitsElement
  refine exists_congr fun u => ?_
  rw [pairingTransport_coroot, ← map_neg, isDualRootHom_transport, hx]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h t => ?_, fun h t' => ?_⟩
  · have := h (dualCongr eY t)
    rwa [dualEmbeddingTransport_dualCongr, coreflection_comp_transport,
      dualEmbeddingTransport_dualCongr] at this
  · obtain ⟨t, rfl⟩ := (dualCongr eY).surjective t'
    rw [dualEmbeddingTransport_dualCongr, coreflection_comp_transport,
      dualEmbeddingTransport_dualCongr]
    exact h t

variable (b : P.Base)

/-- The simple index `eι i` of the transported base. -/
def supportTransport (i : b.support) : (baseTransport P eι eX eY b).support :=
  ⟨eι i, (mem_baseTransport_support P eι eX eY b i).2 i.2⟩

/-- The simple index `eι⁻¹ i'` of the base `b`. -/
def supportTransportSymm (i' : (baseTransport P eι eX eY b).support) : b.support :=
  ⟨eι.symm i', (mem_baseTransport_support_iff P eι eX eY b i').1 i'.2⟩

theorem supportTransport_symm (i' : (baseTransport P eι eX eY b).support) :
    supportTransport P eι eX eY b (supportTransportSymm P eι eX eY b i') = i' :=
  Subtype.ext (eι.apply_symm_apply _)

theorem coe_supportList (l : List b.support) : (l : List ι) = l.map Subtype.val := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, ← ih]
    rfl

theorem weylGroup_ext {g g' : P.weylGroup} (h : ∀ a : X, g • a = g' • a) : g = g' :=
  Subtype.ext (RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext h))

theorem weylProd_smul_transport (l : List b.support) (a : X) :
    (l.map fun i => RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY)
        (supportTransport P eι eX eY b i : ι')).prod • eX a =
      eX ((l.map fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι)).prod • a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_smul, ih, mul_smul,
      RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul]
    exact pairingTransport_reflection P eι eX eY i _

theorem weylProd_transport_eq_iff (l l' : List b.support) :
    (l.map fun i => RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY)
        (supportTransport P eι eX eY b i : ι')).prod =
      (l'.map fun i => RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY)
        (supportTransport P eι eX eY b i : ι')).prod ↔
    (l.map fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι)).prod =
      (l'.map fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι)).prod := by
  constructor
  · intro h
    refine weylGroup_ext P fun a => eX.injective ?_
    rw [← weylProd_smul_transport P eι eX eY b l, ← weylProd_smul_transport P eι eX eY b l', h]
  · intro h
    refine weylGroup_ext _ fun a' => ?_
    obtain ⟨a, rfl⟩ := eX.surjective a'
    rw [weylProd_smul_transport P eι eX eY b l, weylProd_smul_transport P eι eX eY b l', h]

theorem weylProd_transport_symm (l'' : List (baseTransport P eι eX eY b).support) :
    (l''.map fun i' : (baseTransport P eι eX eY b).support =>
        RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY) (i' : ι')).prod =
      ((l''.map (supportTransportSymm P eι eX eY b)).map fun i : b.support =>
        RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY)
          (supportTransport P eι eX eY b i : ι')).prod := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun i' _ => ?_
  rw [Function.comp_apply, supportTransport_symm]

theorem IsDualTitsElement.transport {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {xr : ι → Multiplicative ℂ →* ComplexGL n} {xr' : ι' → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ i, xr' (eι i) = xr i) {ω : P.weylGroup} {m : ComplexGL n}
    (h : IsDualTitsElement grp P b j xr ω m) :
    ∃ ω', IsDualTitsElement grp (pairingTransport P eι eX eY) (baseTransport P eι eX eY b)
      (dualEmbeddingTransport eY j) xr' ω' m := by
  obtain ⟨l, ms, hl, hmin, hms, rfl⟩ := h
  have hl₀ : (l.map fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι)).prod = ω := by
    rw [coe_supportList, List.map_map] at hl
    exact hl
  have hmin₀ : ∀ l' : List b.support,
      (l'.map fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι)).prod = ω →
        l.length ≤ l'.length := fun l' h' => hmin l' (by
    rw [coe_supportList, List.map_map]
    exact h')
  have hms₀ : List.Forall₂ (fun (i : b.support) m' => IsDualSimpleTitsElement grp P j xr i m')
      l ms := by
    rw [coe_supportList, List.forall₂_map_left_iff] at hms
    exact hms
  refine ⟨_, l.map (supportTransport P eι eX eY b), ms, rfl, fun l'' hl'' => ?_, ?_, rfl⟩
  · have h1 : (l''.map fun i' : (baseTransport P eι eX eY b).support =>
          RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY) (i' : ι')).prod =
        (l.map fun i : b.support => RootPairing.weylGroup.ofIdx (pairingTransport P eι eX eY)
          (supportTransport P eι eX eY b i : ι')).prod := by
      simp only [coe_supportList, List.map_map] at hl''
      exact hl''
    have h2 := (weylProd_transport_symm P eι eX eY b l'').symm.trans h1
    have h3 := (weylProd_transport_eq_iff P eι eX eY b _ l).1 h2
    have h4 := hmin₀ _ (h3.trans hl₀)
    simp only [List.length_map] at h4 ⊢
    exact h4
  · rw [coe_supportList, List.forall₂_map_left_iff, List.forall₂_map_left_iff]
    refine hms₀.imp fun (i : b.support) m' hm' => ?_
    exact (isDualSimpleTitsElement_transport grp P eι eX eY hx (i : ι) m').2 hm'

variable {Γ : Type y} [Group Γ] {ρY : Representation ℤ Γ Y} {ρY' : Representation ℤ Γ Y'}

theorem galoisComp_transport (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b)) (σ : Γ)
    (t : Multiplicative Y →* ℂˣ) :
    (dualCongr eY t).comp (ρY' σ).toAddMonoidHom.toMultiplicative =
      dualCongr eY (t.comp (ρY σ).toAddMonoidHom.toMultiplicative) :=
  dualCongr_comp eY eY _ _ (hY σ) t

theorem IsGaloisWeylTwist.transport (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b)) (q : W →* Γ)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {xr : ι → Multiplicative ℂ →* ComplexGL n} {xr' : ι' → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ i, xr' (eι i) = xr i) {s₀ : W → ComplexGL n} {w : W} {ω : P.weylGroup}
    {m : ComplexGL n} (h : IsGaloisWeylTwist grp P b ρY q j xr s₀ w ω m) :
    ∃ ω', IsGaloisWeylTwist grp (pairingTransport P eι eX eY) (baseTransport P eι eX eY b) ρY' q
      (dualEmbeddingTransport eY j) xr' s₀ w ω' m := by
  obtain ⟨ω', hω'⟩ := h.1.transport grp P eι eX eY b hx
  refine ⟨ω', hω', fun t' => ?_⟩
  obtain ⟨t, rfl⟩ := (dualCongr eY).surjective t'
  rw [dualEmbeddingTransport_dualCongr, galoisComp_transport eY hY,
    dualEmbeddingTransport_dualCongr]
  exact h.2 t

end Splitting

section Chi

variable {W : Type u} [Group W] {Γ : Type y} [Group Γ] (q : W →* Γ)
  {X : Type w} {X' : Type w'} [AddCommGroup X] [AddCommGroup X']
  {ρ : Representation ℤ Γ X} {ρ' : Representation ℤ Γ X'} (eX : X ≃+ X')

theorem plusStabilizer_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) (α : X) :
    plusStabilizer q ρ' (eX α) = plusStabilizer q ρ α := by
  ext w
  change ρ' (q w) (eX α) = eX α ↔ ρ (q w) α = α
  rw [hX, EmbeddingLike.apply_eq_iff_eq]

theorem pmStabilizer_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) (α : X) :
    pmStabilizer q ρ' (eX α) = pmStabilizer q ρ α := by
  ext w
  change ρ' (q w) (eX α) = eX α ∨ ρ' (q w) (eX α) = -eX α ↔ ρ (q w) α = α ∨ ρ (q w) α = -α
  rw [hX, ← map_neg eX, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

theorem mem_map_addEquiv (s : Finset X) (a : X) :
    eX a ∈ s.map eX.toEquiv.toEmbedding ↔ a ∈ s :=
  Finset.mem_map' eX.toEquiv.toEmbedding

theorem IsWeilChiDatum.transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) {R : Finset X}
    {R' : Finset X'} (hR : ∀ a, eX a ∈ R' ↔ a ∈ R) {χ : X → W → ℂˣ}
    (h : IsWeilChiDatum q ρ R χ) :
    IsWeilChiDatum q ρ' R' (fun a' => χ (eX.symm a')) where
  map_mul α' hα' v hv v' hv' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [hR] at hα'
    rw [plusStabilizer_transport q eX hX] at hv hv'
    simp only [AddEquiv.symm_apply_apply]
    exact h.map_mul α hα' v hv v' hv'
  neg α' hα' v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [hR] at hα'
    rw [plusStabilizer_transport q eX hX] at hv
    rw [← map_neg eX α]
    simp only [AddEquiv.symm_apply_apply]
    exact h.neg α hα' v hv
  galois α' hα' w v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [hR] at hα'
    rw [plusStabilizer_transport q eX hX] at hv
    simp only [hX, AddEquiv.symm_apply_apply]
    exact h.galois α hα' w v hv
  symmetric α' hα' v hv := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [hR] at hα'
    rw [hX, ← map_neg eX, EmbeddingLike.apply_eq_iff_eq] at hv
    simp only [AddEquiv.symm_apply_apply]
    exact h.symmetric α hα' v hv

theorem orbit_transport_iff (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) (β α : X) (w : W) :
    (eX β = ρ' (q w) (eX α) ∨ eX β = -ρ' (q w) (eX α)) ↔
      (β = ρ (q w) α ∨ β = -ρ (q w) α) := by
  rw [hX, ← map_neg eX, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

theorem IsChiChoice.transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) {R : Finset X}
    {R' : Finset X'} (hR : ∀ a, eX a ∈ R' ↔ a ∈ R) {Λ : Finset X} {S : X → Finset W}
    {v₀ v₁ : X → W} (h : IsChiChoice q ρ R Λ S v₀ v₁) :
    IsChiChoice q ρ' R' (Λ.map eX.toEquiv.toEmbedding) (fun a' => S (eX.symm a'))
      (fun a' => v₀ (eX.symm a')) (fun a' => v₁ (eX.symm a')) where
  subset a' ha' := by
    obtain ⟨α, rfl⟩ := eX.surjective a'
    rw [mem_map_addEquiv] at ha'
    exact (hR α).2 (h.subset ha')
  orbit β' hβ' := by
    obtain ⟨β, rfl⟩ := eX.surjective β'
    rw [hR] at hβ'
    obtain ⟨α, ⟨hα, w, hw⟩, huniq⟩ := h.orbit β hβ'
    refine ⟨eX α, ⟨(mem_map_addEquiv eX Λ α).2 hα, w, (orbit_transport_iff q eX hX β α w).2 hw⟩,
      ?_⟩
    rintro α' ⟨hα', w', hw'⟩
    obtain ⟨α₁, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv] at hα'
    rw [orbit_transport_iff q eX hX] at hw'
    rw [huniq α₁ ⟨hα', w', hw'⟩]
  transversal α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv] at hα'
    simp only [pmStabilizer_transport q eX hX, AddEquiv.symm_apply_apply]
    exact h.transversal α hα'
  v₀_mem α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv] at hα'
    simp only [plusStabilizer_transport q eX hX, AddEquiv.symm_apply_apply]
    exact h.v₀_mem α hα'
  pm_transversal α' hα' := by
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [mem_map_addEquiv] at hα'
    simp only [plusStabilizer_transport q eX hX, pmStabilizer_transport q eX hX,
      AddEquiv.symm_apply_apply]
    exact h.pm_transversal α hα'

theorem choiceGauge_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) (Λ : Finset X)
    (S : X → Finset W) (β : X) :
    choiceGauge q ρ' (Λ.map eX.toEquiv.toEmbedding) (fun a' => S (eX.symm a')) (eX β) ↔
      choiceGauge q ρ Λ S β := by
  unfold choiceGauge
  constructor
  · rintro ⟨α', hα', t, ht, hβ⟩
    obtain ⟨α, rfl⟩ := eX.surjective α'
    rw [hX, EmbeddingLike.apply_eq_iff_eq] at hβ
    rw [mem_map_addEquiv] at hα'
    simp only [AddEquiv.symm_apply_apply] at ht
    exact ⟨α, hα', t, ht, hβ⟩
  · rintro ⟨α, hα, t, ht, hβ⟩
    refine ⟨eX α, (mem_map_addEquiv eX Λ α).2 hα, t, by simpa using ht, ?_⟩
    rw [hX, hβ]

variable {Y : Type x} {Y' : Type x'} [AddCommGroup Y] [AddCommGroup Y'] (eY : Y ≃+ Y')
  (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (pair' : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ)

theorem tensorPoint_transport (hp : ∀ a b, pair' (eX a) (eY b) = pair a b) (z : ℂˣ) (α : X) :
    tensorPoint pair' z (eX α) = dualCongr eY (tensorPoint pair z α) := by
  refine MonoidHom.ext fun b' => ?_
  obtain ⟨b, hb⟩ := eY.surjective (toAdd b')
  rw [show b' = ofAdd (eY b) by rw [hb]; rfl, dualCongr_apply_ofAdd]
  change (zpowersHom ℂˣ z) (ofAdd (pair' (eX α) (eY b))) = (zpowersHom ℂˣ z) (ofAdd (pair α b))
  rw [hp]

theorem chiSection_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a)) (χ : X → W → ℂˣ) (α : X)
    (v₀ v₁ u : W) :
    chiSection q ρ' (fun a' => χ (eX.symm a')) (eX α) v₀ v₁ u = chiSection q ρ χ α v₀ v₁ u := by
  simp only [chiSection, plusStabilizer_transport q eX hX, AddEquiv.symm_apply_apply]

theorem orbitCochain_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a))
    (hp : ∀ a b, pair' (eX a) (eY b) = pair a b) (χ : X → W → ℂˣ) (α : X) (S : Finset W)
    (v₀ v₁ w : W) :
    orbitCochain q ρ' pair' (fun a' => χ (eX.symm a')) (eX α) S v₀ v₁ w =
      dualCongr eY (orbitCochain q ρ pair χ α S v₀ v₁ w) := by
  simp only [orbitCochain, map_prod, pmStabilizer_transport q eX hX,
    chiSection_transport q eX hX, hX, tensorPoint_transport eX eY pair pair' hp]

theorem gaugeSign_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a))
    (hp : ∀ a b, pair' (eX a) (eY b) = pair a b) (R : Finset X) {p₁ p₂ : X → Prop}
    {p₁' p₂' : X' → Prop} (h₁ : ∀ a, p₁' (eX a) ↔ p₁ a) (h₂ : ∀ a, p₂' (eX a) ↔ p₂ a) (σ : Γ) :
    gaugeSign ρ' pair' (R.map eX.toEquiv.toEmbedding) p₁' p₂' σ =
      dualCongr eY (gaugeSign ρ pair R p₁ p₂ σ) := by
  unfold gaugeSign
  rw [map_prod]
  refine Finset.prod_nbij' (fun β' => eX.symm β') (fun β => eX β) ?_ ?_ ?_ ?_ ?_
  · intro β' hβ'
    obtain ⟨β, rfl⟩ := eX.surjective β'
    simp only [Finset.mem_filter, mem_map_addEquiv, hX, h₁, h₂, AddEquiv.symm_apply_apply] at hβ' ⊢
    exact hβ'
  · intro β hβ
    simp only [Finset.mem_filter, mem_map_addEquiv, hX, h₁, h₂] at hβ ⊢
    exact hβ
  · intro β' _
    exact eX.apply_symm_apply β'
  · intro β _
    exact eX.symm_apply_apply β
  · intro β' _
    obtain ⟨β, rfl⟩ := eX.surjective β'
    rw [AddEquiv.symm_apply_apply]
    exact tensorPoint_transport eX eY pair pair' hp (-1) β

theorem chiCochain_transport (hX : ∀ σ a, ρ' σ (eX a) = eX (ρ σ a))
    (hp : ∀ a b, pair' (eX a) (eY b) = pair a b) (R : Finset X) (χ : X → W → ℂˣ)
    {p : X → Prop} {p' : X' → Prop} (hp' : ∀ a, p' (eX a) ↔ p a) (Λ : Finset X)
    (S : X → Finset W) (v₀ v₁ : X → W) (w : W) :
    chiCochain q ρ' pair' (R.map eX.toEquiv.toEmbedding) (fun a' => χ (eX.symm a')) p'
        (Λ.map eX.toEquiv.toEmbedding) (fun a' => S (eX.symm a')) (fun a' => v₀ (eX.symm a'))
        (fun a' => v₁ (eX.symm a')) w =
      dualCongr eY (chiCochain q ρ pair R χ p Λ S v₀ v₁ w) := by
  unfold chiCochain
  rw [map_mul, map_prod, Finset.prod_map,
    gaugeSign_transport eX eY pair pair' hX hp R hp' (choiceGauge_transport q eX hX Λ S)]
  refine congrArg (dualCongr eY (gaugeSign ρ pair R p (choiceGauge q ρ Λ S) (q w)) * ·)
    (Finset.prod_congr rfl fun α _ => ?_)
  beta_reduce
  rw [show eX.toEquiv.toEmbedding α = eX α from rfl, AddEquiv.symm_apply_apply]
  exact orbitCochain_transport q eX eY pair pair' hX hp χ α (S α) (v₀ α) (v₁ α) w

end Chi

section ChiEmbedding

variable {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι : Type v} {ι' : Type v'} {X : Type w} {X' : Type w'} {Y : Type x} {Y' : Type x'}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  (P : RootPairing ι ℤ X Y) (eι : ι ≃ ι') (eX : X ≃+ X') (eY : Y ≃+ Y') (b : P.Base)
  {Γ : Type y} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {ρX' : Representation ℤ Γ X'} {ρY' : Representation ℤ Γ Y'} (q : W →* Γ)

theorem pairingRootFinset_transport [Fintype ι] [Fintype ι'] :
    pairingRootFinset (pairingTransport P eι eX eY) =
      (pairingRootFinset P).map eX.toEquiv.toEmbedding := by
  ext a'
  obtain ⟨a, rfl⟩ := eX.surjective a'
  rw [mem_pairingRootFinset_transport, mem_map_addEquiv]

theorem IsChiEmbedding.transport [Fintype ι] [Fintype ι']
    (hX : ∀ σ a, ρX' σ (eX a) = eX (ρX σ a)) (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b))
    {χ : X → W → ℂˣ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {x' : ι' → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ i, x' (eι i) = x i) {s₀ c : W → ComplexGL n}
    (h : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c) :
    IsChiEmbedding grp (pairingTransport P eι eX eY) (baseTransport P eι eX eY b) ρX' ρY' q
      (fun a' => χ (eX.symm a')) (dualEmbeddingTransport eY j) x' s₀ c := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hc, hw⟩ := h
  have hmem : ∀ a, eX a ∈ pairingRootFinset (pairingTransport P eι eX eY) ↔
      a ∈ pairingRootFinset P := mem_pairingRootFinset_transport P eι eX eY
  refine ⟨hχ.transport q eX hX hmem, Λ.map eX.toEquiv.toEmbedding, fun a' => S (eX.symm a'),
    fun a' => v₀ (eX.symm a'), fun a' => v₁ (eX.symm a'), hc.transport q eX hX hmem,
    fun w => ?_⟩
  obtain ⟨ω, m, hω, hcw⟩ := hw w
  obtain ⟨ω', hω'⟩ := hω.transport grp P eι eX eY b hY q hx
  refine ⟨ω', m, hω', ?_⟩
  rw [hcw, pairingRootFinset_transport P eι eX eY,
    chiCochain_transport q eX eY P.toLinearMap (pairingTransport P eι eX eY).toLinearMap hX
      (pairingTransport_toLinearMap P eι eX eY) (pairingRootFinset P) χ
      (basePositive_transport P eι eX eY b) Λ S v₀ v₁ w,
    dualEmbeddingTransport_dualCongr]

end ChiEmbedding

section DeltaIIITwo

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {ι : Type v} {ι' : Type v'} {ιH : Type z} {ιH' : Type*} [Fintype ι] [Fintype ι']
  [Fintype ιH] [Fintype ιH']
  {X : Type w} {X' : Type w'} {Y : Type x} {Y' : Type x'}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  (P : RootPairing ι ℤ X Y) (eι : ι ≃ ι') (b : P.Base) (PH : RootPairing ιH ℤ X Y)
  (eιH : ιH ≃ ιH') (bH : PH.Base) (eX : X ≃+ X') (eY : Y ≃+ Y')
  {Γ : Type y} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {ρX' : Representation ℤ Γ X'} {ρY' : Representation ℤ Γ Y'} (q : W →* Γ)

theorem IsDeltaIIITwoCocycle.transport (hX : ∀ σ a, ρX' σ (eX a) = eX (ρX σ a))
    (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b)) {χ : X → W → ℂˣ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i, x' (eι i) = x i) (hxH : ∀ i, xH' (eιH i) = xH i) {s₀ sH : W → ComplexGL L.n}
    {c : W → Multiplicative Y →* ℂˣ}
    (h : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c) :
    IsDeltaIIITwoCocycle D (pairingTransport P eι eX eY) (baseTransport P eι eX eY b)
      (pairingTransport PH eιH eX eY) (baseTransport PH eιH eX eY bH) ρX' ρY' q
      (fun a' => χ (eX.symm a')) (dualEmbeddingTransport eY j) x' xH' s₀ sH
      (fun w => dualCongr eY (c w)) := by
  obtain ⟨hs, hsH, cG, cH, hG, hH, hc⟩ := h
  refine ⟨hs.transport L.group P eι eX eY b hx, hsH.transport D.group PH eιH eX eY bH hxH, cG, cH,
    hG.transport L.group P eι eX eY b q hX hY hx, hH.transport D.group PH eιH eX eY bH q hX hY hxH,
    fun w => ?_⟩
  rw [hc, dualEmbeddingTransport_dualCongr]

theorem IsDeltaIIITwoValue.transport {T T' : Type*} [CommGroup T] [CommGroup T']
    (hX : ∀ σ a, ρX' σ (eX a) = eX (ρX σ a)) (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b))
    {pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ}
    {pair' : (W → Multiplicative Y' →* ℂˣ) → T' →* ℂˣ} {γT : T} {γT' : T'} {χ : X → W → ℂˣ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {x : ι → Multiplicative ℂ →* ComplexGL L.n} {x' : ι' → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {xH' : ιH' → Multiplicative ℂ →* ComplexGL L.n}
    (hx : ∀ i, x' (eι i) = x i) (hxH : ∀ i, xH' (eιH i) = xH i) {s₀ sH : W → ComplexGL L.n}
    (hpair : IsTorusPairing q ρY' pair')
    (hcoc : ∀ c, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c →
      IsDualCocycle q ρY c)
    (hnat : ∀ c, IsDualCocycle q ρY c → pair' (fun w => dualCongr eY (c w)) γT' = pair c γT)
    {v : ℂˣ} (h : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v) :
    IsDeltaIIITwoValue D (pairingTransport P eι eX eY) (baseTransport P eι eX eY b)
      (pairingTransport PH eιH eX eY) (baseTransport PH eιH eX eY bH) ρX' ρY' q pair' γT'
      (fun a' => χ (eX.symm a')) (dualEmbeddingTransport eY j) x' xH' s₀ sH v := by
  obtain ⟨hgal, hgalH, hsub, -, c, hc, rfl⟩ := h
  exact ⟨hgal.transport P eι eX eY hX hY, hgalH.transport PH eιH eX eY hX hY,
    hsub.transport P eι eX eY PH eιH, hpair, _,
    hc.transport D P eι b PH eιH bH eX eY q hX hY hx hxH, (hnat c (hcoc c hc)).symm⟩

end DeltaIIITwo

end Langlands.Endoscopy.TransferFactor
