import Langlands.GroupScheme.SplitExistence.ToChevalleyData

/-! # Transport of Chevalley data along an equivalence of based root data

An equivalence `e : RootPairing.Equiv P P'` of root data `P : RootDatum J X Y` and
`P' : RootDatum J' X' Y'` that maps the simple indices of a base `b` of `P` onto those of a base
`b'` of `P'` carries integral Chevalley data for `(P, b)` to integral Chevalley data for
`(P', b')`. The transport is a relabelling of root indices and lattices with the same integer
matrices: the module `ℤ^n`, the matrices `e j k` and the homomorphisms `φ i R` are those of the
given data, the root `j'` of `P'` uses the matrices of the root `e⁻¹ j'` of `P`, the weights are
moved along the lattice isomorphism `X ≃ X'`, and the linear form `ℓ` is composed with its
inverse.

* `ChevalleyLieData.transport` and `ChevalleyData.transport` define the transports, with `rfl`
  lemmas for their fields;
* `ChevalleyLieData.toChevalleyData_transport`: deriving the commutator relations commutes with
  transport;
* `ChevalleyLieData.transport_id`, `ChevalleyLieData.transport_comp` and their `ChevalleyData`
  versions: transport along the identity equivalence is the identity, and transport along a
  composite equivalence is the iterated transport;
* `rootPairingEquiv_mem_support_map`: the push-forward base `b.map e` satisfies the hypothesis of
  the transports. -/

noncomputable section

universe u

open Matrix

namespace Langlands.GroupScheme.SplitExistence

variable {J X Y J' X' Y' J'' X'' Y'' : Type u}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup X''] [AddCommGroup Y'']

section RootPairingEquiv

variable {P : RootDatum J X Y} {P' : RootDatum J' X' Y'} (e : RootPairing.Equiv P P')

/-- An equivalence of root data maps the root `j` to the root `e j`. -/
theorem rootPairingEquiv_weightEquiv_root (j : J) :
    e.weightEquiv (P.root j) = P'.root (e.indexEquiv j) :=
  RootPairing.Hom.root_weightMap_apply P P' j e.toHom

/-- The root `j'` of the target of an equivalence of root data is the image of the root
`e⁻¹ j'`. -/
theorem rootPairingEquiv_root_eq (j : J') :
    P'.root j = e.weightEquiv (P.root (e.indexEquiv.symm j)) := by
  rw [rootPairingEquiv_weightEquiv_root, Equiv.apply_symm_apply]

/-- The inverse weight isomorphism of an equivalence of root data maps the root `j'` to the root
`e⁻¹ j'`. -/
theorem rootPairingEquiv_weightEquiv_symm_root (j : J') :
    e.weightEquiv.symm (P'.root j) = P.root (e.indexEquiv.symm j) := by
  rw [LinearEquiv.symm_apply_eq, rootPairingEquiv_root_eq e j]

/-- An equivalence of root data preserves the pairing of weights with coroots:
`⟨e x, j'^∨⟩ = ⟨x, (e⁻¹ j')^∨⟩`. -/
theorem rootPairingEquiv_toLinearMap_coroot (x : X) (j : J') :
    P'.toLinearMap (e.weightEquiv x) (P'.coroot j) =
      P.toLinearMap x (P.coroot (e.indexEquiv.symm j)) := by
  rw [RootPairing.Equiv.toLinearMap_weightEquiv, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]

/-- An equivalence of root data is compatible with the permutations of the indices induced by the
reflections: `e (s_i j) = s_{e i} (e j)`. -/
theorem rootPairingEquiv_indexEquiv_reflectionPerm (i j : J) :
    e.indexEquiv (P.reflectionPerm i j) =
      P'.reflectionPerm (e.indexEquiv i) (e.indexEquiv j) := by
  apply P'.root.injective
  rw [← rootPairingEquiv_weightEquiv_root, RootPairing.root_reflectionPerm,
    RootPairing.Equiv.weightEquiv_reflection, rootPairingEquiv_weightEquiv_root,
    RootPairing.root_reflectionPerm]

/-- The inverse index bijection of an equivalence of root data is compatible with the
reflection permutations: `e⁻¹ (s_i j) = s_{e⁻¹ i} (e⁻¹ j)`. -/
theorem rootPairingEquiv_indexEquiv_symm_reflectionPerm (i j : J') :
    e.indexEquiv.symm (P'.reflectionPerm i j) =
      P.reflectionPerm (e.indexEquiv.symm i) (e.indexEquiv.symm j) := by
  rw [Equiv.symm_apply_eq, rootPairingEquiv_indexEquiv_reflectionPerm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The weight isomorphism of an equivalence of root data maps a subset generating `X` to a
subset generating `X'`. -/
theorem rootPairingEquiv_closure_range_weightEquiv {n : ℕ} (wt : Fin n → X)
    (h : AddSubgroup.closure (Set.range wt) = ⊤) :
    AddSubgroup.closure (Set.range fun c => e.weightEquiv (wt c)) = ⊤ := by
  have hrange : (Set.range fun c => e.weightEquiv (wt c)) =
      (e.weightEquiv.toAddEquiv.toAddMonoidHom : X →+ X') '' Set.range wt := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, ← AddMonoidHom.map_closure, h]
  exact AddSubgroup.map_top_of_surjective _ e.weightEquiv.surjective

variable {b : P.Base} {b' : P'.Base}

/-- If `e` maps the simple indices of `b` onto those of `b'`, then `e⁻¹` maps a simple index of
`b'` to a simple index of `b`. -/
theorem rootPairingEquiv_indexEquiv_symm_mem_support
    (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support) (i : b'.support) :
    e.indexEquiv.symm i ∈ b.support :=
  (hb _).mpr (by rw [Equiv.apply_symm_apply]; exact i.2)

/-- The push-forward `b.map e` of a base (Mathlib's `RootPairing.Base.map`) satisfies the
hypothesis of the transports: `e` maps the simple indices of `b` onto those of `b.map e`. -/
theorem rootPairingEquiv_mem_support_map (b : P.Base) (j : J) :
    j ∈ b.support ↔ e.indexEquiv j ∈ (b.map e).support := by
  classical
  rw [RootPairing.Base.support_map_eq]
  exact e.indexEquiv.injective.mem_finset_image.symm

end RootPairingEquiv

namespace ChevalleyLieData

variable {P : RootDatum J X Y} {b : P.Base} {P' : RootDatum J' X' Y'} {b' : P'.Base}
  {P'' : RootDatum J'' X'' Y''} {b'' : P''.Base}

/-- **Transport of Chevalley Lie data** along an equivalence `e` of root data that maps the
simple indices of `b` onto those of `b'`. The module `ℤ^n` is unchanged; the weight of the basis
vector `c` is `e (wt c)`; the root operators of the root `j'` of `P'` are those of the root
`e⁻¹ j'` of `P`; the homomorphism `φ i` of the simple index `i` of `b'` is that of the simple
index `e⁻¹ i` of `b`; and the linear form `ℓ` is composed with `e⁻¹`. -/
def transport (D : ChevalleyLieData P b) (e : RootPairing.Equiv P P')
    (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support) : ChevalleyLieData P' b' where
  ℓ := D.ℓ.comp e.weightEquiv.symm.toAddEquiv.toAddMonoidHom
  ℓ_pos i hi := by
    have h := D.ℓ_pos _ (rootPairingEquiv_indexEquiv_symm_mem_support e hb ⟨i, hi⟩)
    show 0 < D.ℓ (e.weightEquiv.symm (P'.root i))
    rwa [rootPairingEquiv_weightEquiv_symm_root]
  n := D.n
  wt c := e.weightEquiv (D.wt c)
  closure_range_wt := rootPairingEquiv_closure_range_weightEquiv e D.wt D.closure_range_wt
  e j := D.e (e.indexEquiv.symm j)
  e_zero j := D.e_zero _
  e_mul j := D.e_mul _
  e_eq_zero j := D.e_eq_zero _
  e_weight j k c d h := by
    rw [D.e_weight _ k c d h, map_add, map_nsmul, ← rootPairingEquiv_root_eq]
  e_one_map_ne_zero j := D.e_one_map_ne_zero _
  φ i R _ := D.φ ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩ R
  φ_natural i R S _ _ f g := D.φ_natural _ R S f g
  φ_upper i R _ s := D.φ_upper _ R s
  φ_lower i R _ s := by
    rw [D.φ_lower _ R s]
    show _ = divExp (D.e (e.indexEquiv.symm (P'.reflectionPerm i i))) s
    rw [rootPairingEquiv_indexEquiv_symm_reflectionPerm]
  φ_diag i R _ t := by
    rw [D.φ_diag _ R t]
    simp only [rootPairingEquiv_toLinearMap_coroot]
  weyl_weight i R _ c d h := by
    show e.weightEquiv (D.wt c) = P'.reflection i (e.weightEquiv (D.wt d))
    rw [D.weyl_weight _ R c d h, RootPairing.Equiv.weightEquiv_reflection,
      Equiv.apply_symm_apply]
  weyl_conj i j := by
    obtain ⟨ε, hε, h⟩ := D.weyl_conj
      ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩
      (e.indexEquiv.symm j)
    refine ⟨ε, hε, fun R _ s => ?_⟩
    show _ = divExp (D.e (e.indexEquiv.symm (P'.reflectionPerm i j))) ((ε : R) * s)
    rw [rootPairingEquiv_indexEquiv_symm_reflectionPerm]
    exact h R s
  lie_e_e j j' h := by
    have h' : P.root (e.indexEquiv.symm j') ≠ -P.root (e.indexEquiv.symm j) := by
      intro hc
      apply h
      rw [rootPairingEquiv_root_eq e j', rootPairingEquiv_root_eq e j, hc, map_neg]
    rcases D.lie_e_e _ _ h' with h0 | ⟨k, c, hk, hc⟩
    · exact Or.inl h0
    · refine Or.inr ⟨e.indexEquiv k, c, ?_, ?_⟩
      · rw [← rootPairingEquiv_weightEquiv_root, hk, map_add, ← rootPairingEquiv_root_eq,
          ← rootPairingEquiv_root_eq]
      · show D.e _ 1 * D.e _ 1 - D.e _ 1 * D.e _ 1 = c • D.e (e.indexEquiv.symm (e.indexEquiv k)) 1
        rw [Equiv.symm_apply_apply]
        exact hc

section Fields

variable (D : ChevalleyLieData P b) (e : RootPairing.Equiv P P')
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)

/-- The linear form of the transport is `ℓ ∘ e⁻¹`. -/
@[simp]
theorem transport_ℓ_apply (x : X') : (D.transport e hb).ℓ x = D.ℓ (e.weightEquiv.symm x) :=
  rfl

/-- The transport acts on the same module `ℤ^n`. -/
@[simp]
theorem transport_n : (D.transport e hb).n = D.n :=
  rfl

/-- The weight of the basis vector `c` in the transport is `e (wt c)`. -/
@[simp]
theorem transport_wt (c : Fin D.n) : (D.transport e hb).wt c = e.weightEquiv (D.wt c) :=
  rfl

/-- The root operators of the root `j'` in the transport are those of the root `e⁻¹ j'`. -/
@[simp]
theorem transport_e (j : J') (k : ℕ) :
    (D.transport e hb).e j k = D.e (e.indexEquiv.symm j) k :=
  rfl

/-- The `SL₂`-homomorphism of the simple index `i` in the transport is that of the simple index
`e⁻¹ i`. -/
@[simp]
theorem transport_φ (i : b'.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport e hb).φ i R g =
      D.φ ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩ R g :=
  rfl

end Fields

end ChevalleyLieData

namespace ChevalleyData

variable {P : RootDatum J X Y} {b : P.Base} {P' : RootDatum J' X' Y'} {b' : P'.Base}
  {P'' : RootDatum J'' X'' Y''} {b'' : P''.Base}

/-- **Transport of Chevalley data** along an equivalence `e` of root data that maps the simple
indices of `b` onto those of `b'`. The fields are moved as in `ChevalleyLieData.transport`; a
commutator relation for the roots `j, j'` of `P'` is the commutator relation of `D` for the roots
`e⁻¹ j, e⁻¹ j'` (with the linear form `h ∘ e`), its list of factors mapped through `e`. -/
def transport (D : ChevalleyData P b) (e : RootPairing.Equiv P P')
    (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support) : ChevalleyData P' b' where
  ℓ := D.ℓ.comp e.weightEquiv.symm.toAddEquiv.toAddMonoidHom
  ℓ_pos i hi := by
    have h := D.ℓ_pos _ (rootPairingEquiv_indexEquiv_symm_mem_support e hb ⟨i, hi⟩)
    show 0 < D.ℓ (e.weightEquiv.symm (P'.root i))
    rwa [rootPairingEquiv_weightEquiv_symm_root]
  n := D.n
  wt c := e.weightEquiv (D.wt c)
  closure_range_wt := rootPairingEquiv_closure_range_weightEquiv e D.wt D.closure_range_wt
  e j := D.e (e.indexEquiv.symm j)
  e_zero j := D.e_zero _
  e_mul j := D.e_mul _
  e_eq_zero j := D.e_eq_zero _
  e_weight j k c d h := by
    rw [D.e_weight _ k c d h, map_add, map_nsmul, ← rootPairingEquiv_root_eq]
  e_one_map_ne_zero j := D.e_one_map_ne_zero _
  φ i R _ := D.φ ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩ R
  φ_natural i R S _ _ f g := D.φ_natural _ R S f g
  φ_upper i R _ s := D.φ_upper _ R s
  φ_lower i R _ s := by
    rw [D.φ_lower _ R s]
    show _ = divExp (D.e (e.indexEquiv.symm (P'.reflectionPerm i i))) s
    rw [rootPairingEquiv_indexEquiv_symm_reflectionPerm]
  φ_diag i R _ t := by
    rw [D.φ_diag _ R t]
    simp only [rootPairingEquiv_toLinearMap_coroot]
  weyl_weight i R _ c d h := by
    show e.weightEquiv (D.wt c) = P'.reflection i (e.weightEquiv (D.wt d))
    rw [D.weyl_weight _ R c d h, RootPairing.Equiv.weightEquiv_reflection,
      Equiv.apply_symm_apply]
  weyl_conj i j := by
    obtain ⟨ε, hε, h⟩ := D.weyl_conj
      ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩
      (e.indexEquiv.symm j)
    refine ⟨ε, hε, fun R _ s => ?_⟩
    show _ = divExp (D.e (e.indexEquiv.symm (P'.reflectionPerm i j))) ((ε : R) * s)
    rw [rootPairingEquiv_indexEquiv_symm_reflectionPerm]
    exact h R s
  commutator j j' h hj hj' R _ s t := by
    have hpos : ∀ j₀ : J', 0 < h (P'.root j₀) →
        0 < (h.comp e.weightEquiv.toAddEquiv.toAddMonoidHom) (P.root (e.indexEquiv.symm j₀)) := by
      intro j₀ hj₀
      show 0 < h (e.weightEquiv (P.root (e.indexEquiv.symm j₀)))
      rwa [← rootPairingEquiv_root_eq]
    obtain ⟨L, hL, hprod⟩ := D.commutator (e.indexEquiv.symm j) (e.indexEquiv.symm j')
      (h.comp e.weightEquiv.toAddEquiv.toAddMonoidHom) (hpos j hj) (hpos j' hj') R s t
    refine ⟨L.map fun x => (e.indexEquiv x.1, x.2), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, c, ha, hc, hroot⟩ := hL y hy
      refine ⟨a, c, ha, hc, ?_⟩
      show P'.root (e.indexEquiv y.1) = a • P'.root j + c • P'.root j'
      rw [← rootPairingEquiv_weightEquiv_root, hroot, map_add, map_nsmul, map_nsmul,
        ← rootPairingEquiv_root_eq, ← rootPairingEquiv_root_eq]
    · show divExp (D.e (e.indexEquiv.symm j)) s * divExp (D.e (e.indexEquiv.symm j')) t *
          divExp (D.e (e.indexEquiv.symm j)) (-s) * divExp (D.e (e.indexEquiv.symm j')) (-t) =
        ((L.map fun x => (e.indexEquiv x.1, x.2)).map
          fun x => divExp (D.e (e.indexEquiv.symm x.1)) x.2).prod
      rw [hprod, List.map_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]

section Fields

variable (D : ChevalleyData P b) (e : RootPairing.Equiv P P')
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)

/-- The linear form of the transport is `ℓ ∘ e⁻¹`. -/
@[simp]
theorem transport_ℓ_apply (x : X') : (D.transport e hb).ℓ x = D.ℓ (e.weightEquiv.symm x) :=
  rfl

/-- The transport acts on the same module `ℤ^n`. -/
@[simp]
theorem transport_n : (D.transport e hb).n = D.n :=
  rfl

/-- The weight of the basis vector `c` in the transport is `e (wt c)`. -/
@[simp]
theorem transport_wt (c : Fin D.n) : (D.transport e hb).wt c = e.weightEquiv (D.wt c) :=
  rfl

/-- The root operators of the root `j'` in the transport are those of the root `e⁻¹ j'`. -/
@[simp]
theorem transport_e (j : J') (k : ℕ) :
    (D.transport e hb).e j k = D.e (e.indexEquiv.symm j) k :=
  rfl

/-- The `SL₂`-homomorphism of the simple index `i` in the transport is that of the simple index
`e⁻¹ i`. -/
@[simp]
theorem transport_φ (i : b'.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport e hb).φ i R g =
      D.φ ⟨e.indexEquiv.symm i, rootPairingEquiv_indexEquiv_symm_mem_support e hb i⟩ R g :=
  rfl

end Fields

end ChevalleyData

namespace ChevalleyLieData

variable {P : RootDatum J X Y} {b : P.Base} {P' : RootDatum J' X' Y'} {b' : P'.Base}
  (D : ChevalleyLieData P b) (e : RootPairing.Equiv P P')
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)

/-- **Transport commutes with the derivation of the commutator relations.** For finite `J`,
transporting Chevalley Lie data and then deriving the commutator relations gives the transport of
the derived Chevalley data. (`J'` is finite by `Finite.of_equiv`.) -/
theorem toChevalleyData_transport [Finite J] :
    haveI : Finite J' := Finite.of_equiv J e.indexEquiv
    (D.transport e hb).toChevalleyData = D.toChevalleyData.transport e hb :=
  rfl

/-- The two Chevalley data of `toChevalleyData_transport` act on the same module. -/
theorem toChevalleyData_transport_n [Finite J] :
    haveI : Finite J' := Finite.of_equiv J e.indexEquiv
    (D.transport e hb).toChevalleyData.n = (D.toChevalleyData.transport e hb).n :=
  rfl

/-- The two Chevalley data of `toChevalleyData_transport` have the same weights. -/
theorem toChevalleyData_transport_wt [Finite J] (c : Fin D.n) :
    haveI : Finite J' := Finite.of_equiv J e.indexEquiv
    (D.transport e hb).toChevalleyData.wt c = (D.toChevalleyData.transport e hb).wt c :=
  rfl

/-- The two Chevalley data of `toChevalleyData_transport` have the same root operators. -/
theorem toChevalleyData_transport_e [Finite J] (j : J') (k : ℕ) :
    haveI : Finite J' := Finite.of_equiv J e.indexEquiv
    (D.transport e hb).toChevalleyData.e j k = (D.toChevalleyData.transport e hb).e j k :=
  rfl

/-- The two Chevalley data of `toChevalleyData_transport` have the same `SL₂`-homomorphisms. -/
theorem toChevalleyData_transport_φ [Finite J] (i : b'.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    haveI : Finite J' := Finite.of_equiv J e.indexEquiv
    (D.transport e hb).toChevalleyData.φ i R g = (D.toChevalleyData.transport e hb).φ i R g :=
  rfl

end ChevalleyLieData

section IdComp

variable {P : RootDatum J X Y} {b : P.Base} {P' : RootDatum J' X' Y'} {b' : P'.Base}
  {P'' : RootDatum J'' X'' Y''} {b'' : P''.Base}

/-- The inverse weight isomorphism of the identity equivalence is the identity. -/
theorem rootPairingEquiv_id_weightEquiv_symm (x : X) :
    (RootPairing.Equiv.id P).weightEquiv.symm x = x :=
  (LinearEquiv.symm_apply_eq _).mpr rfl

/-- The inverse weight isomorphism of a composite equivalence `f ∘ e` is `e⁻¹ ∘ f⁻¹`. -/
theorem rootPairingEquiv_comp_weightEquiv_symm (e : RootPairing.Equiv P P')
    (f : RootPairing.Equiv P' P'') (x : X'') :
    (f.comp e).weightEquiv.symm x = e.weightEquiv.symm (f.weightEquiv.symm x) := by
  rw [LinearEquiv.symm_apply_eq]
  show x = f.weightEquiv (e.weightEquiv (e.weightEquiv.symm (f.weightEquiv.symm x)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

namespace ChevalleyLieData

/-- Transport along the identity equivalence `RootPairing.Equiv.id P` is the identity. -/
@[simp]
theorem transport_id (D : ChevalleyLieData P b)
    (hb : ∀ j, j ∈ b.support ↔ (RootPairing.Equiv.id P).indexEquiv j ∈ b.support) :
    D.transport (RootPairing.Equiv.id P) hb = D := by
  cases D
  unfold transport
  congr 1
  ext x
  exact congrArg _ (rootPairingEquiv_id_weightEquiv_symm x)

section Fields

variable (D : ChevalleyLieData P b)
  (hb : ∀ j, j ∈ b.support ↔ (RootPairing.Equiv.id P).indexEquiv j ∈ b.support)

/-- The linear form `ℓ` of the transport along the identity is that of `D`. -/
theorem transport_id_ℓ_apply (x : X) :
    (D.transport (RootPairing.Equiv.id P) hb).ℓ x = D.ℓ x :=
  congrArg D.ℓ (rootPairingEquiv_id_weightEquiv_symm x)

/-- The weights of the transport along the identity are those of `D`. -/
theorem transport_id_wt (c : Fin D.n) :
    (D.transport (RootPairing.Equiv.id P) hb).wt c = D.wt c :=
  rfl

/-- The root operators of the transport along the identity are those of `D`. -/
theorem transport_id_e (j : J) (k : ℕ) :
    (D.transport (RootPairing.Equiv.id P) hb).e j k = D.e j k :=
  rfl

/-- The `SL₂`-homomorphisms of the transport along the identity are those of `D`. -/
theorem transport_id_φ (i : b.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport (RootPairing.Equiv.id P) hb).φ i R g = D.φ i R g :=
  rfl

end Fields

/-- Transport along a composite equivalence `f.comp e` (first `e`, then `f`) is the transport
along `e` followed by the transport along `f`. -/
theorem transport_comp (D : ChevalleyLieData P b) (e : RootPairing.Equiv P P')
    (f : RootPairing.Equiv P' P'') (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)
    (hb' : ∀ j, j ∈ b'.support ↔ f.indexEquiv j ∈ b''.support)
    (hb'' : ∀ j, j ∈ b.support ↔ (f.comp e).indexEquiv j ∈ b''.support) :
    D.transport (f.comp e) hb'' = (D.transport e hb).transport f hb' := by
  cases D
  unfold transport
  congr 1
  ext x
  exact congrArg _ (rootPairingEquiv_comp_weightEquiv_symm e f x)

section Fields

variable (D : ChevalleyLieData P b) (e : RootPairing.Equiv P P') (f : RootPairing.Equiv P' P'')
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)
  (hb' : ∀ j, j ∈ b'.support ↔ f.indexEquiv j ∈ b''.support)
  (hb'' : ∀ j, j ∈ b.support ↔ (f.comp e).indexEquiv j ∈ b''.support)

/-- The linear form `ℓ` of the transport along `f.comp e` is that of the iterated transport. -/
theorem transport_comp_ℓ_apply (x : X'') :
    (D.transport (f.comp e) hb'').ℓ x = ((D.transport e hb).transport f hb').ℓ x :=
  congrArg D.ℓ (rootPairingEquiv_comp_weightEquiv_symm e f x)

/-- The weights of the transport along `f.comp e` are those of the iterated transport. -/
theorem transport_comp_wt (c : Fin D.n) :
    (D.transport (f.comp e) hb'').wt c = ((D.transport e hb).transport f hb').wt c :=
  rfl

/-- The root operators of the transport along `f.comp e` are those of the iterated transport. -/
theorem transport_comp_e (j : J'') (k : ℕ) :
    (D.transport (f.comp e) hb'').e j k = ((D.transport e hb).transport f hb').e j k :=
  rfl

/-- The `SL₂`-homomorphisms of the transport along `f.comp e` are those of the iterated
transport. -/
theorem transport_comp_φ (i : b''.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport (f.comp e) hb'').φ i R g = ((D.transport e hb).transport f hb').φ i R g :=
  rfl

end Fields

end ChevalleyLieData

namespace ChevalleyData

/-- Transport along the identity equivalence `RootPairing.Equiv.id P` is the identity. -/
@[simp]
theorem transport_id (D : ChevalleyData P b)
    (hb : ∀ j, j ∈ b.support ↔ (RootPairing.Equiv.id P).indexEquiv j ∈ b.support) :
    D.transport (RootPairing.Equiv.id P) hb = D := by
  cases D
  unfold transport
  congr 1
  ext x
  exact congrArg _ (rootPairingEquiv_id_weightEquiv_symm x)

section Fields

variable (D : ChevalleyData P b)
  (hb : ∀ j, j ∈ b.support ↔ (RootPairing.Equiv.id P).indexEquiv j ∈ b.support)

/-- The linear form `ℓ` of the transport along the identity is that of `D`. -/
theorem transport_id_ℓ_apply (x : X) :
    (D.transport (RootPairing.Equiv.id P) hb).ℓ x = D.ℓ x :=
  congrArg D.ℓ (rootPairingEquiv_id_weightEquiv_symm x)

/-- The weights of the transport along the identity are those of `D`. -/
theorem transport_id_wt (c : Fin D.n) :
    (D.transport (RootPairing.Equiv.id P) hb).wt c = D.wt c :=
  rfl

/-- The root operators of the transport along the identity are those of `D`. -/
theorem transport_id_e (j : J) (k : ℕ) :
    (D.transport (RootPairing.Equiv.id P) hb).e j k = D.e j k :=
  rfl

/-- The `SL₂`-homomorphisms of the transport along the identity are those of `D`. -/
theorem transport_id_φ (i : b.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport (RootPairing.Equiv.id P) hb).φ i R g = D.φ i R g :=
  rfl

end Fields

/-- Transport along a composite equivalence `f.comp e` (first `e`, then `f`) is the transport
along `e` followed by the transport along `f`. -/
theorem transport_comp (D : ChevalleyData P b) (e : RootPairing.Equiv P P')
    (f : RootPairing.Equiv P' P'') (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)
    (hb' : ∀ j, j ∈ b'.support ↔ f.indexEquiv j ∈ b''.support)
    (hb'' : ∀ j, j ∈ b.support ↔ (f.comp e).indexEquiv j ∈ b''.support) :
    D.transport (f.comp e) hb'' = (D.transport e hb).transport f hb' := by
  cases D
  unfold transport
  congr 1
  ext x
  exact congrArg _ (rootPairingEquiv_comp_weightEquiv_symm e f x)

section Fields

variable (D : ChevalleyData P b) (e : RootPairing.Equiv P P') (f : RootPairing.Equiv P' P'')
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support)
  (hb' : ∀ j, j ∈ b'.support ↔ f.indexEquiv j ∈ b''.support)
  (hb'' : ∀ j, j ∈ b.support ↔ (f.comp e).indexEquiv j ∈ b''.support)

/-- The linear form `ℓ` of the transport along `f.comp e` is that of the iterated transport. -/
theorem transport_comp_ℓ_apply (x : X'') :
    (D.transport (f.comp e) hb'').ℓ x = ((D.transport e hb).transport f hb').ℓ x :=
  congrArg D.ℓ (rootPairingEquiv_comp_weightEquiv_symm e f x)

/-- The weights of the transport along `f.comp e` are those of the iterated transport. -/
theorem transport_comp_wt (c : Fin D.n) :
    (D.transport (f.comp e) hb'').wt c = ((D.transport e hb).transport f hb').wt c :=
  rfl

/-- The root operators of the transport along `f.comp e` are those of the iterated transport. -/
theorem transport_comp_e (j : J'') (k : ℕ) :
    (D.transport (f.comp e) hb'').e j k = ((D.transport e hb).transport f hb').e j k :=
  rfl

/-- The `SL₂`-homomorphisms of the transport along `f.comp e` are those of the iterated
transport. -/
theorem transport_comp_φ (i : b''.support) (R : Type u) [CommRing R]
    (g : SpecialLinearGroup (Fin 2) R) :
    (D.transport (f.comp e) hb'').φ i R g = ((D.transport e hb).transport f hb').φ i R g :=
  rfl

end Fields

end ChevalleyData

end IdComp

end Langlands.GroupScheme.SplitExistence
